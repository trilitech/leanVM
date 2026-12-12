//! A zk-mode proof's verification (`doc/zk-mode.md`, stages 2 and 3): the walk over [`Sym`] that records the checks on
//! the hidden scalars, the auxiliary values, the outer Spartan over the record, and the key commitment's opening.

use super::record::{Keys, Recorder, Sym, record};
use super::spartan::{self, MaskClaim, RowClaim, log_rows, mask_len};
use super::{ZkStack, zk_fiat_shamir_iv, zk_stack};
use crate::field::E;
use crate::hash::Digest;
use crate::multilinear::{eq_kernel, log2_ceil};
use crate::transcript::Transcript;
use crate::whir::{INITIAL_FOLDING_FACTOR, OOD_GRINDING_BITS};
use crate::{
    Bytecode, MAX_STACKED_LOG, MIN_STACKED_LOG, StackClaim, Summary, VerifierError, read_ood, require,
    verify_stacked_opening, walk_core,
};

/// The bus's fingerprint grinds this many more bits in zk mode: the key commitment is a second list, which squares
/// the list factor every challenge before the openings faces (`doc/zk-mode.md`, "Soundness").
pub const LIST_GRINDING_BITS: u32 = 12;

/// The outer proof's dummy operands: two rows `z_0 z_1 = z_2`, `z_3 z_4 = z_5`.
pub const DUMMIES: usize = 6;

/// The `E` element whose `K`-coordinate is a key's high word: `y`, with `E = K + K y`.
const Y: E = E::new(0, 1);

/// The record's counts, which fix the key commitment's layout. The proof announces them after the stack's OOD
/// answer, and the verifier's own walk must find the same.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeyShape {
    pub hidden: usize,
    pub aux: usize,
    pub rows: usize,
}

impl KeyShape {
    /// The outer system's rows: the record's, then the two dummy rows.
    pub fn n_rows(&self) -> usize {
        self.rows + 2
    }

    /// Where the mask's coefficients start in the key vector: after the dummies.
    pub const fn mask_at(&self) -> usize {
        DUMMIES
    }

    pub fn mask_len(&self) -> usize {
        mask_len(log_rows(self.n_rows()))
    }

    /// Where the hidden scalars' keys start, the auxiliary values' following them.
    pub fn keys_at(&self) -> usize {
        DUMMIES + self.mask_len()
    }

    /// The key vector's length, in `E` entries.
    pub fn entries(&self) -> usize {
        self.keys_at() + self.hidden + self.aux
    }

    /// The key vector's words, two per entry, low word first, as a stack: its log size and the lanes they fill.
    pub fn stack(&self, log_inv_rate: usize) -> Option<ZkStack> {
        let words = 2 * self.entries();
        let log = log2_ceil(words as u64).max(MIN_STACKED_LOG);
        if log > MAX_STACKED_LOG {
            return None;
        }
        let lanes = words.div_ceil(1 << (log - INITIAL_FOLDING_FACTOR));
        zk_stack(log, lanes, log_inv_rate)
    }
}

/// What the walk reads of the key commitment, right after the stack's OOD answer: the shape, the root and its OOD
/// sample.
#[derive(Default)]
pub struct KeySection {
    pub shape: KeyShape,
    stack: Option<ZkStack>,
    root: Option<Digest>,
    ood: Option<StackClaim<'static>>,
}

impl KeySection {
    pub(crate) fn read_commitment(
        &mut self,
        transcript: &mut Transcript,
        log_inv_rate: usize,
    ) -> Result<(), VerifierError> {
        let counts = transcript.next_scalars(3)?;
        require(
            counts.iter().all(|count| count.c1 == 0 && count.c0 < 1 << 32),
            VerifierError::ZkShape,
        )?;
        self.shape = KeyShape {
            hidden: counts[0].c0 as usize,
            aux: counts[1].c0 as usize,
            rows: counts[2].c0 as usize,
        };
        let stack = self.shape.stack(log_inv_rate).ok_or(VerifierError::ZkShape)?;
        let halves = transcript.next_scalars(2)?;
        self.root = Some(Digest::from_halves(halves[0], halves[1]));
        self.ood = Some(read_ood(transcript, stack.stack_log, OOD_GRINDING_BITS)?);
        self.stack = Some(stack);
        Ok(())
    }
}

/// The weight of `entries`' linear claim on the key vector, at a point of its stack: entry `e` holds words `2e` and
/// `2e + 1`, its value `w_0 + y w_1`.
fn entry_weight(entries: Vec<E>, point: &[E]) -> E {
    let bits = log2_ceil(2 * entries.len() as u64);
    let eq = eq_kernel(&point[..bits]);
    let above: E = point[bits..].iter().map(|&x| E::ONE + x).product();
    let mut total = E::ZERO;
    for (e, &weight) in entries.iter().enumerate() {
        total += weight * (eq[2 * e] + Y * eq[2 * e + 1]);
    }
    total * above
}

/// The row claim pulled back onto the key vector: each entry's weight and the constant, so that the claim is
/// `sum_e weight_e key_e = value + constant`.
pub fn row_weights(recorder: &Recorder, shape: KeyShape, claim: &RowClaim) -> (Vec<E>, E) {
    let eq = eq_kernel(&claim.point);
    let scales = [E::ONE, claim.gamma, claim.gamma * claim.gamma];
    let mut nodes = vec![E::ZERO; recorder.n_nodes()];
    let mut constant = E::ZERO;
    for (row, &e) in recorder.rows().iter().zip(&eq) {
        for (&side, &scale) in row.iter().zip(&scales) {
            match side {
                Sym::Const(value) => constant += e * scale * value,
                Sym::Node(node) => nodes[node as usize] += e * scale,
            }
        }
    }
    let ([_, hidden, aux], pulled) = recorder.pull_back(nodes);
    let mut weights = vec![E::ZERO; shape.entries()];
    for (dummy_row, &e) in eq[shape.rows..shape.n_rows()].iter().enumerate() {
        for (side, &scale) in scales.iter().enumerate() {
            weights[3 * dummy_row + side] += e * scale;
        }
    }
    for (weight, value) in weights[shape.keys_at()..].iter_mut().zip(hidden.into_iter().chain(aux)) {
        *weight += value;
    }
    (weights, constant + pulled)
}

/// The mask claim as weights on the key vector.
pub fn mask_weights(shape: KeyShape, claim: &MaskClaim) -> Vec<E> {
    let mut weights = vec![E::ZERO; shape.entries()];
    weights[shape.mask_at()..][..claim.weight.len()].copy_from_slice(&claim.weight);
    weights
}

/// Verify a zk-mode proof.
pub fn verify(bytecode: &Bytecode, public_input: &[u8; 32], proof: &[u8]) -> Result<Summary, VerifierError> {
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv.0));
    let mut transcript = Transcript::new(proof, iv, Digest(*public_input), true);
    let mut section = KeySection::default();
    let (walked, mut recorder) = record(false, None, || {
        walk_core::<Sym>(bytecode, Digest(*public_input), &mut transcript, Some(&mut section))
    });
    let walked = walked?;
    let shape = section.shape;
    require(
        recorder.hidden() == shape.hidden && recorder.n_aux() == shape.aux && recorder.rows().len() == shape.rows,
        VerifierError::ZkShape,
    )?;
    // The auxiliary values, under their keys.
    for j in 0..shape.aux {
        let sent = transcript.next_scalar()?;
        recorder.set_aux_sent(j, sent);
    }
    let (rows, mask) = spartan::verify(&mut transcript, shape.n_rows())?;
    let (row_weights, constant) = row_weights(&recorder, shape, &rows);
    let mask_weights = mask_weights(shape, &mask);
    let (stack, root, ood) = (
        section.stack.expect("read with the commitment"),
        section.root.expect("read with the commitment"),
        section.ood.take().expect("read with the commitment"),
    );
    let claims: Vec<StackClaim> = vec![
        (
            Box::new(move |x| entry_weight(row_weights.clone(), x)),
            rows.value + constant,
        ),
        (Box::new(move |x| entry_weight(mask_weights.clone(), x)), mask.value),
        ood,
    ];
    verify_stacked_opening::<E>(
        &mut transcript,
        root,
        stack.stack_log,
        stack.lanes(),
        walked.log_inv_rate,
        claims,
        Some(stack.group_slice()),
    )?;
    let read = transcript.finish()?;
    Ok(walked.summary(read))
}

/// A prover's count of the record, before it commits its keys: the zk-mode walk over `prefix` (the proof up to the
/// stack's OOD answer, which fixes the shape) then zeros. The record depends on the shape alone.
pub fn dry_shape(bytecode: &Bytecode, public_input: &[u8; 32], prefix: &[u8]) -> Result<KeyShape, VerifierError> {
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv.0));
    let mut transcript = Transcript::dry(prefix, iv, Digest(*public_input));
    let mut section = KeySection::default();
    let (walked, recorder) = record(true, None, || {
        walk_core::<Sym>(bytecode, Digest(*public_input), &mut transcript, Some(&mut section))
    });
    walked?;
    Ok(KeyShape {
        hidden: recorder.hidden(),
        aux: recorder.n_aux(),
        rows: recorder.rows().len(),
    })
}

/// A prover's record of its own proof `prefix`, up to the stack's opening and the bytecode's claim, with its `keys`:
/// every node's value, the auxiliary values among them.
pub fn prover_record(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    prefix: &[u8],
    keys: Keys,
) -> Result<Recorder, VerifierError> {
    let iv = Digest(zk_fiat_shamir_iv(&bytecode.fiat_shamir_iv.0));
    let mut transcript = Transcript::new(prefix, iv, Digest(*public_input), true);
    let mut section = KeySection::default();
    let (walked, recorder) = record(false, Some(keys), || {
        walk_core::<Sym>(bytecode, Digest(*public_input), &mut transcript, Some(&mut section))
    });
    walked?;
    Ok(recorder)
}
