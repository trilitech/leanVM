//! The zk mode (`doc/zk-mode.md`) end to end: a program with private advice, proved twice from one witness and once
//! from another with the same public input.

use isa::Program;
use lean_vm_core::cpu::{os_zk_stream, prove, prove_zk, public_input_bytes, verify, verify_zk};
use primitives::field::F192;
use std::collections::BTreeMap;
use verifier::zk::ZkStream;
use verifier::zk::outer::{KeyShape, dry_shape, prover_record};
use verifier::zk::record::Keys;
use zkdsl_compiler::{compile, parse_with_replacements};

/// Publishes `(x_0 x_1, x_2 + x_3)` of four private words, and hashes them into a loop of field arithmetic whose
/// values the public input does not show. Every run takes the same shape.
const SOURCE: &str = r#"
from snark_lib import *

LOOP_STEPS = LOOP_STEPS_PLACEHOLDER

def main():
    w = StackBuf(4)
    hint_witness(w[0:4], "secret")
    d = StackBuf(2)
    keccak(w[0:2], w[2:4], d)
    acc = HeapBuf(LOOP_STEPS + 1)
    acc[1] = d[0]
    for i in mul_range(1, GEN ** LOOP_STEPS):
        acc[i * GEN] = acc[i] * acc[i] + i
    p = GEN ** 0
    p[1] = w[0] * w[1]
    p[GEN] = w[2] + w[3]
    return
"#;

const LOOP_STEPS: usize = 2048;
const RATE: usize = 2;

fn program() -> Program {
    let replacements = BTreeMap::from([("LOOP_STEPS_PLACEHOLDER".to_string(), LOOP_STEPS.to_string())]);
    Program::from(compile(
        &parse_with_replacements(SOURCE, &replacements).expect("parse zkDSL program"),
    ))
}

/// A word the program's Keccak takes: its top limb zero (a cell is two lanes in its low limbs).
fn word(seed: u64) -> F192 {
    F192::new(
        seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
        seed.rotate_left(29) ^ 0xA5A5,
        0,
    )
}

/// The hint streams of a run, by name.
type Witness = Vec<(String, Vec<Vec<F192>>)>;

/// A witness of the program and its public input.
fn witness(secret: [F192; 4]) -> (Witness, [F192; 2]) {
    (
        vec![("secret".to_string(), vec![secret.to_vec()])],
        [secret[0] * secret[1], secret[2] + secret[3]],
    )
}

/// Two witnesses with one public input: the factors scaled by `k` and `1 / k`, the summands shifted by `e`. The first
/// factor and `k` lie in `K`, so that every word and the public input's halves keep their top limbs zero.
fn two_witnesses() -> ([F192; 4], [F192; 4]) {
    let a = [F192::new(word(1).c0, 0, 0), word(2), word(3), word(4)];
    let (k, e) = (F192::new(word(5).c0, 0, 0), word(6));
    (a, [a[0] * k, a[1] * k.inv(), a[2] + e, a[3] + e])
}

fn prove_with(program: &Program, secret: [F192; 4], seed: u8) -> (Vec<u8>, [F192; 2]) {
    let (witness, public_input) = witness(secret);
    let (proof, _) = prove_zk(program, &witness, public_input, RATE, &mut ZkStream::new([seed; 32])).unwrap();
    (proof, public_input)
}

#[test]
fn zk_proofs_verify_only_in_their_mode() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (proof, public_input) = prove_with(&program, secret, 1);
    verify_zk(&program, &public_input, &proof).expect("an honest zk proof verifies");
    assert!(
        verify(&program, &public_input, &proof).is_err(),
        "a zk proof is no plain proof"
    );
    let (witness, _) = witness(secret);
    let (plain, _) = prove(&program, &witness, public_input, RATE).unwrap();
    verify(&program, &public_input, &plain).expect("the plain proof verifies");
    assert!(
        verify_zk(&program, &public_input, &plain).is_err(),
        "a plain proof is no zk proof"
    );
    let mut other = public_input;
    other[1] += F192::ONE;
    assert!(verify_zk(&program, &other, &proof).is_err(), "another statement");
}

/// An aggregation defers a zk-mode child's bytecode claim (`verifier::verify_execution_zk_deferred`): the proof
/// verifies with the bytecode's value at the summary's point given, at the point `verify_execution_zk` finds, and is
/// refused with any other value, as a lie about the deferred claim must be.
#[test]
fn a_zk_proof_verifies_with_its_bytecode_claim_deferred() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (proof, public_input) = prove_with(&program, secret, 1);
    let input = public_input_bytes(&public_input);
    let summary = verifier::verify_execution_zk(program.bytecode(), &input, &proof).expect("an honest zk proof");
    let value = program.bytecode().evaluate(&summary.bytecode_point).unwrap();
    let deferred = verifier::verify_execution_zk_deferred(program.bytecode(), &input, &proof, value)
        .expect("the right deferred value");
    assert_eq!(deferred.bytecode_point, summary.bytecode_point);
    for wrong in [
        value + verifier::E::ONE,
        verifier::E::ZERO,
        value * verifier::E::new(3, 5, 7),
    ] {
        assert!(
            verifier::verify_execution_zk_deferred(program.bytecode(), &input, &proof, wrong).is_err(),
            "a wrong deferred value is refused"
        );
    }
}

/// The guest-shaped model (`verifier::zk::guest`) agrees with the record's verification at rates 1/4 and 1/8: it
/// accepts the honest proof with its hints, refuses a wrong deferred bytecode value and every tampered hint, and
/// both refuse a tampered scalar of every kind the model reads differently (hidden scalars, auxiliary values, the
/// outer proof, the opening) and the opening's Merkle bytes. Every 37th of each kind, to keep a debug
/// run short; the TzEL programs' test runs them all.
#[test]
fn the_guest_shaped_model_agrees_with_the_record() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (witness, public_input) = witness(secret);
    let input = public_input_bytes(&public_input);
    for rate in [2, 3] {
        let (proof, _) = prove_zk(&program, &witness, public_input, rate, &mut ZkStream::new([7; 32])).unwrap();
        let summary = verifier::verify_execution_zk(program.bytecode(), &input, &proof).unwrap();
        let value = program.bytecode().evaluate(&summary.bytecode_point).unwrap();
        let hints = verifier::zk::guest::hints(program.bytecode(), &input, &proof, None).unwrap();
        let undeferred = verifier::zk::guest::verify(program.bytecode(), &input, &proof, None, &hints).unwrap();
        assert_eq!(undeferred, summary, "the model's summary is the record's");
        let report = verifier::zk::guest::check::agreement(program.bytecode(), &input, &proof, value, 37);
        assert!(report.hidden_scalars > 0 && report.aux_scalars > 0 && report.opening_bytes > 0);
    }
}

/// The default randomness, a seed from the operating system per stream: its proofs verify, pass the hiding checks at
/// the first attempt, and two differ.
#[test]
fn os_seeded_zk_proofs_verify_and_differ() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (witness, public_input) = witness(secret);
    let prove = || {
        prove_zk(&program, &witness, public_input, RATE, &mut os_zk_stream())
            .unwrap()
            .0
    };
    let before = pcs::zk_checks::rejections();
    let (first, second) = (prove(), prove());
    assert_eq!(
        pcs::zk_checks::rejections(),
        before,
        "honest challenges pass the hiding checks"
    );
    assert!(verify_zk(&program, &public_input, &first).is_ok());
    assert!(verify_zk(&program, &public_input, &second).is_ok());
    assert_ne!(first, second);
}

/// A rejected attempt is proved again from fresh randomness (`doc/zk-mode.md`, section 4.9): with the stack opening's
/// check forced to fail once, the proof verifies and is the one the stream's second attempt gives, not the first's;
/// forced to fail every time, the prover stops after `MAX_ZK_ATTEMPTS` with an error.
#[test]
fn a_rejected_attempt_is_proved_again_from_fresh_randomness() {
    use lean_vm_core::cpu::ProveError;
    use pcs::zk_checks::{MAX_ZK_ATTEMPTS, force_rejections};
    let program = program();
    let (secret, _) = two_witnesses();
    let (witness, public_input) = witness(secret);
    let prove = |rng: &mut ZkStream| prove_zk(&program, &witness, public_input, RATE, rng);
    let first = prove(&mut ZkStream::new([5; 32])).unwrap().0;
    // The stream after one whole attempt: what a restart draws from.
    let mut stream = ZkStream::new([5; 32]);
    force_rejections(1);
    let retried = prove(&mut stream).unwrap().0;
    assert!(verify_zk(&program, &public_input, &retried).is_ok());
    assert_ne!(retried, first, "the second attempt draws fresh randomness");
    force_rejections(MAX_ZK_ATTEMPTS);
    let refused = prove(&mut ZkStream::new([5; 32]));
    assert!(matches!(
        refused,
        Err(ProveError::ZkChallengesRejected { attempts }) if attempts == MAX_ZK_ATTEMPTS
    ));
}

/// A zk proof is a function of its witness and seed: one seed gives one proof, another seed another proof of the same
/// shape, whose commitment, OOD answer and every later message differ.
#[test]
fn zk_proofs_are_a_function_of_the_seed() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (first, _) = prove_with(&program, secret, 1);
    let (again, _) = prove_with(&program, secret, 1);
    let (other, _) = prove_with(&program, secret, 2);
    assert_eq!(first, again, "one seed, one proof");
    let public_input = witness(secret).1;
    let read = |proof: &[u8]| verify_zk(&program, &public_input, proof).unwrap().read;
    let (first_read, other_read) = (read(&first), read(&other));
    assert_eq!(first_read.scalars.len(), other_read.scalars.len());
    // The announced sizes (eight scalars) are the shape, the same; from the root on, the scalars differ, but for
    // grinding nonces, the least that pass, which two proofs can share.
    let shape = 8;
    assert_eq!(first_read.scalars[..shape], other_read.scalars[..shape]);
    let differing = (first_read.scalars[shape..].iter())
        .zip(&other_read.scalars[shape..])
        .filter(|(a, b)| a != b)
        .count();
    let sent = first_read.scalars.len() - shape;
    assert!(differing * 10 > sent * 9, "{differing} of {sent} scalars differ");
}

/// Two witnesses of one public input give proofs of one shape: the same announced sizes, scalars and openings. The
/// byte lengths may differ by the Merkle openings' pruning, which depends on the queries, that is on the challenges.
#[test]
fn zk_proofs_of_two_witnesses_have_one_shape() {
    let program = program();
    let (a, b) = two_witnesses();
    let (proof_a, public_a) = prove_with(&program, a, 3);
    let (proof_b, public_b) = prove_with(&program, b, 4);
    assert_eq!(public_a, public_b);
    assert_ne!(a, b);
    let summary_a = verify_zk(&program, &public_a, &proof_a).unwrap();
    let summary_b = verify_zk(&program, &public_b, &proof_b).unwrap();
    assert_eq!(
        (summary_a.log_memory, &summary_a.table_rows, summary_a.log_inv_rate),
        (summary_b.log_memory, &summary_b.table_rows, summary_b.log_inv_rate)
    );
    assert_eq!(summary_a.read.scalars.len(), summary_b.read.scalars.len());
    let paths = |summary: &verifier::Summary| summary.read.openings.iter().map(Vec::len).collect::<Vec<_>>();
    assert_eq!(paths(&summary_a), paths(&summary_b));
}

/// Any flipped byte of a zk proof is refused, without a panic: across the announced sizes, the commitment, the
/// reductions, the padding fold and the openings.
#[test]
fn tampered_zk_proofs_are_refused() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (proof, public_input) = prove_with(&program, secret, 5);
    let input = public_input_bytes(&public_input);
    let step = proof.len() / 97;
    for at in (0..proof.len()).step_by(step).chain([proof.len() - 1]) {
        let mut bad = proof.clone();
        bad[at] ^= 0x10;
        assert!(
            verifier::verify_execution_zk(program.bytecode(), &input, &bad).is_err(),
            "byte {at} of {}",
            proof.len()
        );
    }
}

/// Where each scalar the walk read sits in the proof's front, walking its real layout: a scalar (a grinding nonce
/// among them) is 24 bytes, its three words; a digest is 32, its four words, and stands for two scalars, its halves
/// `(w0, w1, 0)` and `(w2, w3, 0)`. Gives each scalar's byte offset, and where the front ends.
fn scalar_offsets(proof: &[u8], scalars: &[verifier::E]) -> (Vec<usize>, usize) {
    let word = |at: usize| u64::from_le_bytes(proof[at..at + 8].try_into().unwrap());
    let (mut offsets, mut at, mut i) = (Vec::with_capacity(scalars.len()), 0, 0);
    while i < scalars.len() {
        if verifier::E::new(word(at), word(at + 8), word(at + 16)) == scalars[i] {
            offsets.push(at);
            (at, i) = (at + 24, i + 1);
        } else {
            let halves = [
                verifier::E::new(word(at), word(at + 8), 0),
                verifier::E::new(word(at + 16), word(at + 24), 0),
            ];
            assert_eq!(scalars.get(i..i + 2), Some(&halves[..]), "scalar {i} at byte {at}");
            offsets.extend([at, at + 16]);
            (at, i) = (at + 32, i + 2);
        }
    }
    (offsets, at)
}

/// Every scalar of a zk proof (the absorbed front of its bytes, in transcript order) is bound: changing any one is
/// refused, from the commitment's root to the last, the outer proof, mu, the level-0 messages and the folded padding
/// included.
#[test]
fn every_zk_scalar_is_bound() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (proof, public_input) = prove_with(&program, secret, 6);
    let input = public_input_bytes(&public_input);
    let scalars = verify_zk(&program, &public_input, &proof).unwrap().read.scalars;
    let (offsets, front) = scalar_offsets(&proof, &scalars);
    // The walk spans the front at its real widths, past the `16 * scalars` bytes a 16-byte scalar would reach.
    assert!(
        front > 16 * scalars.len() && front <= proof.len(),
        "front {front} of {}",
        proof.len()
    );
    eprintln!(
        "{} scalars over the front's {front} bytes, of {}",
        scalars.len(),
        proof.len()
    );
    for (i, &at) in offsets.iter().enumerate() {
        let mut bad = proof.clone();
        // A byte inside the scalar's (or the digest half's) first word.
        bad[at + 3] ^= 0x01;
        assert!(
            verifier::verify_execution_zk(program.bytecode(), &input, &bad).is_err(),
            "scalar {i} of {} at byte {at}",
            scalars.len()
        );
    }
}

/// A [`ZkStream`] that keeps every word it gives.
struct Kept {
    stream: ZkStream,
    words: Vec<u64>,
}

impl verifier::zk::ZkRandomness for Kept {
    fn next_word(&mut self) -> u64 {
        let word = self.stream.next_word();
        self.words.push(word);
        word
    }
}

/// The keys `doc/zk-mode.md` says the prover draws, read off the stream at their documented place: first, before the
/// zk stack's uniform lanes, paddings and salts.
fn documented_keys(program: &Program, public_input: [F192; 2], proof: &[u8], words: &[u64]) -> (KeyShape, Keys) {
    let shape = dry_shape(program.bytecode(), &public_input_bytes(&public_input), proof).unwrap();
    let mut e = words
        .as_chunks::<3>()
        .0
        .iter()
        .map(|&[c0, c1, c2]| verifier::E::new(c0, c1, c2));
    let mut dummies = Vec::new();
    for _ in 0..2 {
        let (u, v) = (e.next().unwrap(), e.next().unwrap());
        dummies.extend([u, v, u * v]);
    }
    let _mask: Vec<_> = e.by_ref().take(shape.mask_len()).collect();
    let hidden = e.by_ref().take(shape.hidden).collect();
    let aux = e.by_ref().take(shape.aux).collect();
    (shape, Keys { dummies, hidden, aux })
}

/// The keys at their documented place in the stream make every row of the proof's record hold, and its auxiliary
/// values are what the proof carries under their keys; one key off, and a row fails. So the record checks what the
/// plain verifier checks, over the hidden values the keys open.
#[test]
fn the_record_holds_at_the_documented_keys() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (witness, public_input) = witness(secret);
    let mut kept = Kept {
        stream: ZkStream::new([8; 32]),
        words: Vec::new(),
    };
    let before = pcs::zk_checks::rejections();
    let (proof, _) = prove_zk(&program, &witness, public_input, RATE, &mut kept).unwrap();
    assert_eq!(
        pcs::zk_checks::rejections(),
        before,
        "one attempt: its words are the stream's first"
    );
    let (shape, keys) = documented_keys(&program, public_input, &proof, &kept.words);
    let input = public_input_bytes(&public_input);
    let holds = |keys: Keys| {
        let (recorder, _) = prover_record(program.bytecode(), &input, &proof, keys).unwrap();
        let failing = (recorder.rows().iter())
            .filter(|[a, b, c]| recorder.evaluate(*a) * recorder.evaluate(*b) != recorder.evaluate(*c))
            .count();
        (failing, recorder)
    };
    let (failing, recorder) = holds(keys.clone());
    assert_eq!(failing, 0, "every row holds at the documented keys");
    assert_eq!(recorder.rows().len(), shape.rows);
    // The auxiliary values are among the proof's scalars, in order, each under its key.
    let read = verify_zk(&program, &public_input, &proof).unwrap().read;
    let expected: Vec<verifier::E> = (recorder.aux_values().iter().zip(&keys.aux))
        .map(|(&v, &k)| v + k)
        .collect();
    assert!(read.scalars.windows(shape.aux).any(|window| window == expected));
    for which in [0, shape.hidden / 2, shape.hidden - 1] {
        let mut wrong = keys.clone();
        wrong.hidden[which] += verifier::E::ONE;
        assert!(holds(wrong).0 > 0, "hidden key {which} of {} off", shape.hidden);
    }
}

/// What a simulator would have to produce: past the shape, a zk proof's sent values look uniform. Two witnesses of
/// one public input, each proved from its own seed: no sent value repeats at its place across the two proofs, and
/// the bits of every sent value and opened symbol are balanced, overall and position by position. The values left
/// out are public by design: the announced sizes, the record's counts and the grinding nonces, all below `2^40` (a
/// uniform scalar is with probability `2^-152`). One seed for both would reuse every pad, and the hidden values two
/// runs share would repeat: a seed is for one proof.
#[test]
fn zk_proofs_look_uniform_past_their_shape() {
    let program = program();
    let (a, b) = two_witnesses();
    let (proof_a, public_input) = prove_with(&program, a, 21);
    let (proof_b, _) = prove_with(&program, b, 22);
    let read_a = verify_zk(&program, &public_input, &proof_a).unwrap().read;
    let read_b = verify_zk(&program, &public_input, &proof_b).unwrap().read;
    assert_eq!(read_a.scalars.len(), read_b.scalars.len());
    let public = |e: &verifier::E| e.c2 == 0 && e.c1 == 0 && e.c0 < 1 << 40;
    let mut repeated = 0;
    let mut sent = Vec::new();
    for (x, y) in read_a.scalars.iter().zip(&read_b.scalars) {
        if public(x) || public(y) {
            continue;
        }
        repeated += usize::from(x == y);
        sent.extend([x.c0, x.c1, y.c0, y.c1]);
        // A digest is read as two scalars whose top limbs are zero; any other top limb is a sent one.
        if x.c2 != 0 || y.c2 != 0 {
            sent.extend([x.c2, y.c2]);
        }
    }
    assert_eq!(repeated, 0, "a sent value repeats across the two witnesses");
    // The opened symbols of every Merkle opening, the zeros a leaf begins with left out.
    let symbols: Vec<u64> = (read_a.openings.iter().chain(&read_b.openings))
        .flatten()
        .flat_map(|path| path.leaf.iter().map(|word| word.0))
        .filter(|&word| word != 0)
        .collect();
    for (what, words) in [("sent scalars", &sent), ("opened symbols", &symbols)] {
        let n = words.len() as f64;
        assert!(n > 1000.0, "{what}: {n} words");
        let ones: u64 = words.iter().map(|w| u64::from(w.count_ones())).sum();
        let deviation = (ones as f64 - 32.0 * n) / (16.0 * n).sqrt();
        assert!(deviation.abs() < 6.0, "{what}: {deviation:.1} sigma off balance");
        for bit in 0..64 {
            let set = words.iter().filter(|&&w| w >> bit & 1 == 1).count() as f64;
            let deviation = (set - n / 2.0) / (n / 4.0).sqrt();
            assert!(
                deviation.abs() < 6.0,
                "{what}: bit {bit} {deviation:.1} sigma off balance"
            );
        }
    }
}

/// Proves `count` zk proofs, round robin over programs of several sizes (so several zk layouts) and every rate, each
/// from its own seed, on `threads` threads, and returns the hiding checks' rejections and the proofs made (`doc/zk-mode.md`,
/// 3.7b, "Failure probabilities and completeness"). Every eighth proof is verified.
fn count_rejections(count: usize, threads: usize) -> (usize, usize) {
    let sizes = [64usize, 512, 2048, 8192];
    let programs: Vec<Program> = sizes
        .iter()
        .map(|steps| {
            let replacements = BTreeMap::from([("LOOP_STEPS_PLACEHOLDER".to_string(), steps.to_string())]);
            Program::from(compile(
                &parse_with_replacements(SOURCE, &replacements).expect("parse zkDSL program"),
            ))
        })
        .collect();
    let (secret, _) = two_witnesses();
    let (witness, public_input) = witness(secret);
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let (mut rejected, mut proved) = (0, 0);
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= count {
                            return (rejected, proved);
                        }
                        let program = &programs[i % sizes.len()];
                        let rate = 1 + (i / sizes.len()) % 4;
                        let mut seed = [0u8; 32];
                        seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
                        let before = pcs::zk_checks::rejections();
                        let (proof, _) =
                            prove_zk(program, &witness, public_input, rate, &mut ZkStream::new(seed)).unwrap();
                        rejected += pcs::zk_checks::rejections() - before;
                        proved += 1;
                        if i.is_multiple_of(8) {
                            verify_zk(program, &public_input, &proof).expect("an honest zk proof verifies");
                        }
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .map(|w| w.join().unwrap())
            .fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1))
    })
}

/// The hiding checks pass at random challenges on proofs of four program sizes at rates 1 and 2.
#[test]
fn the_hiding_checks_pass_on_varied_proofs() {
    let (rejected, proved) = count_rejections(8, 2);
    assert_eq!((rejected, proved), (0, 8));
}

/// `Pr[not G]` measured: the hiding checks' rejections over `ZK_COUNTER_PROOFS` (default 2000) zk proofs of varied
/// programs and rates.
/// `cargo test --release -p stable_lean_vm_core --test verifiers count_zk_rejections -- --ignored --nocapture`
#[test]
#[ignore = "long measurement"]
fn count_zk_rejections() {
    let count = std::env::var("ZK_COUNTER_PROOFS").map_or(2000, |v| v.parse().unwrap());
    let threads = std::env::var("ZK_COUNTER_THREADS").map_or(4, |v| v.parse().unwrap());
    let start = std::time::Instant::now();
    let (rejected, proved) = count_rejections(count, threads);
    println!(
        "{rejected} rejections in {proved} zk proofs ({:.0} s)",
        start.elapsed().as_secs_f64()
    );
    assert_eq!(rejected, 0);
}
