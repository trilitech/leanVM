//! The zk mode's public parts (`doc/zk-mode.md`): its Fiat-Shamir IV, its stack, and the randomness stream its
//! prover draws from.
//!
//! A zk-mode proof is the plain protocol over a hiding commitment (level 0's lanes padded past their power of two and
//! a group of four uniform lanes after the data), with the reductions' scalars under one-time pads whose keys are
//! committed, and an outer proof ([`outer`]) that the verifier's checks on the padded values hold.

pub mod outer;
pub mod record;
pub mod spartan;

use crate::hash::{Digest, STATE_LANES, keccak_f, keccak_hash};
use crate::layout::{MAX_STACKED_LOG, MIN_STACKED_LOG};
use crate::whir::{INITIAL_FOLDING_FACTOR, whir_zk_queries};

/// The tag a zk-mode proof's Fiat-Shamir IV hashes before the program's, so that no challenge of one mode is one of
/// the other.
pub const ZK_TAG: &[u8] = b"leanvm-zk-v1";

/// The zk-mode Fiat-Shamir IV of a program whose plain IV is `iv`: `Keccak-256(ZK_TAG || iv)`.
pub fn zk_fiat_shamir_iv(iv: &[u8; 32]) -> [u8; 32] {
    keccak_hash(&[ZK_TAG, iv].concat()).0
}

/// Uniform lanes a zk-mode stack ends its committed lanes with.
pub const RANDOM_GROUP: usize = 4;

/// The words of a zk-mode level-0 leaf's salt, uniform and drawn by the prover (`doc/zk-mode.md`, "The salts"): an
/// unopened leaf keeps 256 bits of min-entropy whatever the rest of the proof reveals.
pub const SALT_WORDS: usize = 4;

/// The key commitment's lanes (`doc/zk-mode.md`, "The key vector"): the random group at lanes `0..4`, the key vector
/// at lanes [`KEY_DATA_LANES`], one more uniform lane at [`KEY_LAST_LANE`], the rest absent. Its opening is in the
/// clear, so its uniform lanes must mask the lane-fold tables and the folded lane whole: lane 0 reaches the folded
/// lane's top coefficient, and the last lane sets every fold bit the data lanes set.
pub const KEY_DATA_LANES: std::ops::Range<usize> = 4..7;
pub const KEY_LAST_LANE: usize = 7;

/// A zk-mode stack's level-0 lanes. The stack's: the data, zero lanes up to `group`, the [`RANDOM_GROUP`] uniform
/// lanes from `group`, then absent lanes. The key commitment's (`keys`): [`KEY_DATA_LANES`] and its own uniform lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkStack {
    pub stack_log: usize,
    /// The first lane of the random group, a multiple of [`RANDOM_GROUP`]: 0 for the key commitment.
    pub group: usize,
    /// The key commitment's layout.
    pub keys: bool,
}

impl ZkStack {
    /// The lanes the commitment encodes: the data, the zeros and the uniform lanes.
    pub fn lanes(&self) -> usize {
        if self.keys {
            KEY_LAST_LANE + 1
        } else {
            self.group + RANDOM_GROUP
        }
    }

    /// The lane the data starts at.
    pub fn data_lane(&self) -> usize {
        if self.keys { KEY_DATA_LANES.start } else { 0 }
    }

    /// The uniform lanes, in the order their words are drawn.
    pub fn random_lanes(&self) -> Vec<usize> {
        let group = self.group..self.group + RANDOM_GROUP;
        if self.keys {
            group.chain([KEY_LAST_LANE]).collect()
        } else {
            group.collect()
        }
    }

    /// The key commitment's group claim: its four uniform lanes from 0, aligned (`doc/zk-mode.md`, "The group
    /// claim"). The stack's opening has none.
    pub(crate) fn group_slice(&self) -> Option<crate::GroupSlice> {
        let lane_vars = self.stack_log - INITIAL_FOLDING_FACTOR;
        self.keys.then_some(crate::GroupSlice {
            offset: (self.group << lane_vars) as u64,
            variables: lane_vars + 2,
        })
    }

    /// How its opening runs: the stack's hides its level-0 messages, the key commitment's sends them in the clear.
    pub(crate) fn opening(&self) -> crate::whir::ZkOpening {
        if self.keys {
            crate::whir::ZkOpening::Clear
        } else {
            crate::whir::ZkOpening::Hidden
        }
    }
}

/// The zk-mode stack of a plain layout's `2^stack_log`-word stack whose data fills `stack_lanes` lanes: the least
/// stack of at least that size with room for the group behind the data and a zk query table at `log_inv_rate`
/// (`doc/zk-mode.md`, "The zk layout"). `None` when no stack in the window has both.
pub fn zk_stack(stack_log: usize, stack_lanes: usize, log_inv_rate: usize) -> Option<ZkStack> {
    (stack_log..=MAX_STACKED_LOG).find_map(|log| {
        // The data's lanes at this size: each doubling halves them, rounding up.
        let lanes = stack_lanes.div_ceil(1 << (log - stack_log));
        let group = lanes.next_multiple_of(RANDOM_GROUP);
        (group + RANDOM_GROUP <= 1 << INITIAL_FOLDING_FACTOR && whir_zk_queries(log, log_inv_rate).is_some()).then_some(
            ZkStack {
                stack_log: log,
                group,
                keys: false,
            },
        )
    })
}

/// The key commitment's stack for a key vector of `words` words: the least at least `MIN_STACKED_LOG` whose
/// [`KEY_DATA_LANES`] hold them and that has a zk query table at `log_inv_rate`.
pub fn zk_key_stack(words: usize, log_inv_rate: usize) -> Option<ZkStack> {
    (MIN_STACKED_LOG..=MAX_STACKED_LOG).find_map(|log| {
        let capacity = KEY_DATA_LANES.len() << (log - INITIAL_FOLDING_FACTOR);
        (words <= capacity && whir_zk_queries(log, log_inv_rate).is_some()).then_some(ZkStack {
            stack_log: log,
            group: 0,
            keys: true,
        })
    })
}

/// The source of a zk-mode prover's randomness: uniform 64-bit words, each one `K` element. The prover draws in the
/// order `doc/zk-mode.md` gives ("Commit"), on one thread.
pub trait ZkRandomness {
    fn next_word(&mut self) -> u64;
}

/// The tag word of [`ZkStream`]'s blocks: the bytes `"leanvmzk"`, little-endian.
const STREAM_TAG: u64 = u64::from_le_bytes(*b"leanvmzk");
/// Words a block of [`ZkStream`] gives: the duplex rate's lanes.
const STREAM_BLOCK: usize = 16;

/// A counter-mode Keccak stream from a 32-byte seed: block `b` is lanes 0 to 15 of Keccak-f\[1600\] applied to the
/// state `[s_0, s_1, s_2, s_3, b, STREAM_TAG, 0, ...]`, `s_i` the seed's words, little-endian. The seed must be secret
/// and serve one proof.
#[derive(Clone, Debug)]
pub struct ZkStream {
    seed: [u64; 4],
    block: u64,
    words: [u64; STREAM_BLOCK],
    used: usize,
}

impl ZkStream {
    pub fn new(seed: [u8; 32]) -> Self {
        Self {
            seed: Digest(seed).words(),
            block: 0,
            words: [0; STREAM_BLOCK],
            used: STREAM_BLOCK,
        }
    }
}

impl ZkRandomness for ZkStream {
    fn next_word(&mut self) -> u64 {
        if self.used == STREAM_BLOCK {
            let mut state = [0u64; STATE_LANES];
            state[..4].copy_from_slice(&self.seed);
            state[4] = self.block;
            state[5] = STREAM_TAG;
            keccak_f(&mut state);
            self.words.copy_from_slice(&state[..STREAM_BLOCK]);
            self.block += 1;
            self.used = 0;
        }
        self.used += 1;
        self.words[self.used - 1]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Block `b` is the permutation of its own state, and the words come out in order across blocks.
    #[test]
    fn stream_is_the_counter_mode_permutation() {
        let seed: [u8; 32] = core::array::from_fn(|i| i as u8);
        let mut stream = ZkStream::new(seed);
        let words: Vec<u64> = (0..40).map(|_| stream.next_word()).collect();
        for b in 0..3u64 {
            let mut state = [0u64; STATE_LANES];
            for (lane, chunk) in state.iter_mut().zip(seed.as_chunks::<8>().0) {
                *lane = u64::from_le_bytes(*chunk);
            }
            state[4] = b;
            state[5] = u64::from_le_bytes(*b"leanvmzk");
            keccak_f(&mut state);
            let at = 16 * b as usize;
            let n = (40 - at).min(16);
            assert_eq!(&words[at..at + n], &state[..n], "block {b}");
        }
    }

    /// The group fits behind the data, the stack grows when it does not, and rate 1/2 never takes the least stack.
    #[test]
    fn zk_stack_leaves_room_for_the_group() {
        assert_eq!(
            zk_stack(20, 13, 2),
            Some(ZkStack {
                stack_log: 20,
                group: 16,
                keys: false
            })
        );
        assert_eq!(
            zk_stack(20, 60, 2),
            Some(ZkStack {
                stack_log: 20,
                group: 60,
                keys: false
            })
        );
        assert_eq!(
            zk_stack(20, 61, 2),
            Some(ZkStack {
                stack_log: 21,
                group: 32,
                keys: false
            })
        );
        assert_eq!(
            zk_stack(MIN_STACKED_LOG, 3, 1).map(|s| s.stack_log),
            Some(MIN_STACKED_LOG + 1)
        );
        assert_eq!(zk_stack(MAX_STACKED_LOG, 64, 1), None);
    }

    /// The key commitment's stack holds its words in its three data lanes, at the least size with a zk table.
    #[test]
    fn zk_key_stack_holds_the_keys_in_its_data_lanes() {
        let lane = 1usize << (MIN_STACKED_LOG + 1 - INITIAL_FOLDING_FACTOR);
        for (words, rate, log) in [
            (1, 2, MIN_STACKED_LOG),
            (3 * lane, 2, MIN_STACKED_LOG + 1),
            (3 * lane + 1, 2, MIN_STACKED_LOG + 2),
            (1, 1, MIN_STACKED_LOG + 1),
        ] {
            let stack = zk_key_stack(words, rate).unwrap();
            assert_eq!(stack.stack_log, log, "{words} words at rate {rate}");
            assert_eq!(
                (stack.lanes(), stack.data_lane(), stack.random_lanes()),
                (8, 4, vec![0, 1, 2, 3, 7])
            );
        }
    }
}
