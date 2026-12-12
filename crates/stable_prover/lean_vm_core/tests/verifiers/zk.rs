//! The zk mode (`doc/zk-mode.md`) end to end: a program with private advice, proved twice from one witness and once
//! from another with the same public input.

use isa::Program;
use lean_vm_core::cpu::{prove, prove_zk, public_input_bytes, verify, verify_zk};
use primitives::field::F128;
use std::collections::BTreeMap;
use verifier::zk::ZkStream;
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

fn word(seed: u64) -> F128 {
    F128::new(
        seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
        seed.rotate_left(29) ^ 0xA5A5,
    )
}

/// The hint streams of a run, by name.
type Witness = Vec<(String, Vec<Vec<F128>>)>;

/// A witness of the program and its public input.
fn witness(secret: [F128; 4]) -> (Witness, [F128; 2]) {
    (
        vec![("secret".to_string(), vec![secret.to_vec()])],
        [secret[0] * secret[1], secret[2] + secret[3]],
    )
}

/// Two witnesses with one public input: the factors scaled by `k` and `1 / k`, the summands shifted by `e`.
fn two_witnesses() -> ([F128; 4], [F128; 4]) {
    let a = [word(1), word(2), word(3), word(4)];
    let (k, e) = (word(5), word(6));
    (a, [a[0] * k, a[1] * k.inv(), a[2] + e, a[3] + e])
}

fn prove_with(program: &Program, secret: [F128; 4], seed: u8) -> (Vec<u8>, [F128; 2]) {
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
    other[1] += F128::ONE;
    assert!(verify_zk(&program, &other, &proof).is_err(), "another statement");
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

/// Every scalar of a zk proof (the absorbed front of its bytes, in transcript order) is bound: changing any one is
/// refused, the folded padding's included.
#[test]
fn every_zk_scalar_is_bound() {
    let program = program();
    let (secret, _) = two_witnesses();
    let (proof, public_input) = prove_with(&program, secret, 6);
    let input = public_input_bytes(&public_input);
    let scalars = verify_zk(&program, &public_input, &proof).unwrap().read.scalars.len();
    for i in 0..scalars {
        let mut bad = proof.clone();
        bad[16 * i + 3] ^= 0x01;
        assert!(
            verifier::verify_execution_zk(program.bytecode(), &input, &bad).is_err(),
            "scalar {i} of {scalars}"
        );
    }
}
