//! The plain (non-zk) path's proofs are upstream's, byte for byte. `identical_proofs` compares the CPU tiers' copies of
//! the prover, but all build from this tree's patched sources, so it cannot see a change to the plain path they
//! share. This test pins the plain proofs of two Fibonacci-in-the-exponent programs, at the four rates, to the
//! Keccak-256 digests upstream gives.
//!
//! The plain prover takes no randomness: its proof is a function of the program, the public input and the rate.
//!
//! How the digests were made: this file, its digests aside, was copied into `bench/tests/` of a worktree of upstream
//! `ce9d18fe26` (under `target/tmp`, removed afterwards) and run there with
//! `PLAIN_GOLDEN_PRINT=1 cargo +1.97.1 test --release -p leanvm-bench --test plain_golden -- --nocapture`
//! (the 1.93 toolchain does not know `cfg_select`), which prints the digests instead of checking them. The same
//! command in this tree prints the same digests.

use dispatch::TieredProver;
use isa::Program;
use verifier::{E, K};
use zkdsl_compiler::{compile, parse};

/// Upstream `ce9d18fe26`'s digests: `(fib_n, log_inv_rate, Keccak-256 of the proof)`.
#[rustfmt::skip]
const GOLDEN: [(usize, usize, &str); 8] = [
    (1000, 1, "73bd1df6e95b210b3146d734000a6eafa68dd15d8355a31abc65ee8eb5307fc4"),
    (1000, 2, "89c19823603b0d0364a02ccc8855dc099760ee3725b6331591ea2e6cae2accc0"),
    (1000, 3, "2f196e18d01e1ae7843f39bf291f2ddbfd6142cfc90a471485d5741f5d860f26"),
    (1000, 4, "27fc759740c7bec11be891a711af0004a09678a35098147274da011e3904ce6a"),
    (3000, 1, "2b288f74b1cdae9a15e917ff4d75596a3517b29d1aa4e56a02ae6061733a6905"),
    (3000, 2, "de39f58f2f0c941ee96d0ab4c7cd8da4e323baa6481f3f6266d91143c94e2585"),
    (3000, 3, "902e814f885ef6b96f9f28401b519eba2955b1b8ce8f06392e15d85e4bd03d54"),
    (3000, 4, "47cc3135de80dd5200b5b9af05a614c486b4b7bcaaf896e8b86fcf0634226375"),
];

/// Fibonacci in the exponent over `fib_n` steps, `bench/src/fibonacci.rs`'s program: its zkDSL source and its
/// public input `[g^{F(fib_n)}, 0]`.
fn fibonacci_program(fib_n: usize) -> (String, [E; 2]) {
    const UNROLL: usize = 1000;
    assert!(fib_n >= UNROLL && fib_n.is_multiple_of(UNROLL));
    let blocks = fib_n / UNROLL;
    let (mut previous, mut current) = (K(1), K(2));
    for _ in 1..=fib_n {
        let next = previous * current;
        previous = current;
        current = next;
    }
    let mut body = String::from("        b = x * x\n        f0 = buff[b]\n        f1 = buff[b * GEN]\n");
    for j in 2..=UNROLL + 1 {
        body.push_str(&format!("        f{j} = f{} * f{}\n", j - 2, j - 1));
    }
    body.push_str(&format!("        buff[b * GEN ** 2] = f{UNROLL}\n"));
    body.push_str(&format!("        buff[b * GEN ** 3] = f{}\n", UNROLL + 1));
    let publish = format!("    p = 1\n    p[1] = buff[GEN ** {}]\n", 2 * blocks);
    let src = format!(
        "def main():\n\
        \x20   buff = HeapBuf({size})\n\
        \x20   buff[1] = 1\n\
        \x20   buff[GEN] = GEN\n\
        \x20   for x in mul_range(1, GEN ** {blocks}):\n\
        {body}\
        {publish}\
        \x20   return\n",
        size = 2 * blocks + 2,
    );
    (src, [E::from(previous), E::ZERO])
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn plain_proofs_match_upstream() {
    let print = std::env::var_os("PLAIN_GOLDEN_PRINT").is_some();
    TieredProver::init();
    for (fib_n, rate, golden) in GOLDEN {
        let (src, pi) = fibonacci_program(fib_n);
        let program = Program::from(compile(&parse(&src).unwrap()));
        let (proof, _) = TieredProver::prove(&program, &[], pi, rate).expect("the Fibonacci program proves");
        let statement = lean_vm_core::cpu::public_input_bytes(&pi.map(Into::into));
        verifier::verify_execution(program.bytecode(), &statement, &proof).unwrap();
        let digest = hex(&keccak256::hash(&proof));
        if print {
            println!("    ({fib_n}, {rate}, \"{digest}\"),");
        } else {
            assert_eq!(
                digest, golden,
                "Fibonacci {fib_n}, rate {rate}: the plain proof differs from upstream's"
            );
        }
    }
}
