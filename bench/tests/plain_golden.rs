//! The plain (non-zk) path's proofs are upstream's, byte for byte. `identical_proofs` compares the stable prover with
//! the experimental one, but both build from this tree's patched sources, so it cannot see a change to the plain path
//! both share. This test pins the plain proofs of two Fibonacci-in-the-exponent programs, at the four rates, to the
//! Keccak-256 digests upstream gives.
//!
//! The plain prover takes no randomness: its proof is a function of the program, the public input and the rate.
//!
//! How the digests were made: this file, its digests aside, was copied into `bench/tests/` of a worktree of upstream
//! `0785ceebea` (under `target/tmp`, removed afterwards) and run there with
//! `PLAIN_GOLDEN_PRINT=1 cargo +1.97.1 test --release -p leanvm-bench --test plain_golden -- --nocapture`
//! (the 1.93 toolchain does not know `cfg_select`), which prints the digests instead of checking them. The same
//! command in this tree prints the same digests.

use isa::{Program, Prover};
use stable_lean_vm_core::StableProver;
use verifier::{E, K};
use zkdsl_compiler::{compile, parse};

/// Upstream `0785ceebea`'s digests: `(fib_n, log_inv_rate, Keccak-256 of the proof)`.
#[rustfmt::skip]
const GOLDEN: [(usize, usize, &str); 8] = [
    (1000, 1, "45f706e276be5138c4d37e68b7a5f5b1a48efb8dfbe8fe2d2bf21e00fff2de84"),
    (1000, 2, "3ad9edd374e017880369b874540ec38a1395ae9d405e0ea08f36995c4f372f74"),
    (1000, 3, "0fa9ae3dbe5f4c5757c57cd83c0ca43b40eb5eb55c2e9cb67a952eda4d73b870"),
    (1000, 4, "e9217932c17850d215e4b9e70419c6db5a770d0528b95ebd77104e1584b5613e"),
    (3000, 1, "bd41f3321068882571693f4ebd27dd4bc6e3338cf46d1070bcb034b49fc70104"),
    (3000, 2, "c7aeadfe9abaf6a86931197208a127d19daf0c1a728334852ae140ab747fffd4"),
    (3000, 3, "c9a4182d3a0212c71590e9dddc33944c7dcd9346a7fd062d52a767d60e63596a"),
    (3000, 4, "a553a9459830c4cea08fe6ee6d61cfab5151c6da73450f12c5cb37f3c9fb044e"),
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
    StableProver::init();
    for (fib_n, rate, golden) in GOLDEN {
        let (src, pi) = fibonacci_program(fib_n);
        let program = Program::from(compile(&parse(&src).unwrap()));
        let (proof, _) = StableProver::prove(&program, &[], pi, rate).expect("the Fibonacci program proves");
        let statement = stable_lean_vm_core::cpu::public_input_bytes(&pi.map(Into::into));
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
