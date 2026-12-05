//! The pinned digest of the TzEL program, `programs/tzel/tzel.elf`.
//!
//! The digest of a program's public statement seeds every proof's transcript, and the verifier
//! recomputes it from the program. It is streamed into the hasher (the bytecode table is never
//! built), so a change to that streaming, to the hasher or to the statement's encoding moves it.
//! This catches such a change without a proof, natively and in the wasm32 test run
//! (`.github/workflows/tzel-wasm32.yml`), where the hasher runs on `simd128`.
//!
//! The value is the one the earlier code, which built the table and hashed its bytes (2cea683),
//! gives for the same ELF.

use leanvm::Program;

const TZEL_ELF: &[u8] = include_bytes!("../../../programs/tzel/tzel.elf");

#[test]
fn tzel_program_digest_is_pinned() {
    let program = Program::from_elf(TZEL_ELF).expect("valid tzel.elf");
    let hex: String = program.digest().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex, "55f6c5386b291e74d866ea74621513431d428295dbdf4ec42858c8b469a9beff",
        "the TzEL program digest moved: a guest change (tzel.elf) or a change to the digest's encoding"
    );
}
