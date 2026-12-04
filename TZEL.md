# leanVM for TzEL

This is Trilitech's fork of [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM). TzEL, the
post-quantum shielded pool ([trilitech/tzel](https://github.com/trilitech/tzel)), uses it to prove and
verify its transactions.

## Status

- **Base:** upstream `riscv-exploration` at `0df5d476c8` ("rec: aggregation trees over zero-knowledge
  leaves (#624)", 2026-10-13). This is the RISC-V (rv64im) leanVM with zero-knowledge proofs (`crates/zk`).
- **Upstream:** the RISC-V line is no longer developed. In November 2026 upstream returned to the leanISA
  machine on `main`, which is not zero knowledge. The leanVM team has said the RISC-V line may come back
  for zkEVM work. We rebase onto upstream if and when that happens.
- **Not audited.** Upstream marks leanVM as not production ready. Treat this fork the same way until it
  has been audited.

## Branch `tzel`

The `tzel` branch is the base commit plus our changes, one commit each:

1. Build on Rust 1.93 and on 32-bit targets (wasm32).
2. `zk` builds for wasm32, without OS randomness. Verification draws none.
3. The TzEL program (`programs/tzel`: guest statement and host). The workspace builds only the crates,
   the SDK and the TzEL host. The other programs and binaries stay in the tree, outside the workspace.
4. TzEL's statement changes, imported from the TzEL repository's history (review fixes, LMS spend
   authorization, keeping guest code out of verifier builds).
5. A software carry-less multiply built from 64-bit integer multiplies: BearSSL's `bmul64` and a 3-limb
   Karatsuba for GF(2^192). It is used where there is no PCLMUL or PMULL, as on wasm32. It cuts proof
   verification inside the Tezos smart-rollup WASM PVM about 14x (2.12e10 to 1.49e9 instructions per
   proof), bit for bit identical to the previous code.

## Building

The workspace needs Rust 1.93 or newer: `cargo test --release --workspace`. The TzEL guest is its own
workspace, built by `programs/build.sh`; its ELF is checked in at `programs/tzel/tzel.elf`.

## License

Same as upstream: MIT or Apache-2.0, at your option (`LICENSE-MIT`, `LICENSE-APACHE`).
