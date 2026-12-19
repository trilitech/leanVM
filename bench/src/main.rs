//! Benchmark CLI for signature and blob proofs, recursion, signing, and the Fibonacci demo.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use clap::{Parser, Subcommand};
use dispatch::TieredProver as P;

mod benchmark;
mod fibonacci;
mod prove_file;
mod report;
mod signing;

/// Run the CLI's command.
fn run(cli: Cli) {
    P::set_num_threads(cli.threads);
    P::set_low_memory(cli.low_memory);
    P::init();
    let plan = bench_harness::Plan::new(cli.repeat, cli.cooldown);
    if cli.tracing && !matches!(&cli.command, Command::Recursion { .. }) {
        bench_harness::init_tracing();
    }
    match cli.command {
        Command::Aggregate { xmss, sphincs, blobs } => {
            benchmark::run_aggregation(xmss, sphincs, blobs, cli.log_inv_rate, plan);
        }
        Command::Recursion {
            n,
            xmss_per_leaf,
            sphincs_per_leaf,
            blobs_per_leaf,
            leaf_log_inv_rate,
        } => {
            benchmark::run_recursion(
                n,
                xmss_per_leaf,
                sphincs_per_leaf,
                blobs_per_leaf,
                leaf_log_inv_rate.unwrap_or(cli.log_inv_rate),
                cli.log_inv_rate,
                cli.tracing,
                plan,
            );
        }
        Command::Fibonacci { n, zk_seed, proof_out } => {
            fibonacci::run_fibonacci(n, cli.log_inv_rate, zk_seed, proof_out.as_deref(), plan)
        }
        Command::Prove {
            source,
            replace,
            witness_file,
            zk_seed,
            out_dir,
        } => {
            let request = prove_file::Request {
                source,
                replacements: replace,
                witness_file,
                log_inv_rate: cli.log_inv_rate,
                zk_seed,
                out_dir,
            };
            prove_file::run(&request).unwrap_or_else(|e| panic!("{e}"));
        }
        Command::Sign { xmss, sphincs, json } => signing::run_signing(xmss, sphincs, cli.threads, json, plan),
    }
}

#[derive(Parser)]
#[command(name = "leanvm-bench")]
struct Cli {
    /// WHIR inverse-rate logarithm (1 through 4).
    #[arg(
        long,
        global = true,
        default_value_t = 1,
        value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(1..=4)
    )]
    log_inv_rate: usize,

    /// Enable hierarchical timing traces. Use RUST_LOG to adjust verbosity.
    #[arg(long, global = true)]
    tracing: bool,

    /// Measured proving passes after warmup.
    #[arg(
        long,
        global = true,
        default_value_t = 1,
        value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(1..)
    )]
    repeat: usize,

    /// Thread count (0: one per physical core).
    #[arg(long, global = true, default_value_t = 0)]
    threads: usize,

    /// Lower peak memory, slower proving (`lean_vm::set_low_memory`).
    #[arg(long, global = true)]
    low_memory: bool,

    /// Idle seconds before each measured pass.
    #[arg(long, global = true, default_value_t = 2)]
    cooldown: u64,

    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Prove signatures and blobs, then verify the proof. At least one count must be nonzero.
    Aggregate {
        /// leanXMSS signatures to aggregate.
        #[arg(long, default_value = "0")]
        xmss: usize,
        /// leanSPHINCS signatures to aggregate.
        #[arg(long, default_value = "0")]
        sphincs: usize,
        /// Blobs in one LeanDA commitment (128 KiB each).
        #[arg(
            long,
            default_value_t = 0,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(0..=lean_da::DA_MAX_ROWS as u64)
        )]
        blobs: usize,
    },
    /// Aggregate n child proofs into one proof.
    Recursion {
        /// Number of child aggregates.
        #[arg(long, default_value = "2")]
        n: usize,
        /// leanXMSS signatures in each child. Sets the child proof's committed size,
        /// which is what the recursion cost should be quoted against.
        #[arg(long, default_value = "900")]
        xmss_per_leaf: usize,
        /// leanSPHINCS signatures in each child, on top of the leanXMSS ones.
        #[arg(long, default_value = "0")]
        sphincs_per_leaf: usize,
        /// Blobs in each child's LeanDA commitment. Use --xmss-per-leaf 0 for blobs alone.
        #[arg(
            long,
            default_value_t = 0,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(0..=lean_da::DA_MAX_ROWS as u64)
        )]
        blobs_per_leaf: usize,
        /// WHIR inverse-rate logarithm of the leaves (1 through 4)
        #[arg(
            long,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(1..=4)
        )]
        leaf_log_inv_rate: Option<usize>,
    },
    /// Prove and verify Fibonacci in the exponent (demo).
    Fibonacci {
        /// Number of recurrence steps.
        #[arg(long, default_value = "2000000")]
        n: usize,
        /// Prove in zk mode (`doc/zk-mode.md`), the randomness the stream of this 32-byte seed, in hex. The same seed
        /// gives the same proof.
        #[arg(long, value_parser = parse_seed)]
        zk_seed: Option<[u8; 32]>,
        /// Write the proof's bytes to this file.
        #[arg(long)]
        proof_out: Option<std::path::PathBuf>,
    },
    /// Prove a zkDSL program and its statement from its source file, check the proof, and write `bytecode.bin`,
    /// `public_input.bin` and `proof.bin` as `formal/lean_vm/scripts/export-rust.sh` does. The statement is the
    /// source's `# public_input:` and `# witness` annotations.
    Prove {
        /// The zkDSL source.
        source: std::path::PathBuf,
        /// A placeholder's value, `NAME=VALUE`, as `parse_with_replacements` takes it. Repeatable.
        #[arg(long, value_parser = parse_replacement)]
        replace: Vec<(String, String)>,
        /// More `# witness <name>: <elt>, ...` lines, after the source's own.
        #[arg(long)]
        witness_file: Option<std::path::PathBuf>,
        /// Prove in zk mode, the randomness the stream of this 32-byte seed, in hex.
        #[arg(long, value_parser = parse_seed)]
        zk_seed: Option<[u8; 32]>,
        /// The directory the case files are written to.
        #[arg(long)]
        out_dir: std::path::PathBuf,
    },
    /// Generate keys and sign with each on the prover's thread pool, then verify. At least one count must be nonzero.
    Sign {
        /// leanXMSS keys per measured pass.
        #[arg(long, default_value = "0")]
        xmss: usize,
        /// leanSPHINCS keys per measured pass.
        #[arg(long, default_value = "0")]
        sphincs: usize,
        /// Print, in place of the report, the times as Bencher Metric Format, which CI compares.
        #[arg(long)]
        json: bool,
    },
}

/// `NAME=VALUE`.
fn parse_replacement(text: &str) -> Result<(String, String), String> {
    let (name, value) = text.split_once('=').ok_or("a replacement is NAME=VALUE")?;
    Ok((name.to_string(), value.to_string()))
}

/// A 32-byte seed from 64 hex digits.
fn parse_seed(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 || !hex.is_ascii() {
        return Err("a seed is 64 hex digits".to_string());
    }
    let mut seed = [0u8; 32];
    for (byte, pair) in seed.iter_mut().zip(hex.as_bytes().as_chunks::<2>().0) {
        let pair = std::str::from_utf8(pair).map_err(|e| e.to_string())?;
        *byte = u8::from_str_radix(pair, 16).map_err(|e| e.to_string())?;
    }
    Ok(seed)
}

fn main() {
    let cli = Cli::parse();
    eprintln!("prover tier: {:?}", dispatch::tier());
    run(cli)
}
