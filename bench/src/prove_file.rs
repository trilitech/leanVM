//! Prove any zkDSL program from its source file, plainly or in zk mode from a seed, and write the case files the
//! formal verifiers read (`formal/lean_vm/scripts/export-rust.sh`): `bytecode.bin`, `public_input.bin`, `proof.bin`.
//!
//! The statement is the source's annotations, as `crates/zkdsl_compiler/tests/suite/py_source.rs` reads them: `#
//! public_input: <elt>, <elt>` (two zeros when absent) and one `# witness <name>: <elt>, ...` line per hint entry.
//! A witness file holds more `# witness` lines, for advice kept out of the source.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use isa::{Program, pretty_f64};
use primitives::field::F128;
use stable_lean_vm_core::cpu::{from_scalar, prove, prove_zk, public_input_bytes, verify, verify_zk};
use verifier::zk::ZkStream;
use zkdsl_compiler::{compile, parse_const, parse_with_replacements};

/// What to prove and where to write it.
pub struct Request {
    pub source: PathBuf,
    pub replacements: Vec<(String, String)>,
    pub witness_file: Option<PathBuf>,
    pub log_inv_rate: usize,
    pub zk_seed: Option<[u8; 32]>,
    pub out_dir: PathBuf,
}

/// The two field elements of a `# public_input:` line.
fn public_input(src: &str) -> Result<Option<[F128; 2]>, String> {
    let Some(rest) = src.lines().find_map(|line| line.trim().strip_prefix("# public_input:")) else {
        return Ok(None);
    };
    let parts: Vec<&str> = rest.split(',').collect();
    let [first, second] = parts[..] else {
        return Err(format!("`# public_input:` needs two field elements, got `{rest}`"));
    };
    Ok(Some([
        from_scalar(parse_const(first)?),
        from_scalar(parse_const(second)?),
    ]))
}

/// The `# witness <name>: <elt>, ...` lines of `text`, appended to `streams` in order.
fn witness(text: &str, streams: &mut Vec<(String, Vec<Vec<F128>>)>) -> Result<(), String> {
    for rest in text.lines().filter_map(|line| line.trim().strip_prefix("# witness ")) {
        let (name, values) = rest.split_once(':').ok_or("`# witness` needs `name: values`")?;
        let entry = values
            .split(',')
            .map(|value| parse_const(value).map(from_scalar))
            .collect::<Result<Vec<_>, _>>()?;
        match streams.iter_mut().find(|(stream, _)| stream == name.trim()) {
            Some((_, entries)) => entries.push(entry),
            None => streams.push((name.trim().to_string(), vec![entry])),
        }
    }
    Ok(())
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))
}

/// Prove the request's statement, check the proof, and write the case files.
pub fn run(request: &Request) -> Result<(), String> {
    let src = read(&request.source)?;
    let replacements: BTreeMap<String, String> = request.replacements.iter().cloned().collect();
    let program = Program::from(compile(&parse_with_replacements(&src, &replacements)?));
    let public_input = public_input(&src)?.unwrap_or([F128::ZERO; 2]);
    let mut streams = Vec::new();
    witness(&src, &mut streams)?;
    if let Some(path) = &request.witness_file {
        witness(&read(path)?, &mut streams)?;
    }
    let start = std::time::Instant::now();
    let (proof, stats) = match request.zk_seed {
        Some(seed) => prove_zk(
            &program,
            &streams,
            public_input,
            request.log_inv_rate,
            &mut ZkStream::new(seed),
        ),
        None => prove(&program, &streams, public_input, request.log_inv_rate),
    }
    .map_err(|e| format!("prove: {e:?}"))?;
    let seconds = start.elapsed().as_secs_f64();
    let start = std::time::Instant::now();
    match request.zk_seed {
        Some(_) => verify_zk(&program, &public_input, &proof),
        None => verify(&program, &public_input, &proof),
    }
    .map_err(|e| format!("the proof does not verify: {e:?}"))?;
    let verify_ms = start.elapsed().as_secs_f64() * 1e3;
    let out = &request.out_dir;
    std::fs::create_dir_all(out).map_err(|e| format!("create {}: {e}", out.display()))?;
    let bytecode: Vec<u8> = (program.stacked_bytecode().iter())
        .flat_map(|word| word.to_le_bytes())
        .collect();
    for (name, bytes) in [
        ("bytecode.bin", bytecode),
        ("public_input.bin", public_input_bytes(&public_input).to_vec()),
        ("proof.bin", proof.clone()),
    ] {
        std::fs::write(out.join(name), bytes).map_err(|e| format!("write {name}: {e}"))?;
    }
    println!(
        "{}: {} cycles, {} proof bytes, proved in {} s, verified in {} ms{}",
        request.source.display(),
        stats.cycles,
        proof.len(),
        pretty_f64(seconds),
        pretty_f64(verify_ms),
        if request.zk_seed.is_some() { " (zk mode)" } else { "" }
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A program of the suite, with its witness annotations, proves in both modes; one seed writes one proof.
    #[test]
    fn proves_a_suite_program_from_its_file() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../crates/zkdsl_compiler/tests/programs/hint.py");
        let tmp = std::env::temp_dir().join(format!("leanvm-prove-file-{}", std::process::id()));
        let request = |zk_seed, out: &str| Request {
            source: source.clone(),
            replacements: Vec::new(),
            witness_file: None,
            log_inv_rate: 2,
            zk_seed,
            out_dir: tmp.join(out),
        };
        for (seed, out) in [(None, "plain"), (Some([3; 32]), "zk-a"), (Some([3; 32]), "zk-b")] {
            run(&request(seed, out)).unwrap();
        }
        let proof = |out: &str| std::fs::read(tmp.join(out).join("proof.bin")).unwrap();
        assert_eq!(proof("zk-a"), proof("zk-b"));
        assert_ne!(proof("plain"), proof("zk-a"));
        std::fs::remove_dir_all(&tmp).unwrap();
    }
}
