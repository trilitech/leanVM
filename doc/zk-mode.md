# Zero-knowledge mode: design note

This note designs an opt-in zero-knowledge mode for leanVM, kept as a small patch series on top of upstream. It states what a plain proof reveals, compares the designs that would hide it, picks one, and specifies the part this series implements precisely enough to model it in `formal/`. The proofs this series makes in zk mode are not zero knowledge yet: "Status" below says what they hide and what they do not.

## 1. What a plain proof reveals

A plain proof (`doc/leanvm/body/08-end-to-end-protocol.tex`, "The unrolled protocol") is a deterministic function of the statement (program, public input) and the witness (the advice and the run it determines). A verifier who guesses the advice recomputes the proof and compares. In transcript order, the prover sends:

| step | what is sent | what it reveals |
| --- | --- | --- |
| Setup | `log_memory`, the six table row counts, the rate | the run's shape: how many rows each instruction table executed |
| Commitment | the Merkle root of the level-0 codeword of the stack `q`; the OOD answer `q(z_0)` | the root is a hash of the codeword, so it confirms a guessed witness; `q(z_0)` is one `E`-linear functional of the whole witness |
| Bus | the GKR roots `R` and `R_c`, every layer's sumcheck round polynomials and the two children's values at each layer's point, then each leaf claim's column evaluations (`mem_0`, `mem_1`, the finalize counts) | products and evaluations of polynomials built from the columns: nonlinear functions of the witness |
| Bytecode share | `S`, the four rounds, `v = P(zeta, r_bc)` | nothing: `P` is the public program |
| Table sumcheck | `tau_max` rounds of three `E` scalars, then one value per column of every table at the point `rho` | the round polynomials are partial sums of the constraint and bus forms; each column value is `sum_x eq(rho, x) col(x)`, a linear functional of that column |
| Keccak reduction | `c_st`, the twelve layers' rounds and layer values per segment, the opening sumcheck, the 64 bit slices of `q_keccak` | evaluations of the intermediate Keccak states of every `KECCAK` row at random points: functions of the hashed (possibly private) data |
| Ring switch | its round messages | linear functionals of `q_keccak` |
| Opening (WHIR) | level 0: six lane-fold rounds of four scalars; level 1 on: roots, high parts, OOD answers, fold rounds; at each level the opened Merkle rows; the final polynomial and the tail sumcheck | level 0's opened rows are the codeword symbols of every lane at about `q_0` = 56 to 230 points: for each data lane, `q_0` `K`-linear functionals of its words. Every later message is a function of the folded lane `f^(1)`, itself a fixed linear function of the stack |

The public layout (`crates/verifier/src/layout.rs`) is a function of the shape alone, so it reveals the shape and nothing more.

Three kinds of leakage follow, and each needs its own remedy:

1. **The commitment and the opening** reveal linear functionals of the stack: the root (by confirmation), `q(z_0)`, the lane-fold messages, the opened symbols, `f^(1)` and everything derived from it.
2. **The round messages** of every sumcheck (bus GKR, table sumcheck, Keccak GKR, ring switch) reveal partial sums.
3. **The final evaluations** of those reductions (column values at `rho`, GKR layer values, the Keccak bit slices) reveal evaluations of witness polynomials, and the verifier uses them in nonlinear checks (constraint polynomials of degree up to 3 per variable, GKR products, Keccak's chi).

## 2. The designs compared

Every design below is opt-in and leaves a plain proof bit-identical to upstream's: the zk changes run only when the caller asks for them, and the plain path neither draws randomness nor changes a byte. They differ in the size of the patch, its rebase surface and how hard their zero-knowledge argument is to formalize.

### (A) Direct: make the stable prover's protocol zero knowledge

The changes, by leakage kind:

1. Hiding commitment and opening: each committed lane padded past its degree by random coefficients (enough to cover level 0's queries), a group of uniform lanes that makes `f^(1)` uniform, and a mask that hides the lane-fold messages. Salted Merkle leaves are not needed once each leaf carries uniform padding symbols, and they would not help with the opened leaves: those reveal codeword symbols, salted or not.
2. Libra-style masked rounds: for every sumcheck and every GKR layer, a committed masking polynomial `g` (a sum of univariates of the summand's degree, stored in the stack as two `K` limbs per `E` coefficient), its sum sent, a challenge `rho`, the rounds run on `f + rho g`, and `g(r)` added to the opening as one more claim.
3. Masked final evaluations. Libra randomizes each witness polynomial by `Z(x) delta(x)` with `Z` vanishing on the hypercube, which leaves the multilinear world: the PCS commits only multilinears. Inside the multilinear world, a column's evaluation at `rho` is masked only by random rows in that column. Random rows violate the constraints and unbalance the bus, so every table's constraints and bus forms must take a selector that switches them off on the random rows: the table sumcheck's degree goes from 3 to 4 per variable, the leaf decomposition and the padding term change, and so does the verifier's layout. The GKR's intermediate layer values are products of leaves, so random rows do not mask them linearly. They need per-layer randomizers, as Libra's GKR does, which again leave the multilinear world, or an argument for nonlinear masking that upstream's research notes (branch `zk`, `misc/zk_structured_padding.tex`) reach only under per-circuit certifications.
4. Fixed public table heights: the shape stays in the proof and is public; a program with private advice must run at a shape that does not depend on it.

The Keccak decision matters here. TzEL uses the `KECCAK` opcode, so every TzEL proof carries the Keccak GKR: twelve layers per segment, over the 1600-bit state, whose layer claims are evaluations of the private states. Item 3 is hardest exactly there: no linear mask covers chi's products, and per-layer randomizers would be needed in `crates/stable_prover/keccak_gkr` and in `crates/verifier/src/keccak.rs` alike.

Cost and size. Items 1 and 4 are local to the PCS (about 400 lines over `pcs` and `crates/verifier`). Items 2 and 3 touch every reduction in both the prover and the verifier (`gkr.rs`, `leaf.rs`, `constraints.rs`, `tables.rs`, `keccak_gkr`, `bus.rs`, `keccak.rs`, `layout.rs`): several thousand lines, a new table-sumcheck degree and a new arithmetization. Rebase surface: high, as upstream changes these files often. Formalization: the PCS part is a linear-algebra argument with an explicit simulator; item 3's GKR and Keccak masking has no known clean argument (upstream's notes reach about 71 bits rigorously, the rest under certifications).

### (B) Recursive wrap with upstream's zkDSL recursion

Prove the statement with the plain prover, then prove with leanVM that the guest's `verify_sub` accepts that inner proof, and make only the outer proof zero knowledge. The outer program is fixed, so its shape is public by construction (the inner proof's shape must still be fixed, as the guest's run length follows from it).

The outer proof is a leanVM proof whose private witness is the inner proof. Making it zero knowledge needs every item of (A) applied to the outer prover: the guest runs `KECCAK` (the inner transcript and Merkle paths), so the outer proof has the same Keccak GKR to mask, and the same final evaluations. So (B) costs (A), plus a recursion step per proof (128 ms for 2-to-1 recursion on the README's machine), plus a larger outer witness. Its rebase surface is (A)'s, plus the guest. It does not reduce the zk work: it only moves it to a fixed program.

### (B') Compile the transcript: the outer proof of a padded transcript (VEIL)

This is what the earlier `zk` crate did ("zk: the outer proof of a padded transcript (#622)", the `zk-stack/*` branches), after VEIL [DHRR26]. It is not a leanVM recursion. The plain protocol runs unchanged, with three additions:

1. Every scalar of `E` the prover sends between the commitment and the opening's lane fold travels under a one-time pad `x + k_i`, the keys `k_i` drawn by the prover and committed (hiding) before any challenge.
2. The stack's commitment is hiding, and so is the opening after its lane fold (spec branch `zk-stack/1-spec`, Annex B, `sec:pcs-zk`): the padded level-0 code and the random group of (A) item 1, with the lane-fold messages under pads instead of a mask.
3. The verifier runs its own checks over the padded transcript as a recorder: a hidden value is a node of a linear graph over the keys, a product of two hidden values one rank-one row. A small Spartan proof, zero knowledge by a Libra mask of its own (a fixed protocol of its own), shows the keys satisfy the record, and one opening of the key commitment discharges it.

Every reduction, the Keccak GKR included, is covered by one generic argument: what the verifier sees of them is uniform pads, and the checks on them are proved inside the outer proof. No reduction and no table changes. The changes are the transcript (pads), the PCS (hiding), a new crate (recorder, Spartan, keys) and the verifier's recording mode. The earlier implementation measured, on leanXMSS-100 (Apple M1 Pro, 16 threads, from its commit message): proving 0.27 s plain against 0.29 s to 0.32 s, proof 296 KiB against 485 KiB, verifying 3.8 ms against 7.5 ms. Its size was about 3,500 lines of Rust and 220 lines of specification.

Rebase surface. The transcript and the PCS changes are local. The recorder is the costly part: upstream's `crates/verifier` computes over the concrete `E`, so recording needs either its arithmetic made generic (every module of the verifier touched, a large rebase surface) or a second, recording walk of the protocol kept in step with the verifier by a test that runs both on every proof. Soundness needs one more change: the key commitment is a second list, so the bus's fingerprint challenges grind 12 more bits in zk mode (`zk:soundness` in the spec branch).

Formalization. The argument is generic: the pads are uniform (one lemma), the hiding opening has an explicit simulator (linear algebra on the padding and the random group, plus programming the permutation on leaves of high min-entropy), Spartan's mask is Libra's (a fixed small sumcheck), and the recorder's correctness is that interpreting the Lean verifier's `Script` over a symbolic arithmetic records exactly its checks (DHRR26, Lemma 4.3). Soundness reuses the existing knowledge-soundness proof with the second list factor.

### The choice

(B) is (A) plus recursion, so it is never the smaller patch. Between (A) and (B'):

| | (A) direct | (B') padded transcript |
| --- | --- | --- |
| plain proofs bit-identical | yes | yes |
| reductions changed | all, with a new arithmetization | none |
| Keccak GKR | needs per-layer randomizers, no clean argument | covered by the generic argument |
| patch size (estimate) | 5,000+ lines, across every prover stage | about 3,500 lines, mostly new files |
| rebase surface | every reduction, both sides | transcript, PCS, verifier recording |
| proof size | roughly doubles the stack's opening | +65% on leanXMSS-100 (measured on the earlier line) |
| formalization | per-channel masking arguments, the GKR open | one generic compiler argument |

(B') is the design to implement: it is the only one that is genuinely zero knowledge with an argument that exists and can be formalized generically, and its patch, though not small, is mostly new files. Its first stage, the hiding commitment and opening, is also item 1 of (A), so it is the common first step of either.

## 3. This series: stage 1, the hiding PCS

Stage 1 implements the mode, its randomness, and (B') item 2: the hiding commitment and the opening after the lane fold. It is sound on its own (it is the plain protocol over a padded code) and keeps plain proofs bit-identical. It does not make the proof zero knowledge: everything in section 1's table except the commitment's and the opening's symbol-level leakage is still sent in the clear (section 6).

### 3.1 The mode

`verifier::verify_execution_zk` and the stable prover's `cpu::prove_zk` take the mode's place in the API; the plain entry points are unchanged. A zk proof binds its mode through its Fiat-Shamir IV:

```text
iv_zk = Keccak-256(ZK_TAG || iv),   ZK_TAG = "leanvm-zk-v1"
```

`iv` the program's IV (`Bytecode::fiat_shamir_iv`). So no challenge of a zk proof is one of a plain proof, and a proof of either mode fails as the other.

### 3.2 The randomness

The prover takes one source of randomness, the trait `verifier::zk::ZkRandomness`, a stream of uniform 64-bit words. Every value it draws is one word, a `K` element, and the prover draws them in the order of section 3.4, on one thread, before any parallel work. The provided source is `ZkStream`, a counter-mode Keccak stream, so that the Lean model draws the same words from the same seed:

```text
block b (b = 0, 1, ...):  state = [s_0, s_1, s_2, s_3, b, T, 0, ..., 0]   (25 lanes)
                          Keccak-f[1600](state); words 16 b .. 16 b + 15 are lanes 0 to 15 of the result
```

`s_0..s_3` are the 32-byte seed as four little-endian words, and the tag word `T` is the ASCII bytes of `"leanvmzk"` read as one little-endian word. A production caller draws the seed from the operating system; tests and the vector hook pass it explicitly. The seed must be secret and used for one proof only.

### 3.3 The zk layout

Let the plain layout place `placed` words, and write `lanes(m) = ceil(placed / 2^(m - 6))` for a `2^m`-word stack (`INITIAL_FOLDING_FACTOR = 6`). The zk stack is the least `m >= max(MIN_STACKED_LOG, plain stack_log)` with `g(m) + 4 <= 64` and a zk query table at `(m, r)` (section 3.6), where `g(m) = 4 ceil(lanes(m) / 4)` (`verifier::zk::zk_stack`). Its level-0 lanes are:

- lanes `0` to `lanes(m) - 1`: the data, as in a plain proof;
- lanes `lanes(m)` to `g(m) - 1`: zero;
- lanes `g(m)` to `g(m) + 3`: the random group, uniform `K` words;
- lanes past `g(m) + 3`: absent, zero, not encoded, as in a plain proof.

The committed lanes are the first `n = g(m) + 4`. No claim's weight reaches the random group, except the OOD claim's, whose value it masks. Let `kappa = m - 6`, `r` the log inverse rate, `q_0` level 0's zk query count (`WHIR_QUERIES_ZK`, section 3.6), and

```text
npad = q_0 + 2,   s = e_(kappa + r) = K(2^(kappa + r))
```

the first basis element past the level-0 domain `D_0 = {0, ..., 2^(kappa + r) - 1}` (a point is its index, read as a `K` element, as in the plain encoder).

### 3.4 Commit

1. Draw the random group: `4 * 2^kappa` words, lane `g(m)` first, each lane's words in stack order.
2. Draw the paddings: for each committed lane `u = 0, ..., n - 1` in order, `npad` words `R_u[0..npad]`.
3. Encode. Lane `u`'s codeword is the plain encoding of its words plus the padding's:

   ```text
   O[u, x] = Enc(f_u)[x] + What_kappa(x + s) * sum_(j < npad) R_u[j] X_j(x),     x in D_0
   ```

   `X_j` the novel basis and `What_kappa` the normalized subspace polynomial (Annex D), which is F_2-linear, so `What_kappa(x + s) = What_kappa(x) + What_kappa(s)`, nonzero on `D_0`. The lane polynomial is `mpoly(f_u) + What_kappa(X + s) mpoly(R_u)`, a codeword of the code of dimension `2^kappa + npad` on `D_0`; its decoding by division by `What_kappa(X + s)` is `f_u`, so the claims are unchanged.
4. Hash the leaves and send the root as in a plain proof (a leaf is its row behind the absent lanes' zeros).
5. The OOD sample as in a plain proof, its answer the zk stack's (data, zeros and group) multilinear at `z_0`.

### 3.5 Open

Every claim and the batching are a plain proof's, on the zk stack. Level 0's six lane-fold rounds run on the unpadded lanes, as in a plain proof. Right after the last lane-fold challenge, before the next level's root, the prover sends the folded padding

```text
padfold = the paddings R_u (novel-basis polynomials of npad coefficients) folded by the level-0 challenges as the lanes are,
          P' = G + (alpha + beta X) F per round, lanes 2m (F) and 2m + 1 (G): npad + 6 scalars of E
```

At level 0's queries, the verifier folds each opened row as in a plain proof and adds, besides the high part's correction, `What_kappa(x + s) * padfold(x)`, `padfold` evaluated in the novel basis. Everything else is the plain opening.

### 3.6 Soundness

Level 0's code is the padded code, of dimension `2^kappa + npad`, so level 0 is analysed at degree `2^kappa - 1 + npad + 6` in every level-0 term (lists, fold rounds, OOD, queries). `crates/verifier/tests/whir_table` derives `WHIR_QUERIES_ZK` with that degree at the fixed point `npad = q_0 + 2`, and pins the table to the derivation. The deeper levels keep their codes and counts. At the least stack and rate 1/2 the padded code clears the target at no threshold, so the table has no entry there and the zk layout takes the next stack. `padfold` is a prover message: a wrong one makes the corrected word disagree with every codeword of the list it would have to match, as in the spec branch's `sec:pcs-zk`, "Soundness". Completeness: the honest folded oracle at `x` is `P(x) + What_kappa(x + s) padfold(x)`, by linearity of the fold.

### 3.7 What stage 1 hides

Given the claims' values (which stage 1 still sends in the clear), the commitment and the opening after the lane fold are simulatable, as in the spec branch's Theorem `thm:pcs-zk`:

- the random group makes `f^(1)` and the high part uniform (its four lanes' fold weights span `E` over `K` except with probability below `2^-120`), and every message after the lane fold is a function of `f^(1)` and the challenges;
- the group's paddings make `padfold` uniform, and every other lane keeps its whole padding: its opened symbols, at most `q_0 < npad` points, are uniform;
- every unopened level-0 leaf keeps at least 256 bits of min-entropy, so the root is simulated in the random-permutation model;
- the OOD answer is uniform, by the group.

Stage 1 does not hide the six lane-fold messages: in (B') they travel under pads (stage 2).

### 3.8 Vectors

`leanvm-bench --prover stable fibonacci --n <N> --log-inv-rate <r> --zk-seed <64 hex digits> --proof-out <file>` writes the zk proof of the Fibonacci statement of `N` steps made from that seed. The same seed gives the same bytes at any thread count: the prover draws every word before its parallel work.

Any program: `leanvm-bench --prover stable --log-inv-rate <r> prove <source.py> [--replace NAME=VALUE] [--witness-file <file>] [--zk-seed <hex>] --out-dir <dir>` proves the statement of the source's `# public_input:` and `# witness` annotations (the test suite's, `crates/zkdsl_compiler/tests/suite/py_source.rs`), checks the proof, and writes `bytecode.bin`, `public_input.bin` and `proof.bin` as `formal/lean_vm/scripts/export-rust.sh` does.

## 4. The remaining stages

- **Stage 2, pads.** `ProverState` and `Transcript` take the keys and a hidden section: from the bus to the lane fold's last challenge, every `E` scalar is sent padded. The opening then sends its running claim in the clear. Not useful alone: the verifier cannot check padded values without stage 3.
- **Stage 3, the outer proof.** The key commitment (a second hiding stack, its row 0 the keys, the outer mask and two dummy products), the recording walk of the verifier, the Spartan with Libra's mask, the batching of the deferred public claims (bytecode and RAM image), and the 12 extra grinding bits before the bus.

## 5. Formalization map

What each step of the argument would reuse in `formal/`:

| step | reuses |
| --- | --- |
| the zk mode's transcript and IV | `Statement/Verifier/Transcript.lean` (the sponge), `Statement/Keccak.lean` |
| the randomness `ZkStream` | `Statement/Keccak.lean`'s permutation, run as a counter-mode stream; in the security games, replaced by uniform coins (`Statement/Probability.lean`, `Coins`) |
| the padded encoding | `Statement/Prover/Ntt.lean` (the encoder), `Statement/Verifier/Whir.lean` (`novelEval`, `Subspace`) |
| `padfold` and the folds | `Statement/Prover/Whir.lean` (`mulXA`, `foldLanesA`), `Statement/Verifier/Whir.lean` (`foldRow`) |
| soundness of the padded level 0 | the WHIR soundness under `lean_vm/LeanVM/Protocol/Whir/Sound/` at the padded degree, and the OOD binding (`Protocol/EndToEnd/Front/OodBind.lean`) |
| hiding of the opening | new: the linear-algebra lemma of `thm:pcs-zk` (the group's weights span `E` over `K`; padding maps onto `K^t`), and programming the permutation on high-entropy leaves (the random-permutation model of `Statement/Probability.lean`) |
| stage 2, pads | new: one lemma, a padded value is uniform |
| stage 3, the record | the Lean verifier (`Statement/Verifier/*`) interpreted over a symbolic arithmetic; the sumcheck lemmas for Spartan (`Protocol/TableSumcheck.lean`'s sumcheck soundness) |

## 6. Status

- Implemented: section 3 in the stable prover and `crates/verifier`, behind the zk entry points. The experimental prover, the guest, the Lean verifier and the aggregation are unchanged and accept no zk proof.
- Not hidden by a zk-mode proof: the shape; the bus GKR's messages and values; the table sumcheck's rounds and column values; the Keccak reduction's messages, layer values and bit slices; the ring switch's messages; the opening's six lane-fold messages; and the claims' values these imply. A zk-mode proof of this series is therefore not zero knowledge.
- The cost measurements of stage 1 are in the commit messages.

## References

- [DHRR26] VEIL, the zero-knowledge compiler the spec branch `zk-stack/1-spec` follows (`doc/leanvm/refs.bib` there).
- [XZZPS19] Libra: masked sumcheck.
- [Set20] Spartan.
