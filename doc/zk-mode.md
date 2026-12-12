# Zero-knowledge mode: design note

This note designs an opt-in zero-knowledge mode for leanVM, kept as a small patch series on top of upstream. It states what a plain proof reveals, compares the designs that would hide it, picks one, and specifies the part this series implements precisely enough to model it in `formal/`. Stage 1 (section 3) makes the commitment and the opening hiding; stages 2 and 3 (section 4) put every other scalar under a one-time pad and prove the verifier's checks on the padded values in a masked outer proof. With all three, a zk-mode proof is meant to be honest-verifier zero knowledge in the random-permutation model, at the public shape (section 4.9); "Status" says what is and is not established.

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

1. Hiding commitment and opening: each committed lane padded past its degree by random coefficients (enough to cover level 0's queries), a group of uniform lanes that makes `f^(1)` uniform, and a mask that hides the lane-fold messages. Salted Merkle leaves are needed for the root: once `padfold` and the opened rows are sent, the paddings leave too few free words to hide the unopened leaves (section 3.7). Salts do not help with the opened leaves, which reveal codeword symbols salted or not; the paddings hide those.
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

Rebase surface. The transcript and the PCS changes are local. The recorder is the costly part: upstream's `crates/verifier` computes over the concrete `E`, so recording needs either its arithmetic made generic (every module of the verifier touched, a large rebase surface) or a second, recording walk of the protocol kept in step with the verifier by a test that runs both on every proof. Soundness needs no change to the plain grinds: the key commitment, like the stack, takes an OOD sample before any other challenge, so later challenges face one key vector (section 4.8).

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

The prover takes one source of randomness, the trait `verifier::zk::ZkRandomness`, a stream of uniform 64-bit words. Every value it draws is one word, a `K` element, and the prover draws them on one thread, before any parallel work, in this order:

1. the stack's random group, paddings and salts (section 3.4, steps 1 to 3);
2. the key vector (section 4.4): for each of the two dummy rows, `u` then `v` (`w = u v` is not drawn), then the outer mask's `1 + 2l` coefficients, then one key per hidden scalar, then one per auxiliary value; every entry is two words, the low limb first;
3. the key commitment's random group, paddings and salts (section 3.4, steps 1 to 3, on the key stack).

No other value of the proof is random. The provided source is `ZkStream`, a counter-mode Keccak stream, so that the Lean model draws the same words from the same seed:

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
3. Draw the salts: for each leaf `x = 0, ..., 2^(kappa + r) - 1` in order, `SALT_WORDS = 4` words `salt_x[0..4]`.
4. Encode. Lane `u`'s codeword is the plain encoding of its words plus the padding's:

   ```text
   O[u, x] = Enc(f_u)[x] + M(x) * sum_(j < npad) R_u[j] X_j(x),     x in D_0
   M(X) = What_kappa(X + s) * What_1(X + s) * What_2(X + s)
   ```

   `X_j` the novel basis and `What_i` the normalized subspace polynomials (Annex D), each F_2-linear, so `What_i(x + s) = What_i(x) + What_i(s)`, nonzero on `D_0` (`x + s` lies outside the span of the first `i` basis elements). `M` has degree `2^kappa + 6`: its factor `Z(X) = What_1(X + s) What_2(X + s)`, of degree `6 = INITIAL_FOLDING_FACTOR`, is what makes the opening's level-0 check sound (section 3.6, Lemma U). The lane polynomial is `mpoly(f_u) + M(X) mpoly(R_u)`, a codeword of the code of dimension `2^kappa + 6 + npad` on `D_0`; its decoding is `f_u` plus `M` times the padding, unique since `deg M >= 2^kappa`, so the claims are unchanged. (`verifier::zk_padding_factor`.)
5. Hash the leaves and send the root as in a plain proof, each leaf salted. Leaf `x` is the `4 + 64` words

   ```text
   [0 for the 64 - n absent lanes] [salt_x[0..4]] [O[n - 1, x], ..., O[0, x]]
   ```

   hashed as a plain leaf of that width (a plain leaf is the same without the salt: its row behind the absent lanes' zeros). An opened level-0 row is sent as its `4 + n` words, salt first; the verifier drops the salt before folding the row.
6. The OOD sample as in a plain proof, its answer the zk stack's (data, zeros and group) multilinear at `z_0`.

### 3.5 Open

Every claim and the batching are a plain proof's, on the zk stack. Level 0's six lane-fold rounds run on the unpadded lanes, as in a plain proof. Right after the last lane-fold challenge, before the next level's root, the prover sends the folded padding

```text
padfold = the paddings R_u (novel-basis polynomials of npad coefficients) folded by the level-0 challenges as the lanes are,
          P' = G + (alpha + beta X) F per round, lanes 2m (F) and 2m + 1 (G): npad + 6 scalars of E
```

At level 0's queries, the verifier folds each opened row as in a plain proof and adds, besides the high part's correction, `M(x) * padfold(x)`, `padfold` evaluated in the novel basis. Everything else is the plain opening.

### 3.6 Soundness

Level 0's code is the padded code, of dimension `2^kappa + 6 + npad`, so level 0 is analysed at degree `2^kappa - 1 + 6 + npad + 6` in every level-0 term (lists, fold rounds, OOD, queries): the multiplier's `6` past `What_kappa` (`ZK_PADDING_DEGREE`), then the fold's six. `crates/verifier/tests/whir_table` derives `WHIR_QUERIES_ZK` with that degree at the fixed point `npad = q_0 + 2`, and pins the table to the derivation. The deeper levels keep their codes and counts. At the least stack and rate 1/2 the padded code clears the target at no threshold, so the table has no entry there and the zk layout takes the next stack. The salts are prover-chosen words inside the leaf, so the Merkle commitment binds them and the rows as it binds a plain row; they do not enter the fold. Completeness: the honest folded oracle at `x` is `P(x) + M(x) padfold(x)`, by linearity of the fold, `M` being common to every lane.

**The level-0 check pins its parts.** After the lane fold the verifier holds, at each opened point `x`, the folded row `Q(x)`, and the prover's claim is that `Q = L + What_kappa H + M PF`, `L` the low part (committed as the next level), `H` the high part and `PF = padfold` (both sent). The check is sound only if `Q` determines the three:

> **Lemma U.** Let `L, H, PF` be polynomials over `E` with `deg L < 2^kappa`, `deg H <= f - 1`, `f = INITIAL_FOLDING_FACTOR = 6`, and let `M = W * Z` with `W = What_kappa(X + s) = What_kappa + c`, `c = What_kappa(s)`, `deg What_kappa = 2^kappa`, and `deg Z = f`. If `L + What_kappa H + M PF = 0` then `L = H = PF = 0`.
>
> *Proof.* Suppose `PF != 0`. Rewrite the sum as `What_kappa (H + Z PF) = L + c Z PF`. Since `deg (Z PF) = f + deg PF >= f > deg H`, `H + Z PF != 0` and has degree `f + deg PF`, so the left side has degree `2^kappa + f + deg PF`. The right side has degree at most `max(2^kappa - 1, f + deg PF)`, smaller. Contradiction, so `PF = 0`. Then `What_kappa H = L` with `deg L < 2^kappa`, so `H = 0` and `L = 0`. ∎

So for a fixed folded oracle the triple `(L, H, PF)` is unique, and the prover's choice of `(H, PF)` fixes `L`, hence the running claim. Before this fix `M` was `What_kappa(X + s)` alone (`Z = 1`, degree 0 < f): then `(L + c Delta, H + Delta, PF + Delta)` gives the same oracle for any `Delta` of degree below `f`, and the prover moved the claim at will (`dfac8660b2`'s `a_zk_opening_accepts_a_value_moved_between_its_parts`; the review of `3193114e28`). `a_zk_opening_refuses_a_value_moved_between_its_parts` checks that the move is refused for `Delta = X_0`, a random `Delta` of degree below `f` and one as long as `padfold`, in both openings.

### 3.7 What stage 1 hides

Fix the statement, the shape and the challenges. Write `x_1, ..., x_q` for level 0's opened points (`q <= q_0 = npad - 2`), `(alpha_k, beta_k)` for the six lane-fold rounds' challenges, and `w_u(X) = prod_(k : u on the F side of round k) (alpha_k + beta_k X)` for lane `u`'s fold weight, so that `padfold = sum_u w_u R_u`. Stage 1's claim is simulation, not uniformity:

1. **The folded lane.** The random group makes `f^(1)`, the high part and the OOD answer uniform, except when the group's four fold weights fail to span `E` over `K` (probability below `2^-120`). Every message after level 0's lane fold is a function of `f^(1)` and the challenges.
2. **The opened rows and `padfold`.** Given `f^(1)`, the pair (opened rows, `padfold`) is uniform on the set `S` of pairs that satisfy:
   - the level-0 check at each `x_i`: the row folded by the rounds, plus `What_kappa(x_i + s) padfold(x_i)`, is `f^(1)`'s encoding at `x_i`;
   - divisibility: `padfold` is divisible by `D(X)`, the common factor of the committed lanes' weights `w_u` (of degree 3 for `n <= 8`, 2 for `n <= 16`, 1 for `n <= 32`, 0 above);
   - the top coefficient: `padfold`'s coefficient of degree `npad + 5` lies in `K * prod_k beta_k` (only lane 0 reaches degree 6, and `R_0` has coefficients in `K`).

   `S` depends on the data only through `f^(1)`'s values at the opened points, so two stacks with the same such values give the same distribution. This holds when the paddings' map onto `S` is onto, a rank condition on `(alpha_k, beta_k)` and the opened points. The formal model has checked it numerically (`n = 8, 12, 36`) and found the rank of `(rows, padfold)` short of the whole check set by `7, 5, 5, 3, 3, 1, 1` for `n = 8, 12, 16, 20, 32, 36, 64`, which is the two constraints above. The probability of its failure over the challenges is not bounded yet (section 6).
3. **The root and the paths.** After the opened rows and `padfold`, the paddings keep only `2n - 16 + deg D` free words jointly over all unopened leaves (7 at `n = 8`), so they cannot hide the unopened leaves. The salts do: each unopened leaf's salt is 256 uniform bits independent of everything else the proof reveals, so in the random-permutation model the simulator sends a uniform root and uniform siblings, and a distinguisher making `Q` permutation queries tells them apart with probability at most about `Q L 2^-256` over the `L` leaves.

Stage 1 alone does not hide the six lane-fold messages. Stage 3 hides them with the group claim instead of pads (section 4.6); this changes stage 1's opening, see section 4.10.

### 3.8 Vectors

`leanvm-bench --prover stable fibonacci --n <N> --log-inv-rate <r> --zk-seed <64 hex digits> --proof-out <file>` writes the zk proof of the Fibonacci statement of `N` steps made from that seed. The same seed gives the same bytes at any thread count: the prover draws every word before its parallel work.

Any program: `leanvm-bench --prover stable --log-inv-rate <r> prove <source.py> [--replace NAME=VALUE] [--witness-file <file>] [--zk-seed <hex>] --out-dir <dir>` proves the statement of the source's `# public_input:` and `# witness` annotations (the test suite's, `crates/zkdsl_compiler/tests/suite/py_source.rs`), checks the proof, and writes `bytecode.bin`, `public_input.bin` and `proof.bin` as `formal/lean_vm/scripts/export-rust.sh` does.

## 4. Stages 2 and 3: the pads and the outer proof

Stages 2 and 3 implement (B') items 1 and 3 on top of stage 1. The plain protocol's messages are unchanged in number and order; a zk-mode proof adds the key commitment after the stack's OOD answer, sends the hidden section's scalars padded, reveals the opening's running claim after level 0's lane fold, and ends with the auxiliary values, the outer proof and the key commitment's opening. Plain proofs are bit-identical: none of this runs outside zk mode.

### 4.1 The transcript, in order

1. Setup, the stack's commitment and its OOD sample, as in stage 1.
2. The record's counts: three scalars, `hidden`, `aux` and `rows`, each a `K` element below `2^32` in the low word, the high word zero (section 4.3).
3. The key commitment: a zk-mode commitment (stage 1, sections 3.3 and 3.4) of the key vector's words (section 4.4), its root and its OOD sample. Its random group, paddings and salts are drawn after the key vector.
4. The hidden section (section 4.2), its bus grind the plain one.
5. The stack's opening (section 4.6), with the group claim and the revealed claim.
6. The bus's bytecode check, recorded (section 4.3).
7. The auxiliary values, each under its key (section 4.3).
8. The outer proof (section 4.5).
9. The key commitment's opening (section 4.7).

### 4.2 The hidden section and the pads

The hidden section runs from the bus's first message to the Keccak reduction's last bit slice: the bus GKR's roots, rounds and layer values and its leaf claims' column values; the bytecode share; the table sumcheck's rounds and column values; the Keccak reduction's claims, rounds, layer values and slices. Every `E` scalar the prover sends there is sent as `x + k_i`, `k_i` the `i`-th hidden key, `i` counting from zero in transcript order. A scalar's two limbs are XORed with the key's (addition in `E`). Grinding nonces are not scalars and are never padded; the transcript absorbs the sent bytes, so every challenge is a function of the sent values, as in a plain proof.

The ring switch sends nothing, so the opening starts outside the hidden section. Its lane-fold messages, its later levels and its queries are sent in the clear (section 4.6).

### 4.3 The record

The verifier's checks are generic over a trait `Value` (`crates/verifier/src/value.rs`). Over `E` they are the plain verifier's, unchanged. Over `Sym` (`crates/verifier/src/zk/record.rs`) they record instead of checking. A `Sym` is a public constant or a node of a linear graph over the key vector:

- reading the `i`-th hidden scalar, sent as `s`, makes the node `s + key(hidden i)`;
- a sum of two values, or a value times a public constant, makes a node `c + w_a a + w_b b` (or folds to a constant when both sides are);
- a product of two non-constant values makes an auxiliary value `z_j`, the node `key(aux j) + t_j` with `t_j` sent in step 7, and the row `a * b = z_j`;
- `require_nonzero(v)` of a non-constant `v` makes an auxiliary value `v^-1` and the row `v * v^-1 = 1`;
- `require_eq(l, r)` with a non-constant side makes the row `(l + r) * 1 = 0`;
- a check between two constants is checked on the spot, as in a plain proof.

The plain verifier's other checks (grinding, Merkle paths, the opening's queries) are on public values and are checked as in a plain proof. The rows are numbered in the order they are made. The counts `hidden`, `aux` and `rows` depend on the public shape alone, not on the witness or the challenges (`zk_proofs_of_two_witnesses_have_one_shape`), and the verifier refuses a proof whose announced counts differ from its walk's (`VerifierError::ZkShape`). The prover finds them before it commits the keys by the same walk over its proof so far followed by zeros (`verifier::zk::outer::dry_shape`).

### 4.4 The key vector

The key vector is a list of `E` entries:

```text
[u_1, v_1, w_1, u_2, v_2, w_2]   the dummy rows, w = u v
[g_c, g_00, g_01, ..., g_(l-1)0, g_(l-1)1]   the outer mask, 1 + 2l entries
[k_0, ..., k_(hidden - 1)]   the hidden scalars' keys
[k'_0, ..., k'_(aux - 1)]    the auxiliary values' keys
```

`l = max(1, ceil(log2(rows + 2)))`. Entry `e` is the words `2e` (low limb) and `2e + 1` (high limb) of a stack of `2^m` words, `m` the least at least `MIN_STACKED_LOG` that holds them, the rest zero; the stack is committed in zk mode (stage 1), its lanes and its random group as in section 3.3. A linear claim `sum_e c_e entry_e` on the key vector is the claim with word weights `(c_e, c_e y)` on words `(2e, 2e + 1)`, `E = K + K y`.

### 4.5 The outer proof

The system is the record's rows followed by the two dummy rows `(u_1, v_1, w_1)` and `(u_2, v_2, w_2)`, `n = rows + 2` rows on the cube `{0,1}^l`, row `x = sum_i x_i 2^i`, the rows past `n` zero. Write `A(x), B(x), C(x)` for row `x`'s sides, evaluated at the keys, and `A~, B~, C~` their multilinear extensions. Every row holds (`A B = C`), so `F = A~ B~ + C~` vanishes on the cube. The outer proof is a sumcheck of `sum_x eq(tau, x) F(x) = 0` with Libra's mask (`crates/verifier/src/zk/spartan.rs`):

1. the prover grinds `grinding_bits(l)` bits and the verifier samples `tau` (`l` challenges);
2. the prover sends `s_g = sum_x eq(tau, x) g(x)`, `g(X) = g_c + sum_j (g_j0 + g_j1 X_j) X_j` the mask of section 4.4; then `alpha` is sampled;
3. `l` rounds of the eq-factored sumcheck of `F + alpha g` from the claim `alpha s_g`, variable 0 first: each round sends the coefficients 1 and 2 of its quadratic (the constant one is implied by the claim and `tau_i`), grinds `grinding_bits(3)` bits and samples `r_i`;
4. the prover sends `a = A~(r)`, `b = B~(r)`, `c = C~(r)`, and `gamma` is sampled.

The verifier derives `g(r) = (claim + a b + c) / alpha`. Two linear claims on the key vector remain:

- the row claim: `sum_x eq(r, x) (A(x) + gamma B(x) + gamma^2 C(x)) = a + gamma b + gamma^2 c`. Each side of a row is a constant or a node, and each node is a constant plus a combination of keys, so the claim pulls back to `sum_e c_e entry_e = a + gamma b + gamma^2 c + constant` (`Recorder::pull_back`), the dummy rows' entries weighted by their `eq(r, x)`;
- the mask claim: `[1, r_0, r_0^2, r_1, r_1^2, ...]` against the mask's entries is `g(r)`.

### 4.6 The stack's opening in zk mode

The opening's claims are those of a plain proof, whose values are now nodes, and the stack's OOD claim, whose value is public. A zk-mode opening (of either stack) adds two steps to stage 1's:

- **The group claim**, before the batching: the verifier samples a point `p` of `kappa + 2` variables; the prover sends `mu`, the multilinear of the stack's aligned slice that holds the random group (offset `g(m) 2^kappa`, `kappa + 2` variables) at `p`, in the clear; then the prover grinds `BATCH_GRINDING_BITS` and the batching challenge follows. The group claim is batched last. Its weight puts a uniform coefficient on the random group, so the batched weight's restriction to the group is uniform and the lane-fold messages, sent in the clear, are masked by the group.
- **The revealed claim**: right after level 0's lane-fold rounds, before `padfold`, the prover sends `c_1 = <w, P_low>`, the running claim. The verifier runs level 0's rounds from the claim `0`, so that its running claim is `slope * target + offset` with `slope` the product of the rounds' factors, and records the check `slope * target + offset = c_1` (`target` the batched claim, a node); the opening then continues from `c_1` in the clear.

The prover's claim order is the verifier's: the ring switch's claim, the point claims, the OOD claim, then the group claim.

### 4.7 The key commitment's opening

The row claim, the mask claim and the key stack's OOD claim, in that order, are opened on the key stack as in section 4.6 (the group claim last); their values are public, so the revealed claim is checked on the spot. The prover's level 0 for it is a dense weight (`pcs::open_dense`).

### 4.8 Soundness

The target is the plain protocol's: round by round, every verifier message's error is at most `2^-SECURITY_BITS = 2^-125` after its grind (`crates/verifier/src/transcript.rs`, `grinding_bits`; the PCS's terms are derived and pinned by `crates/verifier/tests/whir_table`). A zk-mode proof keeps every plain message and adds some. Below, `|E| = 2^128`, `L` a commitment's level-0 Johnson list at its configured agreement (`ell(t_0, d)` in `whir_table/search.rs`), `m` its variables.

**Why the commitments bind to one polynomial before the bus.** A WHIR root binds the prover only to a list of at most `L` polynomials. Upstream's stack takes an OOD sample right after its root: by Lemma `lem:ood` (Annex B), distinct messages of the list take distinct values at `z_0` except with probability `C(L, 2) m / |E|`, which the search holds to `2^-125` after the 15-bit OOD grind. After `z_0` at most one message `g*` of the list matches the OOD answer, and every other member fails the OOD claim, which the opening batches with the others. So every later challenge faces `g*` alone: the plain bus grinds `bus_grinding_bits(mu)` for one polynomial, with no list factor. The key commitment does the same: its OOD sample comes right after its root and before the bus, and its configuration is the zk table's entry at its own `(m_K, r)`, whose search includes that OOD term at the padded degree. After `z_K` at most one key vector `k*` matches. Each hidden value is then the fixed `x_i = sent_i - k*_i` from the moment it is sent.

**The 12 bits are not needed.** The spec branch (`zk:soundness`, on top of its ledger `sec:e2e-ledger`) grinds 12 more bits before the bus because its commitment takes no OOD sample. There, every challenge before the opening is a union over the list `L_0 <= 2^12`, and a second commitment squares the factor. With an OOD sample on both commitments (this branch, and upstream's), every challenge between `z_K` and the openings faces the single pair `(g*, k*)`, with its plain error. Stages 2 and 3 as first committed (`e7ef13baae`, `db3cd2cfa6`) took the spec's 12 bits over without this check. They are removed (section 4.11).

**Every term of a zk-mode proof**, per verifier message:

| message | error | grind |
| --- | --- | --- |
| the plain messages: the bus fingerprint and GKR, the table sumcheck, the Keccak reduction, the ring switch | the plain error on `(g*, k*)`'s values | the plain grinds |
| the stack's OOD point `z_0` | `C(L_0, 2) m / |E|` at the padded degree | 15 bits (zk table) |
| the key commitment's OOD point `z_K` | `C(L_K, 2) m_K / |E|` at the padded degree | 15 bits (zk table at `(m_K, r)`) |
| a group claim's point `p` | none: a claim is true or false at any point, and one more claim cannot help the prover | none |
| each opening's batching `lambda` (the group claim and, on the key stack, the row, mask and OOD claims among the `J <= MAX_STACKED_CLAIMS` claims) | `(J + 1) L / |E|` | 13 bits (zk table) |
| each opening's fold rounds, OOD points, queries and tail | as the zk table's search | the PCS's grinds |
| the revealed claim `c_1` | none: the record's row `slope * target + offset = c_1` is an identity, and when it holds `c_1` is the plain verifier's running claim | none |
| the record | none: its rows hold at `(k*, aux)` exactly when the plain checks pass at the `x_i` (a product row fixes its auxiliary value, an inverse row requires a nonzero value, an equality row is the equality) | none |
| the outer proof's `tau` | `l / |E|`: `sum_x eq(tau, x) F(x)` is the multilinear extension of `F` on the cube, nonzero when a row fails | `grinding_bits(l)` (new, section 4.11) |
| `alpha` | `2 / |E|`: a false sum survives `F + alpha g` for one `alpha`, and `alpha = 0` | none |
| each of the `l` rounds | `3 / |E|` (the eq factor times a quadratic) | `grinding_bits(3) = 0` |
| `gamma` | `2 / |E|`: three side claims batched | none |

Every entry is at most `2^-125`, and the protocol's round-by-round error is the largest entry, as in the plain protocol. The auxiliary values are sent before `tau`, so they are fixed before any outer challenge. The salts (section 3.4) are prover words inside the leaves and change no term.

**What a unique-decoding key opening would cost.** Not needed, but for comparison: below the unique-decoding radius, agreement above `(1 + rho) n / 2`, the list is one and each query errs with probability `(1 + rho) / 2`. The query term `((1 + rho) / 2)^omega <= 2^-(125 - 17)` then needs `omega = ceil(108 / log2(2 / (1 + rho)))` queries: 261 at rate 1/2, 160 at 1/4, 131 at 1/8 and 119 at 1/16 (a little more at the padded degree). The zk table's level-0 counts are 218 to 276 at rate 1/2, 109 to 122 at 1/4, 73 to 77 at 1/8 and 55 to 57 at 1/16: a unique-decoding key opening would cost about the same at rate 1/2 and 1.4 to 2.1 times the queries at the others, to remove a term that is already zero. So no separate query table is added.

### 4.9 What a zk-mode proof hides

The simulator, given the statement and the shape:

- samples every hidden scalar and auxiliary value uniformly: each is its value plus a fresh key, and the keys reach the rest of the proof only through the key commitment's opening;
- simulates the outer proof as Libra's: `s_g` and the rounds are masked by `g`, whose `1 + 2l` coefficients appear only in `s_g`, the round messages and the mask claim; `a, b, c` are masked by the dummy rows, which enter the row claim with nonzero weights `eq(r, x)` except with probability `2 / |E|`;
- simulates both openings as stage 1's (section 3.7), the group claim's `mu` and the lane-fold messages being uniform by the random group, and the revealed claim `c_1` a function of `f^(1)` and the challenges.

The two tests below check the shape of this argument on real proofs, not the argument itself: `zk_proofs_look_uniform_past_their_shape` (two witnesses of one public input, each from its own seed: no sent value repeats at its place, and the bits of the sent scalars and of the opened symbols are balanced, overall and bit by bit) and `zk_proofs_of_two_witnesses_have_one_shape`. A seed must be used for one proof only: two proofs from one seed share their keys, and the hidden values the two runs share then repeat.

### 4.10 Changes to stage 1

For the model of stage 1 (`leanVM-zk-formal`), what stages 2 and 3 change in what section 3 specifies:

1. **The group claim** (section 4.6) is added to every zk-mode opening, the stack's included: a point of `kappa + 2` variables sampled before the batching, `mu` sent in the clear, a grind of `BATCH_GRINDING_BITS`, and the claim batched last. Stage 1's opening had no such step.
2. **The revealed claim** `c_1` is sent after level 0's lane-fold rounds and before `padfold`, in every zk-mode opening.
3. **The lane-fold messages** are masked by the group claim instead of by pads: section 3.7's last item and (B') item 2 had them padded.
4. **After the stack's OOD answer**, the record's three counts and the key commitment (its root and OOD sample) come before the bus; the key commitment's random group and paddings are drawn after the key vector, so the draw order is section 3.2's.
5. **The bus grind** is the plain one (it was 12 bits longer in `e7ef13baae` and `db3cd2cfa6`; section 4.11).
6. **The stack opening's batched target** is a node: its check against `c_1` is recorded, not made in the clear. The opening's batching and its levels past level 0 are otherwise stage 1's.

7. **Salted level-0 leaves** (section 3.4, steps 3 and 5): the prover draws `4` words per level-0 leaf after the paddings; a leaf hashes `4 + 64` words, the salt between the absent lanes' zeros and the row; an opened level-0 row is sent as `4 + n` words, salt first. This changes stage 1's wire format and draw order: stage-1 vectors made before this change (`12f6a54644`) no longer match.
8. **The hiding claim** of section 3.7 is restated: (rows, `padfold`) is uniform on the set `S` cut out by the level-0 check, the divisibility by `D` and the top coefficient, given `f^(1)` (not uniform on the whole check set), and the root's simulation rests on the salts (the paddings keep `2n - 16 + deg D` free words jointly after `padfold`, not 256 bits per leaf).

The zk layout (section 3.3), the padded encoding, `padfold` and the zk IV are unchanged.

### 4.11 Changes to stages 2 and 3

For the formal model, what changed after stages 2 and 3 were first committed (`e7ef13baae`, with the salts of `db3cd2cfa6`):

1. **No extra bus grind.** The bus grinds `bus_grinding_bits(mu)`, as in a plain proof. The `+12` bits (`LIST_GRINDING_BITS`) are gone, by section 4.8's derivation.
2. **A grind before the outer proof's `tau`**: `grinding_bits(l)` bits, `l = log_rows(rows + 2)` (two bits or fewer for `l <= 32`). The nonce sits between the auxiliary values and `tau`.

The wire format is otherwise unchanged, and so is the draw order.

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
| the draw order (3.2) | `ZkStream` words split in order: stack group, stack paddings, key vector, key group, key paddings (`the_record_holds_at_the_documented_keys` reads the key vector at that place) |
| the pads (4.2) | new: one lemma, a padded value is uniform and independent of the value |
| the record (4.3) | the Lean verifier (`Statement/Verifier/*`) interpreted over a symbolic arithmetic: its checks over `E` hold at the opened values iff every recorded row holds at the keys (DHRR26, Lemma 4.3); the counts depend on the shape alone |
| the outer proof (4.5) | the sumcheck lemmas (`Protocol/TableSumcheck.lean`'s sumcheck soundness) for soundness; Libra's mask lemma for hiding (new, the mask's `1 + 2l` coefficients against `l + 2` revealed functionals) |
| the group claim (4.6) | new: the batched weight's restriction to the group is uniform given `lambda`, so the lane-fold messages and `mu` are uniform |
| the revealed claim (4.6) | the fold round's affine map of the claim (`Statement/Verifier/Whir.lean`), iterated |
| soundness (4.8) | the OOD separation lemma (`Protocol/EndToEnd/Front/OodBind.lean`) applied to the key commitment as to the stack, then the plain soundness proof on `(g*, k*)`; the sumcheck lemmas for the outer proof's `tau`, `alpha`, rounds and `gamma` |

## 6. Status

- Implemented: sections 3 and 4 in the stable prover and `crates/verifier`, behind the zk entry points. The experimental prover, the guest, the Lean verifier and the aggregation are unchanged and accept no zk proof.
- Tested (`crates/stable_prover/lean_vm_core/tests/verifiers/zk.rs`): zk proofs verify only in their mode; tampered proofs are refused; every sent scalar is bound; the proof is a function of the seed; two witnesses give one shape; the record holds at the keys read off the stream at their documented place and fails with one key changed; the uniformity statistics of section 4.9. The outer proof has a unit test of completeness and of a wrong row (`lean_vm_core::zk`), the recorder one of its rows and pull-back (`verifier::zk::record`). Plain proofs are bit-identical (`bench/tests/identical_proofs`).
- Not established: the rank condition of section 3.7, item 2, is checked numerically, not bounded in probability; the zero-knowledge argument of section 4.9 is a sketch following the spec branch and DHRR26, not a proof; the soundness accounting of section 4.8 is written out but not formalized.
- Costs: the measurements are in the commit messages. With the 12 bits removed (section 4.11), the zk prover's extra time is the second commitment, the record and the outer proof.

## References

- [DHRR26] VEIL, the zero-knowledge compiler the spec branch `zk-stack/1-spec` follows (`doc/leanvm/refs.bib` there).
- [XZZPS19] Libra: masked sumcheck.
- [Set20] Spartan.
