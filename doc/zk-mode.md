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
3. the key commitment's uniform lanes (lanes 0 to 3, then lane 7, each lane's words in stack order), paddings and salts (section 3.4, steps 2 and 3, on the key stack, section 4.4).

A proof whose challenges fail a hiding check (section 4.9) is discarded and the prover draws again from the stream's next words, in the same order. No other value of the proof is random. The provided source is `ZkStream`, a counter-mode Keccak stream, so that the Lean model draws the same words from the same seed:

```text
block b (b = 0, 1, ...):  state = [s_0, s_1, s_2, s_3, b, T, 0, ..., 0]   (25 lanes)
                          Keccak-f[1600](state); words 16 b .. 16 b + 15 are lanes 0 to 15 of the result
```

`s_0..s_3` are the 32-byte seed as four little-endian words, and the tag word `T` is the ASCII bytes of `"leanvmzk"` read as one little-endian word. A production caller draws the seed from the operating system (`cpu::os_zk_stream`, the default); tests and the vector hook pass it explicitly. The seed must be secret and used for one proof only.

### 3.3 The zk layout

Let the plain layout place `placed` words, and write `lanes(m) = ceil(placed / 2^(m - 6))` for a `2^m`-word stack (`INITIAL_FOLDING_FACTOR = 6`). The zk stack is the least `m >= max(MIN_STACKED_LOG, plain stack_log)` with `g(m) + 4 <= 64` and a zk query table at `(m, r)` (section 3.6), where `g(m) = 4 ceil(lanes(m) / 4)` (`verifier::zk::zk_stack`). Its level-0 lanes are:

- lanes `0` to `lanes(m) - 1`: the data, as in a plain proof;
- lanes `lanes(m)` to `g(m) - 1`: zero;
- lanes `g(m)` to `g(m) + 3`: the random group, uniform `K` words;
- lanes past `g(m) + 3`: absent, zero, not encoded, as in a plain proof.

The committed lanes are the first `n = g(m) + 4`. No claim's weight reaches the random group, except the OOD claim's, whose value it masks. The key commitment has a layout of its own (section 4.4). Let `kappa = m - 6`, `r` the log inverse rate, `q_0` level 0's zk query count (`WHIR_QUERIES_ZK`, section 3.6), and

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

> **Lemma U.** Let `L, H, PF` be polynomials over `E` with `deg L < 2^kappa`, `deg H <= f - 1`, `f = INITIAL_FOLDING_FACTOR = 6`, and let `M = W * Z` with `W = What_kappa(X + s) = What_kappa + c`, `c = What_kappa(s)`, `deg What_kappa = 2^kappa`, and `deg Z = f`, and suppose `deg PF + f < 2^kappa`. If `L + What_kappa H + M PF` vanishes on `D_0` then `L = H = PF = 0`.
>
> *Proof.* The sum has degree below `2^kappa + f + 2^kappa <= 2^(kappa + r) = |D_0|` (`r >= 1`), so it vanishes on `D_0` only if it is the zero polynomial. Suppose `PF != 0`. Rewrite the sum as `What_kappa (H + Z PF) = L + c Z PF`. Since `deg (Z PF) = f + deg PF >= f > deg H`, `H + Z PF != 0` and has degree `f + deg PF`, so the left side has degree `2^kappa + f + deg PF`. The right side has degree at most `max(2^kappa - 1, f + deg PF)`, smaller. Contradiction, so `PF = 0`. Then `What_kappa H = L` with `deg L < 2^kappa`, so `H = 0` and `L = 0`. ∎

The hypothesis holds in every admitted shape: `MIN_STACKED_LOG = 16` gives `kappa >= 10`, and `deg PF + f <= npad + 5 + 6 <= 291 < 1024` (`npad = q_0 + 2`, `q_0 <= 278`). Without it the degree count fails: a `PF` of degree `2^kappa - f` or more could make the sum vanish on `D_0` without being zero.

So for a fixed folded oracle the triple `(L, H, PF)` is unique, and the prover's choice of `(H, PF)` fixes `L`, hence the running claim. Before this fix `M` was `What_kappa(X + s)` alone (`Z = 1`, degree 0 < f): then `(L + c Delta, H + Delta, PF + Delta)` gives the same oracle for any `Delta` of degree below `f`, and the prover moved the claim at will (`dfac8660b2`'s `a_zk_opening_accepts_a_value_moved_between_its_parts`; the review of `3193114e28`). `a_zk_opening_refuses_a_value_moved_between_its_parts` checks that the move is refused for `Delta = X_0`, a random `Delta` of degree below `f` and one as long as `padfold`, in both openings.

### 3.7 What level 0 hides

Fix the statement, the shape and the challenges. Write `x_1, ..., x_q` for level 0's distinct opened points (`q <= q_0 = npad - 2`), `(alpha_k, beta_k)` for the six lane-fold rounds' challenges, and `w_u(X) = prod_(k : bit k - 1 of u is 0) (alpha_k + beta_k X)` for lane `u`'s fold weight (`u` on the `F` side of round `k`), of degree `6 - popcount(u)`. After the rounds the folded lane is `P = sum_u w_u f_u = L + What_kappa H`, `L = P mod What_kappa` its low part (the next level's message), `H` its high part, and `padfold = sum_u w_u R_u`. This section's first version claimed the random group made `P`, its high part and the lane-fold tables uniform. It does not (the review of `3193114e28`, and `whir_hiding.rs`): only lane 0 reaches `P`'s top coefficient, `H_5 = prod_k beta_k * (lane 0's top word)`, and the tables leak whatever the group's place. What each opening reveals at level 0 is now chosen so that a random part masks it.

**The stack's opening** (section 4.6) sends level 0's tables, `padfold` and `H` under keys. What it reveals of level 0 in the clear is `L` (every later message of the opening is a function of `L` and the challenges, and the next level's root binds it), the OOD answer `y_0 = <eq(z_0, .), stack>`, and the opened rows with their salts and paths.

> **Lemma R (the rows).** For each committed lane `u`, its symbols at `x_1, ..., x_q` are `f_u(x_i) + M(x_i) R_u(x_i)` with `M(x_i) != 0` (section 3.4). `R_u` has `npad >= q + 2` uniform coefficients and appears nowhere else in the clear (`padfold` is hidden), and evaluation at `q <= npad` distinct points is onto `K^q`. So the opened rows are uniform and independent of everything else the proof shows.

> **Lemma L (the low part and the OOD answer).** Let the group be lanes `g, ..., g + 3`, `g = g(m)` a multiple of 4, so that `w_(g + 3) = C`, `w_(g + 2) = gamma_1 C`, `w_(g + 1) = gamma_2 C`, `w_g = gamma_1 gamma_2 C` with `gamma_k = alpha_k + beta_k X` and `C` the product of the factors of rounds 3 to 6 that `g`'s bits leave on the `F` side. Since `L = P mod What_kappa`, the group's share of `L` is `C (a + gamma_1 b + gamma_2 c + gamma_1 gamma_2 d) mod What_kappa`, `a, b, c, d in K[X]` of degree below `2^kappa` the group's lanes. Write `gamma_k = gamma_k0 + y gamma_k1`, `gamma_k1 = Im(alpha_k) + Im(beta_k) X in K[X]`. If (i) `C` has no root in `V_kappa = {0, ..., 2^kappa - 1}` (the roots of `What_kappa`) and (ii) `gcd(gamma_11, gamma_21, What_kappa) = 1`, the map from the group's words to `L` is onto `E[X] / (What_kappa)`: by (i) `C` is a unit modulo `What_kappa`, by (ii) the `y`-parts `gamma_11 b + gamma_21 c` reach every residue, and `a` the `K`-parts. Then `L` is uniform whatever the data. (i) fails only if some `-alpha_k / beta_k` lies in `V_kappa`, a set of `2^kappa` elements of `K`: probability at most `4 * 2^(kappa - 128)`. (ii) fails only if both `-Im(alpha_k) / Im(beta_k)`, `k = 1, 2`, lie in `V_kappa` (or an `Im(beta_k)` is zero): probability at most `(2^kappa + 1)^2 / 2^128`. The OOD answer is one more `E` coordinate; it is uniform given `L` when its weight `eq(z_0, .)` has `K`-rank 2 on the kernel of the group's map onto `L`. Take a nonzero `s` in that kernel of degree below 4: one exists whatever the challenges, since `C Q` with `deg Q <= 5` gives at most 12 conditions on its 16 words. Its copies `What_j s` (`2 <= j < kappa`: the same words moved up by `2^j`, since `X_(c + 2^j) = What_j X_c` for `c < 2^j`) are in the kernel too, and `eq(z_0, c + 2^j) = r_j eq(z_0, c)` with `r_j = z_(0,j) / (1 + z_(0,j))`, `z_(0,j)` the coordinate of coefficient bit `j`. So the OOD answers of `s` and its copies are `A, r_2 A, ..., r_(kappa-1) A`, and their `K`-rank is below 2 only if `A = 0` or every `r_j` lies in `K`. `A` is `sum_i s_i eq(z_0, i)`, a nonzero multilinear polynomial over `E` in `z_0` of degree at most `kappa + 6`, and `s` depends only on the fold challenges, drawn independently of `z_0`: Schwartz-Zippel over `E` gives `Pr[A = 0] <= (kappa + 6) / 2^128`. Each `r_j` lies in `K` with probability `2^-64`, independently: `2^(-64 (kappa - 2))` for all of them. So `epsilon_ood <= (2 kappa + 6) / 2^128 + 2^(-64 (kappa - 2))` (the `kappa` more for `1 + z_(0,j) = 0`), at every `kappa`. `the_stack_ood_answer_is_masked_on_the_kernel` checks the construction (`s`, its copies' zero folded lane, rank 2) at `kappa = 10` for four group places.

So the simulator draws `L` uniform, `y_0` uniform (given `L`), and the rows uniform, as in Lemma R.

**The key commitment's opening** (section 4.7) sends everything in the clear: its tables, `L_K`, `H_K`, the group claim's value, `padfold`, the OOD answer and the rows. Its layout (section 4.4) puts uniform words at lanes 0 to 3 and 7, the keys at lanes 4 to 6; its claims' values are public (the row claim's and the mask claim's, section 4.5). Its masking is a rank condition: with `A_r` the map from the uniform words and the paddings to every value revealed, `A_d` the map from the key words, and `P` the claims' map, the opening reveals nothing of the keys past the claims' values iff `rank [[A_r, A_d], [0, P]] = rank A_r + rank P`. It splits into three parts, each closed at every `kappa` by a base case of fixed size. Write `D = gamma_4 gamma_5 gamma_6`: with eight committed lanes every fold weight is `w_u = D v_u`, `v_u` one of the eight products of `gamma_1, gamma_2, gamma_3`, and the folded lane is `P = D sum_u v_u f_u`.

> **Lemma K1 (rows and `padfold`).** Suppose that the `K`-span of `{v_u h : u < 8, deg h < 2}` is the 9-dimensional space `T_2` of `E`-polynomials of degree at most 4 whose `X^4` coefficient lies in `K beta_1 beta_2 beta_3`, and that no opened point is a root of `D` or of `M`. Then, given `P`, the opened rows and `padfold` are uniform on the set cut out by the level-0 check at each opened point, the divisibility of `padfold` by `D` and its top coefficient in `K prod beta`.
>
> *Proof.* The span hypothesis lifts to every `N >= 2`: `T_(N+1) = T_N + X T_N`, and the span at `N + 1` contains the span at `N` and `X` times it. Given target rows `rho_(u,i)` and `padfold` `Phi` satisfying the conditions, let `I_u` interpolate `(rho_(u,i) - f_u(x_i)) / M(x_i)` at the `q` points and `Z = prod (X - x_i)`. The check makes `Psi = Phi - sum_u w_u I_u` vanish at every `x_i`, so `Z | Psi`, and `D | Psi` with `gcd(Z, D) = 1`; `Psi / (Z D)` has degree at most `npad + 2 - q` and its top coefficient in `K beta_1 beta_2 beta_3` (`deg sum_u w_u I_u < npad + 5` as `q <= npad - 2`). By the span, `Psi / (Z D) = sum_u v_u S_u` with `deg S_u < npad - q`, and `R_u = I_u + Z S_u` gives the targets. Each target has as many preimages, so uniform paddings give uniform targets. ∎

> **Lemma K2 (the folded lane).** If the `K`-span of `{v_u h : u in {0, 1, 2, 3, 7}, deg h < 2}` is the same `T_2`, the uniform lanes map onto every folded lane the layout admits, `D` times `T_(2^kappa)`, and the keys' folded lane is one of them (`w_4, w_5, w_6` have degree at most 5, so their `X^(2^kappa + 5)` coefficient is zero). The same lift applies.

> **Lemma K3 (tables, `mu`, OOD answer).** On the kernel of the folded lane (`P = 0`, uniform and key lanes alike, the claims' values zero), the first three rounds leave lane 0 alone, `D f^(3)_0 = 0`, so `f^(3) = 0`: the last three rounds' tables vanish (12 `E` words), and the running claim after round 3, an `E`-linear function of the first three rounds' tables and of `lambda_ood y_K + lambda_group mu` with the coefficient `lambda_ood alpha_1 alpha_2 alpha_3 != 0` on `y_K`, is zero. So the 26 `E` words (52 `K`) of tables, `mu` and `y_K` lie in a subspace of `K`-dimension 26 on that kernel. If the uniform lanes' kernel reaches all of it, the keys show nothing more.

`the_key_stacks_base_cases_hold` checks K1's and K2's base cases (rank 9). Each fails only where a fixed `9 x 9` minor vanishes, a polynomial of degree at most 54 in the `K`-coordinates of the fold challenges: Schwartz-Zippel over `K` gives `54 / 2^64` each, and a root of `D` among the opened points `3 / 2^64`. `the_key_opening_hides_the_keys_at_real_sizes` checks K3's lower bound at `kappa = 10` and `12` (and once at 14): the uniform lanes' kernel vectors of degree below 32 already reach rank 26, the keys' reach no more, both with the batching by powers of one challenge and independently. That vectors of fixed degree suffice makes the condition's size independent of `kappa`, but its entries involve the claims' weights at the low coefficients, which the test draws at random; for the real weights its failure probability is bounded only by Schwartz-Zippel at a degree near `2^13`, about `2^-50`, and only if the polynomial is nonzero at those weights. So `epsilon_K <= 111 / 2^64 + epsilon_K3`, `epsilon_K3` about `2^-50` under that assumption.

**The root and the paths.** After the opened rows, an unopened leaf's lanes are still masked by the paddings only jointly, so the salts hide it: each unopened leaf's salt is 256 uniform bits independent of everything else the proof reveals, so in the random-permutation model the simulator sends a uniform root and uniform siblings, and a distinguisher making `Q` permutation queries tells them apart with probability at most about `Q N 2^-256` over the `N` leaves.

**The rank test** (`crates/stable_prover/pcs/src/whir_hiding.rs`) is the permanent check of both openings: every value level 0 reveals at once, the rows of every committed lane and `padfold` included, as a `K`-linear map of the data and of the uniform words and paddings, at random challenges; the leak is `rank [[A_r, A_d], [0, P]] - rank A_r - rank P` `K` words. The stack's opening leaks nothing at every data lane count from 1 to 60 (`kappa` 4 and 5, and 6 at five counts) and does if its high part is revealed; the key commitment's leaks nothing past its claims (`kappa` 4 to 7) and does without its group claim; the opening as first built leaks. At real sizes the same file checks Lemma K1's and K2's base cases, Lemma K3 at `kappa = 10` and 12, and Lemma L's OOD construction at `kappa = 10`.

### 3.8 Vectors

`leanvm-bench --prover stable fibonacci --n <N> --log-inv-rate <r> --zk-seed <64 hex digits> --proof-out <file>` writes the zk proof of the Fibonacci statement of `N` steps made from that seed. The same seed gives the same bytes at any thread count: the prover draws every word before its parallel work.

Any program: `leanvm-bench --prover stable --log-inv-rate <r> prove <source.py> [--replace NAME=VALUE] [--witness-file <file>] [--zk-seed <hex>] --out-dir <dir>` proves the statement of the source's `# public_input:` and `# witness` annotations (the test suite's, `crates/zkdsl_compiler/tests/suite/py_source.rs`), checks the proof, and writes `bytecode.bin`, `public_input.bin` and `proof.bin` as `formal/lean_vm/scripts/export-rust.sh` does.

## 4. Stages 2 and 3: the pads and the outer proof

Stages 2 and 3 implement (B') items 1 and 3 on top of stage 1. The plain protocol's messages are unchanged in number and order; a zk-mode proof adds the key commitment after the stack's OOD answer, sends the hidden section's scalars padded, reveals the opening's running claim after level 0's lane fold, and ends with the auxiliary values, the outer proof and the key commitment's opening. Plain proofs are bit-identical: none of this runs outside zk mode.

### 4.1 The transcript, in order

1. Setup, the stack's commitment and its OOD sample, as in stage 1.
2. The record's counts: three scalars, `hidden`, `aux` and `rows`, each a `K` element below `2^32` in the low word, the high word zero (section 4.3).
3. The key commitment: a zk-mode commitment (stage 1, section 3.4) of the key vector's words in its own layout (section 4.4), its root and its OOD sample. Its uniform lanes, paddings and salts are drawn after the key vector.
4. The hidden section (section 4.2), its bus grind the plain one.
5. The stack's opening (section 4.6), its level-0 tables, `padfold` and high part under keys.
6. The bus's bytecode check, recorded (section 4.3).
7. The auxiliary values, each under its key (section 4.3).
8. The outer proof (section 4.5).
9. The key commitment's opening (section 4.7).

### 4.2 The hidden section and the pads

The hidden section runs from the bus's first message to the Keccak reduction's last bit slice: the bus GKR's roots, rounds and layer values and its leaf claims' column values; the bytecode share; the table sumcheck's rounds and column values; the Keccak reduction's claims, rounds, layer values and slices. Every `E` scalar the prover sends there is sent as `x + k_i`, `k_i` the `i`-th hidden key, `i` counting from zero in transcript order. A scalar's two limbs are XORed with the key's (addition in `E`). Grinding nonces are not scalars and are never padded; the transcript absorbs the sent bytes, so every challenge is a function of the sent values, as in a plain proof.

The ring switch sends nothing. The stack's opening hides its level-0 lane-fold tables, `padfold` and high part the same way, as hidden scalars numbered after the Keccak slices' (section 4.6); its later levels and its queries are sent in the clear.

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

`l = max(1, ceil(log2(rows + 2)))`. Entry `e` is the key words `2e` (low limb) and `2e + 1` (high limb). The key commitment's stack has `2^m` words, lanes of `2^kappa = 2^(m - 6)`, `m` the least at least `MIN_STACKED_LOG` whose lanes 4 to 6 hold the key words and that has a zk query table at `(m, r)` (`verifier::zk::zk_key_stack`). Its committed lanes are the first 8: lanes 0 to 3 and lane 7 uniform words, the key words from lane 4 on (word `j` at stack word `4 * 2^kappa + j`), zero to the end of lane 6. It is committed in zk mode (section 3.4). Its opening is in the clear, so its uniform lanes must mask it: lane 0 reaches the folded lane's top coefficient, lane 7 sets every fold bit the key lanes set, and the group claim (section 4.7) masks the tables (section 3.7). A linear claim `sum_e c_e entry_e` on the key vector is the claim with word weights `(c_e, c_e y)` on words `(2e, 2e + 1)`, `E = K + K y`.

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

The opening's claims are those of a plain proof, whose values are now nodes, and the stack's OOD claim, whose value is public; the batching is a plain proof's, the target `sum_i lambda^i v_i` a node. The opening is stage 1's, with level 0's messages hidden:

- **Level 0's lane-fold tables** (six rounds of four `E` scalars), **`padfold`** (`npad + 6`) and **the high part** (6) are sent under keys: hidden scalars, numbered after the Keccak slices' in transcript order (tables, then `padfold`, then, after the next level's root, the high part). The prover sets the transcript's hiding around them (`pcs::whir::open`'s `hide`).
- **The claim is a node through every level.** The verifier's running claim starts at the target and takes each round's affine update `u_0 + beta c_0 + alpha (u_0 + claim + alpha w + beta (c_0 + c_1))`, linear in the hidden tables with public coefficients; level 0's query batch is `sum_q lambda_q (fold(row_q) + What_kappa(x_q) H(x_q) + M(x_q) padfold(x_q))`, linear in `H` and `padfold` with public coefficients (summed over the queries first); every later level's messages are public. The tail sumcheck derives its implied coefficient from the claim, so the claim stays a node to the end, and the terminal check `weight * folded(tail) = claim` is one row of the record (`(l + r) * 1 = 0`). No value of the opening in the clear is a function of the data but through `L`, the OOD answer and the rows (section 3.7).
- **No group claim, no revealed claim.** The first version of this section added a group claim and revealed the running claim `c_1` after level 0; both are gone. `c_1 = slope * target + offset`, with the tables public, revealed the target, one witness functional per proof (the review of `3193114e28`, point 2), and the group claim did not mask the tables at any placement (section 3.7).

The prover's claim order is the verifier's: the ring switch's claim, the point claims, then the OOD claim.

### 4.7 The key commitment's opening

The row claim, the mask claim and the key stack's OOD claim, in that order, then the group claim, are opened on the key stack. Their values are public, so the opening runs in the clear (`ZkOpening::Clear`), its claim an `E` value checked as in a plain proof. Its level-0 messages cannot go under keys, which would be keys of the vector being opened; the layout masks them instead (section 4.4):

- **The group claim**, before the batching: the verifier samples a point `p` of `kappa + 2` variables; the prover sends `mu`, the multilinear of the aligned slice of lanes 0 to 3 (the uniform group, stack words `0` to `4 * 2^kappa - 1`) at `p`, in the clear; then the prover grinds `BATCH_GRINDING_BITS` and the batching challenge follows. The group claim is batched last. It puts a uniform weight on the group, which the tables need (section 3.7).

The prover's level 0 for it is a dense weight (`pcs::open_dense`), its claims' weights placed from lane 4.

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
| the key opening's group claim's point `p` | none: a claim is true or false at any point, and one more claim cannot help the prover | none |
| each opening's batching `lambda` (on the key stack, the row, mask, OOD and group claims among the `J <= MAX_STACKED_CLAIMS` claims) | `(J + 1) L / |E|` | 13 bits (zk table) |
| each opening's fold rounds, OOD points, queries and tail | as the zk table's search | the PCS's grinds |
| the stack opening's hidden level-0 messages | none: each is fixed as `sent - k*` when sent, and by Lemma U (section 3.6) `H` and `padfold` fix the low part, so the claim the record carries is the plain verifier's | none |
| the record | none: its rows hold at `(k*, aux)` exactly when the plain checks pass at the `x_i` (a product row fixes its auxiliary value, an inverse row requires a nonzero value, an equality row is the equality, the opening's terminal row included) | none |
| the outer proof's `tau` | `l / |E|`: `sum_x eq(tau, x) F(x)` is the multilinear extension of `F` on the cube, nonzero when a row fails | `grinding_bits(l)` (new, section 4.11) |
| `alpha` | `2 / |E|`: a false sum survives `F + alpha g` for one `alpha`, and `alpha = 0` | none |
| each of the `l` rounds | `3 / |E|` (the eq factor times a quadratic) | `grinding_bits(3) = 0` |
| `gamma` | `2 / |E|`: three side claims batched | none |

Every entry is at most `2^-125`, and the protocol's round-by-round error is the largest entry, as in the plain protocol. The auxiliary values are sent before `tau`, so they are fixed before any outer challenge. The salts (section 3.4) are prover words inside the leaves and change no term.

**What a unique-decoding key opening would cost.** Not needed, but for comparison: below the unique-decoding radius, agreement above `(1 + rho) n / 2`, the list is one and each query errs with probability `(1 + rho) / 2`. The query term `((1 + rho) / 2)^omega <= 2^-(125 - 17)` then needs `omega = ceil(108 / log2(2 / (1 + rho)))` queries: 261 at rate 1/2, 160 at 1/4, 131 at 1/8 and 119 at 1/16 (a little more at the padded degree). The zk table's level-0 counts are 218 to 276 at rate 1/2, 109 to 122 at 1/4, 73 to 77 at 1/8 and 55 to 57 at 1/16: a unique-decoding key opening would cost about the same at rate 1/2 and 1.4 to 2.1 times the queries at the others, to remove a term that is already zero. So no separate query table is added.

### 4.9 What a zk-mode proof hides

The target is honest-verifier zero knowledge of the public-coin protocol at the public shape, its hashes in the random-permutation model; the Fiat-Shamir proof is then simulated by programming the sponge's outputs at the challenges, as usual, and each grinding nonce is recomputed from the simulated transcript as the prover finds it. None of this is formalized.

**What a proof reveals.** In transcript order, with what masks it:

| sent | masked by |
| --- | --- |
| the announced shape, the record's counts | nothing: the public shape (`zk_proofs_of_two_witnesses_have_one_shape`) |
| the stack's root; its OOD answer `y_0` | the salts (Lemma M); the random group (Lemma L) |
| the key commitment's root; its OOD answer | the salts; the key layout's uniform lanes (Lemma K) |
| every hidden scalar: the bus, the bytecode share, the table sumcheck, the Keccak reduction, the stack opening's level-0 tables, `padfold` and high part | its key (Lemma P) |
| the stack opening's later levels: roots, high parts, OOD answers, tables, the final lane, the tail sumcheck | functions of `L` and the challenges; `L` uniform (Lemma L) |
| the stack opening's level-0 rows, salts and paths | the paddings (Lemma R), the salts (Lemma M) |
| the auxiliary values | their keys (Lemma P) |
| the outer proof's `s_g`, `2l` round coefficients, `a, b, c` | the mask and the dummy rows (Lemma S) |
| the key commitment's opening, all of it | the key layout's uniform lanes and paddings, given its claims' public values (Lemma K) |

Grinding nonces are a function of the transcript before them.

**The lemmas**, each a statement about one part, for fixed challenges unless it says otherwise:

- **Lemma P (pads).** A hidden scalar is sent as `x + k`, `k` a fresh uniform entry of the key vector used for no other scalar. If `k` appears nowhere else in the view, `x + k` is uniform and independent of `x` and of the rest of the view. (One seed per proof: two proofs from one seed share their keys.)
- **Lemma M (Merkle).** A level-0 leaf hashes its 256-bit uniform salt with its row. In the random-permutation model, the root and the siblings of the opened paths, with the unopened leaves' contents replaced by uniform salts and zero lanes, are distributed within `Q N 2^-256` of the real ones, `Q` the distinguisher's permutation queries, `N` the leaves.
- **Lemma R (rows)** (section 3.7): the stack opening's opened rows are uniform and independent of the rest, perfectly, given that `padfold` is hidden.
- **Lemma L (low part and OOD answer)** (section 3.7): given `y_0`'s weight and the fold challenges, `(L, y_0)` is uniform except with probability `epsilon_L + epsilon_ood` over the challenges, `epsilon_L <= 4 * 2^(kappa - 128) + (2^kappa + 1)^2 / 2^128` and `epsilon_ood <= (2 kappa + 6) / 2^128 + 2^(-64 (kappa - 2))`, at every `kappa`.
- **Lemma S (outer proof, Libra).** The sent `s_g = g_c + sum_j tau_j (g_j0 + g_j1)`, round `i`'s coefficients 1 and 2, which contain `alpha g_i0` and `alpha g_i1` (`g_i0, g_i1` in no earlier message), and `a, b`, which contain `e_1 u_1 + e_2 u_2` and `e_1 v_1 + e_2 v_2` with `e_j = eq(r, dummy_j)`: the map from the mask and the dummy operands onto them is triangular, so they are uniform when `alpha != 0` and `e_1, e_2 != 0`. Given `a` and `b`, `u_2` and `v_2` are affine in the free `u_1` and `v_1`, and `c - (its public part) = k u_1 v_1 + l u_1 + m v_1 + n` with `k = e_1 (e_1 + e_2) / e_2`. When also `e_1 != e_2`, `k != 0` and this is `k (u_1 + m / k)(v_1 + l / k) + n'`: of the `|E|^2` pairs `(u_1, v_1)`, the value `n'` is hit `2|E| - 1` times and every other value `|E| - 1` times, so `c` is within `(|E| - 1) / |E|^2 < 1 / |E|` of uniform, within the `2 / |E|` counted below. The checks `alpha != 0`, `e_1, e_2 != 0` and `e_1 != e_2` fail with probability at most `4 / |E|`. The mask claim's value and the row claim's value are then the verifier's own functions of these.
- **Lemma K (key opening).** Given the values of its row, mask and OOD claims, the key commitment's opening (tables, folded lane, group claim's value, `padfold`, rows) is distributed independently of the key vector, except with probability `epsilon_K` over its challenges: Lemmas K1 to K3 of section 3.7, `epsilon_K <= 111 / 2^64 + epsilon_K3`, `epsilon_K3` about `2^-50` (section 6). The key commitment's OOD answer is one of the masked values.

**The simulator**, given the statement and the shape:

1. samples every challenge uniformly (the honest verifier's), and the stack's and the key commitment's salts;
2. samples `L` uniform in `E[X] / (What_kappa)` and `y_0` uniform; computes the stack's root over salted leaves whose opened rows are uniform words and whose unopened ones are salts and zeros;
3. samples every hidden scalar and auxiliary value uniform;
4. runs the stack opening's later levels as the honest prover does on `L` with the honest weight (public), and sends uniform words for level 0's opened rows;
5. samples the outer proof's `s_g`, round coefficients and `a, b` uniform and `c` as Lemma S says, and derives the row and mask claims' values as the verifier does;
6. picks any key-stack content whose row, mask and OOD claims take those values and the sampled OOD answer (three linear conditions), uniform lanes and paddings, and runs the honest key opening on it.

**The hybrids**, from the real proof to the simulator's:

| hybrid | change | distance |
| --- | --- | --- |
| H1 | the roots and paths of both commitments from salts and zero unopened leaves (Lemma M) | `2 Q N 2^-256` |
| H2 | the key opening from a made-up key stack with the same claim values (Lemma K) | `epsilon_K` |
| H3 | the outer proof's messages as step 5 (Lemma S) | `5 / |E|` |
| H4 | every hidden scalar and auxiliary value uniform: after H1 to H3 the keys appear nowhere else (Lemma P) | 0 |
| H5 | `L` and `y_0` uniform (Lemma L), level 0's rows uniform (Lemma R: `padfold` is uniform after H4) | `epsilon_L + epsilon_ood` |

H5 is the simulator's view. **Total, without the checks below**: `epsilon_ZK <= 2 Q N 2^-256 + 5 / |E| + epsilon_L + epsilon_ood + epsilon_K`. For `kappa <= 24` every term but `epsilon_K` is below `2^-100`; `epsilon_K` is about `2^-50`.

**The target** is a statistical distance of at most `2^-100` per proof. The stack's opening meets it; the key commitment's does not, because its masking rests on `K`-rank conditions, and a condition on how an `E` challenge sits relative to `K` fails with probability near `2^-64` times a degree. A Schwartz-Zippel bound over `E` does not apply, since the conditions are `K`-linear and not `E`-polynomial; Lemma L's amplification (independent coordinates, each failing with probability `2^-64`) does not carry over to the tables, whose rounds share their challenges.

**The prover rejects bad challenges** (`crates/stable_prover/pcs/src/zk_checks.rs`, `lean_vm_core::zk::spartan_challenges_ok`). Every condition above is a predicate on public values only (challenges, the opening's batched weight, layout), and each has one function, which the prover runs and the tests call:

| predicate | lemma | function |
| --- | --- | --- |
| every round's root `alpha_k / beta_k` lies outside `K` (so `C` and `D` have no root in any domain, and `alpha_k != 0`) | L (i), K1, K3 | `zk_checks::fold_roots_outside_k` |
| `Im(alpha_1) + Im(beta_1) X` is nonzero with no root in `V_kappa` | L (ii) | `zk_checks::low_part_onto` |
| `A != 0` and `r_2` outside `K`, for a kernel vector `s` of degree below 4 on the group and its copy `What_2 s` | L, the OOD answer | `zk_checks::stack_ood_masked` |
| the two base cases have rank 9 | K1, K2 | in `zk_checks::key_opening_ok` |
| (tables, `mu`, `y_K`) have rank 26 on the uniform lanes' 91 kernel vectors of degree below 32, under the opening's own weight | K3 | in `zk_checks::key_opening_ok` |
| `alpha != 0`, `eq(r, dummy_1)` and `eq(r, dummy_2)` nonzero and distinct | S | `spartan_challenges_ok` |

The stack's opening runs `zk_checks::stack_opening_ok` and the key commitment's `zk_checks::key_opening_ok` once level 0's rounds are done; the outer proof runs Lemma S's after its sumcheck. A failure marks the transcript rejected (`ProverState::reject`); the attempt runs to its end and is discarded, and `cpu::prove_zk` proves again from the stream's next words, at most `MAX_ZK_ATTEMPTS = 8` times, then returns `ProveError::ZkChallengesRejected`. Each attempt fails with probability below `2^-49` (the sum of the bounds above), so eight failures have probability below `2^-392`. The checks cost a few milliseconds per proof (the key commitment's K3 rank; the stack's checks take a fraction of a millisecond), and the verifier does not run them. `a_rejected_attempt_is_proved_again_from_fresh_randomness` forces one failure (a test-only hook, `zk_checks::force_rejections`, behind `stable_pcs`'s `test-hooks` feature; `verifier`'s `test-hooks` gates `verify_zk_point_opening`, which reads a hidden opening with zero keys). Only dev-dependencies turn these features on. A `compile_error!` outside debug builds cannot guard them, since `cargo test --release` builds them in release mode, so `test_hooks_reach_no_normal_build` checks the workspace's normal and build feature graph (`cargo tree -e normal,build,features`) for them instead; a shipped binary is built from that graph. and checks that the second attempt gives a valid proof different from the first attempt's, and that eight failures give the error; `os_seeded_zk_proofs_verify_and_differ` checks that honest proofs pass at the first attempt; `the_hiding_checks_pass_at_random_challenges` and `the_spartan_check_fails_where_lemma_s_does` check the predicates.

**Soundness is unaffected.** The verifier and the proof format are unchanged, and a restart is only something any prover, honest or not, may always do: proving again from other randomness until it likes the challenges. Section 4.8's terms bound a cheating prover however many attempts it makes, within the grinding and query budget they count, so the honest prover's at most eight attempts change nothing.

**The simulator conditioned on the predicate.** Write `G` for the event that every predicate holds; it is a function of the public transcript. The honest prover's proof is distributed as a real proof conditioned on `G`: an attempt's randomness is fresh and independent of the discarded ones, and no random-oracle query repeats across attempts, since every challenge is drawn after the stack's root, which hashes the attempt's fresh 256-bit salts (a repeat has probability at most `Q^2 2^-256` over the queries). So each attempt's challenges are uniform and independent of the earlier attempts', and the proof kept is one uniform attempt conditioned on `G`. The simulator samples its challenges, as in step 1, and the rest as in steps 2 to 6, and starts again if `G` fails, at most eight times as the prover does. On `G`, Lemmas L, K and S hold exactly, so hybrids H2 and H5 cost nothing and H3 costs only Lemma S's quadratic term. Conditioning both sides on the same public event keeps them equal up to the remaining terms:

```text
epsilon_ZK <= 2 Q N 2^-256     (Lemma M: both commitments' roots and paths, Q permutation queries, N leaves)
            + 2 / |E|          (Lemma S: c, a bilinear form in the two free dummy operands)
            + 8 Q^2 2^-256     (a random-oracle query repeated across the at most eight attempts)
           ~= 2^-127
```

with `epsilon_L`, `epsilon_ood` and `epsilon_K` gone, and the target of `2^-100` met.

The tests that check the shape of this argument on real proofs: `zk_proofs_look_uniform_past_their_shape` (two witnesses of one public input, each from its own seed: no sent value repeats at its place, and the bits of the sent scalars and of the opened symbols are balanced, overall and bit by bit), `zk_proofs_of_two_witnesses_have_one_shape`, and `whir_hiding.rs` for Lemmas L, R and K's rank conditions.

### 4.10 Changes to stage 1

For the model of stage 1 (`leanVM-zk-formal`), what stages 2 and 3 change in what section 3 specifies:

1. **The group claim** (section 4.7; removed from the stack's opening by section 4.12) is added to every zk-mode opening, the stack's included: a point of `kappa + 2` variables sampled before the batching, `mu` sent in the clear, a grind of `BATCH_GRINDING_BITS`, and the claim batched last. Stage 1's opening had no such step.
2. **The revealed claim** `c_1` is sent after level 0's lane-fold rounds and before `padfold`, in every zk-mode opening. Removed by section 4.12.
3. **The lane-fold messages** are masked by the group claim instead of by pads: section 3.7's last item and (B') item 2 had them padded. Superseded by section 4.12: the stack's are under keys, the key commitment's masked by its layout.
4. **After the stack's OOD answer**, the record's three counts and the key commitment (its root and OOD sample) come before the bus; the key commitment's random group and paddings are drawn after the key vector, so the draw order is section 3.2's.
5. **The bus grind** is the plain one (it was 12 bits longer in `e7ef13baae` and `db3cd2cfa6`; section 4.11).
6. **The stack opening's batched target** is a node: its check against `c_1` is recorded, not made in the clear. The opening's batching and its levels past level 0 are otherwise stage 1's. Superseded by section 4.12: the claim is a node through every level.

7. **Salted level-0 leaves** (section 3.4, steps 3 and 5): the prover draws `4` words per level-0 leaf after the paddings; a leaf hashes `4 + 64` words, the salt between the absent lanes' zeros and the row; an opened level-0 row is sent as `4 + n` words, salt first. This changes stage 1's wire format and draw order: stage-1 vectors made before this change (`12f6a54644`) no longer match.
8. **The hiding claim** of section 3.7 is restated (and restated again by section 4.12): (rows, `padfold`) is uniform on the set `S` cut out by the level-0 check, the divisibility by `D` and the top coefficient, given `f^(1)` (not uniform on the whole check set), and the root's simulation rests on the salts (the paddings keep `2n - 16 + deg D` free words jointly after `padfold`, not 256 bits per leaf).

The zk layout (section 3.3), the padded encoding, `padfold` and the zk IV are unchanged.

### 4.11 Changes to stages 2 and 3

For the formal model, what changed after stages 2 and 3 were first committed (`e7ef13baae`, with the salts of `db3cd2cfa6`):

1. **No extra bus grind.** The bus grinds `bus_grinding_bits(mu)`, as in a plain proof. The `+12` bits (`LIST_GRINDING_BITS`) are gone, by section 4.8's derivation.
2. **A grind before the outer proof's `tau`**: `grinding_bits(l)` bits, `l = log_rows(rows + 2)` (two bits or fewer for `l <= 32`). The nonce sits between the auxiliary values and `tau`.

The wire format is otherwise unchanged, and so is the draw order.

### 4.12 Changes after the review of `3193114e28`

For the formal model, what the fixes after the independent review of `3193114e28` change. Stage-1 and stage-3 vectors made before them no longer match.

1. **The padding multiplier** (section 3.4, step 4) is `M(X) = What_kappa(X + s) What_1(X + s) What_2(X + s)`, of degree `2^kappa + 6` (`verifier::whir::zk_padding_factor`, `ZK_PADDING_FACTORS = [kappa, 1, 2]`), not `What_kappa(X + s)`. With the old one, `M = What_kappa + c` for a constant `c`, and a prover could move any `Delta` of degree at most 5 between the low part, the high part and `padfold` (`(L + c Delta, H + Delta, padfold + Delta)`) and open the commitment to any value (`a_zk_opening_refuses_a_value_moved_between_its_parts`). Lemma U (section 3.6) is the new uniqueness argument.
2. **The zk query table** (`WHIR_QUERIES_ZK`) is regenerated for level 0's degree `2^kappa + npad + 6 + ZK_PADDING_DEGREE` (`ZK_PADDING_DEGREE = 6`); level 0's counts rise by at most two, deeper levels are unchanged.
3. **The stack's opening** (section 4.6): level 0's lane-fold tables, `padfold` and high part are hidden scalars, numbered after the Keccak slices'; no group claim, no `mu`, no `c_1`; the claim is a node from the batched target through every level to the terminal check, one row of the record. Its claims are the ring switch's, the point claims and the OOD claim.
4. **A zk-mode opening's level 0 is never its final level** (`VerifierError::WhirShape`).
5. **The key commitment's layout** (section 4.4): 8 committed lanes, lanes 0 to 3 and 7 uniform, the key words from lane 4 (`KEY_DATA_LANES = 4..7`), `m` the least with `3 * 2^(m - 6)` words of room and a zk table (`zk_key_stack`). Its group claim is on lanes 0 to 3 (`kappa + 2` variables at offset 0). Its opening is in the clear (`ZkOpening::Clear`).
6. **The draw order** (section 3.2): the key commitment draws lanes 0 to 3, then lane 7, then its paddings and salts; the stack's random group is as before.
7. **The hiding argument** is section 3.7's Lemmas R and L for the stack and the rank condition (Lemma K) for the key commitment, with section 4.9's hybrids. The rank test `whir_hiding.rs` replaces the `LevelZero` model.
8. **The default randomness** is `cpu::os_zk_stream` (an OS seed). The stream itself is unchanged.
9. **The ring switch's target** is computed as `sum_k B_k^(2^k)` by Horner in squarings, `B_k = c_k^(2^-k) sum_i (x^(2^-k))^i s_i` (`ring_switch::ring_target`): the same value, so plain proofs are unchanged, but a recording walk makes 63 product rows there instead of 672 (seven squares per slice, then `sum_p 8p`). The record, the auxiliary values and the outer proof shrink accordingly (about 14 KB of a TzEL transfer's zk proof).
10. **The prover rejects bad challenges** (section 4.9): the honest prover is a loop of at most `MAX_ZK_ATTEMPTS = 8` attempts, each drawing fresh words from the stream in section 3.2's order, kept at the first whose public transcript satisfies the predicate `G` (`zk_checks::stack_opening_ok`, `zk_checks::key_opening_ok`, `spartan_challenges_ok`), and an error after eight. The simulator is rejection sampling on the same `G`. The verifier and the wire format are unchanged. The model's honest-prover distribution is the conditional one, and its zero-knowledge statement is about it; the soundness statement is untouched.

### 4.13 Changes: one commitment (the keys in the stack)

For the formal model, what moving the key vector into the main stack changes. It supersedes sections 4.4's key layout, 4.6 and 4.7, and the parts of 3.7, 4.8 and 4.9 on the key commitment; stage-1 and stage-3 vectors made before it no longer match. Plain proofs are unchanged (`identical_proofs`).

**Why the opening must be in the clear.** With the keys in the stack, the stack's opening is also the keys' opening, so it can only come after the outer proof, whose rows bind the keys. Section 4.6's opening hid its level-0 tables, `padfold` and high part under keys and carried its claim as a node into the record, which the outer proof proves: that is circular once the keys are opened by the same opening. So the one opening runs in the clear, and the stack's layout masks it, as the key stack's layout masked the key opening.

1. **The layout** (`verifier::zk::zk_stack`, `ZkStack`). The stack has 64 committed lanes of `2^(m - 6)` words, every one committed (no absent lanes). Lanes `UNIFORM_LANES = [0, 1, 2, 3, 51, 55, 59, 63]` hold uniform words. The plain stack's blocks are moved lane by lane around them (`ZkStack::lane_map`, `ZkStack::physical`): blocks of a lane or more, and the key block, largest first, each take the lowest aligned run of free lanes; then each lane of the smaller blocks (which the plain layout packs into lanes, as before) takes the lowest free lane. A block keeps its alignment and its in-lane offsets, so a claim's point is unchanged and only its offset moves. The key vector (section 4.4's words, unchanged, dummies, mask, hidden keys, aux keys, in that order) is one aligned run from `keys_offset`. Every other lane is zero. `m` is the least at least the plain stack's and `MIN_STACKED_LOG` with a zk query table at `(m, r)` and a placement that fits. TzEL's 2-input transfer: `m = 19` as before (39 plain lanes, one key lane), and no key commitment.
2. **Why these lanes.** The rank test (`whir_hiding.rs`) at `kappa = 4` and 5 shows what the clear opening needs. Lane 0 must be uniform, as must its quad (the first two rounds' sides). Four more uniform lanes are needed, in four distinct quads, together setting bits 2 to 5, so that each of the last four rounds has a uniform lane on its `G` side. And the group claim must weight every uniform lane. A data-first layout (lane 0 data), or the two-commitment layout (group after the data), leaks 10 to 42 `K` words. Two late lanes leak at every size, and late lanes in one quad leak. A group claim on lanes 0 to 3 alone leaks 2 words when the data stays below lane 32. A bit permutation or XOR of the plain layout cannot place more than 32 data lanes around such a set, hence the lane map.
3. **The draw order** (section 3.2): the key vector, the uniform lanes in `UNIFORM_LANES` order, the 64 lanes' paddings, the salts. The stack's random group of section 3.3 is gone.
4. **The wire order.**
   - The announced shape and the record's three counts are read before the stack's root, since the counts size the key block and the layout. Each count must have a zero second limb and be below `2^32`.
   - Then the root and the OOD answer (both commitments' OOD samples become this one).
   - Then the plain messages, with the ring switch's map drawn where the plain walk draws it.
   - Then the auxiliary values and the outer proof (`tau`, `alpha`, rounds, `gamma`).
   - Then the **group claim**: the verifier samples a point `p` of `m - 6` variables and a scalar `c_j` per uniform lane. The prover sends `mu = sum_j c_j lane_(u_j)(p)` in the clear, then grinds `BATCH_GRINDING_BITS`.
   - Then the batching challenge `lambda`, then the opening (`verify_zk_opening`, `pcs::open_zk`), in the clear, with the salts at level 0.
5. **The claims.** The opening batches, in order:
   - the ring switch's claim;
   - the point claims;
   - the OOD claim;
   - the row claim and the mask claim (section 4.5);
   - the group claim, last.

   A plain claim whose value is a node `c + sum_i a_i k_i` (a constant plus keys, through the record) is moved onto the keys. Its weight gains `a_i` at key `i`'s word, and its value becomes the public `c` (`Recorder::pull_back`). One pull-back covers every claim, scaled by its power of `lambda`, after `lambda` is known (`zk::outer::opening_keys`, `entry_weight`). The row and mask claims' values are public, as before, and their weights are on the key block. So every value is public and the opening checks an `E` value as a plain one does.
6. **Removed.** The key commitment and its root, OOD, group claim, opening and query terms. The hidden level-0 tables, `padfold` and high part (113 hidden scalars fewer in TzEL's transfer). The opening's terminal row of the record. `ZkOpening`. `zk_checks::low_part_onto`, `stack_ood_masked`, `stack_opening_ok` and `key_opening_ok`.

**Soundness** (section 4.8, revised).
- **Binding.** The keys are words of the stack, so after `z_0` the prover faces one message `g*`, which fixes the stack and the keys together, before the bus. The key commitment's OOD term is gone. Each hidden value is `sent - k*` from the moment it is sent, as before.
- **Order.** Each claim is a fixed linear functional of `g*` before `lambda`:
  - the plain claims' weights come from challenges drawn before `lambda`;
  - their nodes' coefficients `a_i` are fixed by the record, whose challenges are all drawn before `lambda`;
  - the row and mask claims' weights come from `gamma` and the outer proof's point, drawn before `lambda`;
  - the group claim's `p` and `c_j` are drawn before `mu` is sent, and `mu` before the grind and `lambda`.

  Moving a node's key part onto the weight is the identity `<W, g> = c + <a, k>` iff `<W + a, g> = c`, applied before batching, so the batched claim is true iff each is, except with the batching error.
- **The table.**

| message | error | grind |
| --- | --- | --- |
| the stack's OOD point `z_0` | `C(L, 2) m / |E|` at the padded degree, as before | 15 bits (zk table at `(m, r)`) |
| the group claim's `p` and `c_j` | none: one more claim, true or false at any point | none |
| `lambda` | `(J + 1) L / |E|`, `J = 1 + points + 1 + 2 + 1 <= MAX_STACKED_CLAIMS` | 13 bits |
| the opening's fold rounds, OOD points, queries, tail | as the zk table's search at `(m, r)`, unchanged | the PCS's |
| the record | as before, without the opening's terminal row | none |
| the outer proof | as before | as before |

  The zk query table is unchanged. Its entry is read at the merged stack's `m`, which can exceed the plain stack's by one when the key block does not fit.

**Hiding** (sections 3.7 and 4.9, revised). Lemma K' replaces Lemmas L, R and K. Its form is Lemma K's: a rank condition on the map from the uniform words, the paddings and the secret words (data and keys) to every value the opening shows. Those values are:
- the tables;
- `L` and `H`;
- `mu`;
- `y_0`;
- the rows;
- `padfold`.

The claims' values are public (data claims moved onto the keys, as in item 5). The three lemmas:

- **K'1 (rows and `padfold`).** The base case is the `K`-span of the 64 lanes' fold weights times polynomials of degree below 2. It must be the 15-dimensional space of degree at most 7 whose top coefficient lies in `K prod beta`. The lift to every degree is K1's.
- **K'2 (the folded lane).** The base case is the uniform lanes' span at degree below 3, which must be the 17-dimensional `T_3`. It lifts as in K2, so the uniform lanes reach every folded lane the layout admits.
- **K'3 (tables, `mu`, `y_0`).** On the kernel of the folded lane, the 24 table scalars, `mu` and `y_0` are 52 `K` words. The claim after the last round is zero there, so they span at most 50. The condition is that the uniform lanes' kernel vectors of degree below 32, under the opening's own weight, reach 50.

`the_zk_opening_hides_at_real_sizes` checks K'3 at `kappa = 10` and 12, with the batching by powers and independently. The uniform lanes' folded rank (75) equals all lanes'. On the kernel, they reach 50, and every lane with the claims' values factored out reaches no more.

`the_zk_stacks_base_cases_hold` checks K'1 (15) and K'2 (17), and that lanes `{0, 1, 2, 3, 63}` fall short.

`the_zk_opening_reveals_nothing_past_its_claims` checks the full level-0 view. It covers tables, folded lane, `mu`, OOD, every lane's rows and `padfold`, and leaks nothing at every data lane count from 1 to 56 at `kappa = 4`, and at four counts at `kappa = 5`. `the_zk_opening_needs_each_part_of_its_layout` checks that each part of item 2 is needed.

K3's upper bound of 26 became 50 by the same argument, not formalized. As before, the lemma's failure probability over the challenges is not bounded usefully: it rests on Schwartz-Zippel at the weight's degree. So the prover's predicate makes it exact on accepted transcripts. `zk_checks::zk_opening_ok` (fold roots outside `K`; rank 15; rank 17; K'3 rank `ZK_KERNEL_RANK = 50`) replaces `stack_opening_ok` and `key_opening_ok`.

The simulator draws:
- the stack content: any content whose claims take the honest public values, the `y_0` it sends, and `mu`, with uniform lanes and paddings;
- the outer proof as step 5.

It then runs the honest opening. The hybrids are H1 (one commitment: `Q N 2^-256`), H2 (the opening from a made-up stack, Lemma K', zero on `G`), H3 and H4 as before. H5 goes, as Lemmas L and R are not used. Lemma P now covers the bus, the bytecode share, the table sumcheck, the Keccak reduction and the auxiliary values only.

**Costs**, TzEL zk proofs, measured on an M-series Mac mini, the two builds interleaved over two rounds of five repeats each (another job was running on the machine):

| proof | rate | proof size (KiB) | prove (ms) | verify (ms) |
| --- | --- | --- | --- | --- |
| transfer, 2 inputs | 1/8 | 177.8 to 133.2 | 75 to 70 | 4.5 to 3.6 |
| transfer, 2 inputs | 1/16 | 160.4 to 118.4 | 92 to 85 | 4.1 to 3.5 |
| transfer, 1 input | 1/8 | 179.1 to 129.7 | 64 to 53 | 4.7 to 3.5 |
| shield | 1/16 | 160.7 to 114.2 | 74 to 59 | 4.1 to 3.4 |

Across the ten shapes, proofs are 25 to 29% smaller, proving is 5 to 20% faster and verifying is 15 to 25% faster. The removed parts are:
- the key opening: 2478 entries, 2^17 words;
- the 113 hidden scalars;
- the opening's record row.

The opened rows grow from 44 to 64 lanes. The in-guest verifier is estimated at about 74k cycles fewer per child: the key opening's WHIR, about 61k, and its `padfold` check, about 13k, against about 3k more in the main opening's group claim and lane remap. That is about 270k to 199k cycles at rate 1/8 and 236k to 180k at 1/16. The prover encodes 64 lanes instead of about 44 (zero lanes could be skipped) and builds level 0's batched weight densely (`2^m` `E` words).

## 5. Formalization map

What each step of the argument would reuse in `formal/`:

| step | reuses |
| --- | --- |
| the zk mode's transcript and IV | `Statement/Verifier/Transcript.lean` (the sponge), `Statement/Keccak.lean` |
| the randomness `ZkStream` | `Statement/Keccak.lean`'s permutation, run as a counter-mode stream; in the security games, replaced by uniform coins (`Statement/Probability.lean`, `Coins`) |
| the padded encoding | `Statement/Prover/Ntt.lean` (the encoder), `Statement/Verifier/Whir.lean` (`novelEval`, `Subspace`) |
| `padfold` and the folds | `Statement/Prover/Whir.lean` (`mulXA`, `foldLanesA`), `Statement/Verifier/Whir.lean` (`foldRow`) |
| soundness of the padded level 0 | the WHIR soundness under `lean_vm/LeanVM/Protocol/Whir/Sound/` at the padded degree, and the OOD binding (`Protocol/EndToEnd/Front/OodBind.lean`) |
| hiding of the opening | new: Lemma R (evaluation of the paddings at `q <= npad` points is onto), Lemma L (the group's map onto `E[X] / (What_kappa)` is onto under conditions (i) and (ii)), Lemma K's rank condition, and programming the permutation on high-entropy leaves (the random-permutation model of `Statement/Probability.lean`) |
| the draw order (3.2) | `ZkStream` words split in order: stack group, stack paddings and salts, key vector, key lanes 0 to 3 and 7, key paddings and salts (`the_record_holds_at_the_documented_keys` reads the key vector at that place) |
| the pads (4.2) | new: one lemma, a padded value is uniform and independent of the value |
| the record (4.3) | the Lean verifier (`Statement/Verifier/*`) interpreted over a symbolic arithmetic: its checks over `E` hold at the opened values iff every recorded row holds at the keys (DHRR26, Lemma 4.3); the counts depend on the shape alone |
| the outer proof (4.5) | the sumcheck lemmas (`Protocol/TableSumcheck.lean`'s sumcheck soundness) for soundness; Libra's mask lemma for hiding (new, the mask's `1 + 2l` coefficients against `l + 2` revealed functionals) |
| the key opening's group claim (4.7) | new: Lemma K's rank condition with the group claim's row |
| the claim as a node (4.6) | the fold round's affine map of the claim (`Statement/Verifier/Whir.lean`), iterated, over a symbolic arithmetic as for the record |
| uniqueness of the padded level 0 (3.6) | new: Lemma U, a degree count |
| soundness (4.8) | the OOD separation lemma (`Protocol/EndToEnd/Front/OodBind.lean`) applied to the key commitment as to the stack, then the plain soundness proof on `(g*, k*)`; the sumcheck lemmas for the outer proof's `tau`, `alpha`, rounds and `gamma` |

## 6. Status

- Implemented: sections 3 and 4 in the stable prover and `crates/verifier`, behind the zk entry points. The experimental prover, the guest, the Lean verifier and the aggregation are unchanged and accept no zk proof.
- Tested (`crates/stable_prover/lean_vm_core/tests/verifiers/zk.rs`): zk proofs verify only in their mode; tampered proofs are refused; every sent scalar is bound; the proof is a function of the seed; two witnesses give one shape; the record holds at the keys read off the stream at their documented place and fails with one key changed; the uniformity statistics of section 4.9; an OS-seeded proof verifies. The PCS tests (`crates/stable_prover/pcs`): the forge of section 4.12 item 1 is refused, on both layouts and three directions; the rank test of section 3.7. The outer proof has a unit test of completeness and of a wrong row (`lean_vm_core::zk`), the recorder one of its rows and pull-back (`verifier::zk::record`). Plain proofs are bit-identical (`bench/tests/identical_proofs`).
- Not established: the hiding checks make Lemmas L, K and S exact on the accepted transcripts (section 4.9), but that the predicates imply the lemmas is argued in section 3.7, not formalized, and Lemma K3's upper bound of 26 is argued for the opening's weight structure (the claims' weights on the key lanes only); section 4.9's simulator is written at the level of lemmas and hybrids, not proved in full or formalized; the soundness accounting of section 4.8 is written out but not formalized.
- Costs: with the 12 bits removed (section 4.11), the zk prover's extra time is the second commitment, the record and the outer proof. After section 4.12 (mean of five runs, 16 cores, loaded machine), against `3193114e28`:

  | workload | plain | zk at `3193114e28` | zk now |
  | --- | --- | --- | --- |
  | TzEL transfer (9410 cycles), rate 1 | 179472 B, 0.12 s, 7.0 ms | 317830 B, 0.18 s, 17.9 ms | 322476 B, 0.20 s, 17.3 ms |
  | same, rate 2 | 129056 B, 0.13 s, 6.1 ms | 225164 B, 0.17 s, 11.0 ms | 229875 B, 0.21 s, 11.4 ms |
  | Fibonacci `n = 10^6`, rate 1 (one run) | 249.3 KiB, 1.07 s, 7.7 ms | 382.4 KiB, 1.43 s, 18.7 ms | 388.0 KiB, 1.44 s, 17.7 ms |

  The fix adds about 5 KB (1.5%) to a zk proof: the hidden level-0 messages bring their auxiliary values and record rows, and level 0 opens up to two more queries.

## References

- [DHRR26] VEIL, the zero-knowledge compiler the spec branch `zk-stack/1-spec` follows (`doc/leanvm/refs.bib` there).
- [XZZPS19] Libra: masked sumcheck.
- [Set20] Spartan.
