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
3. The verifier runs its own checks over the padded transcript as a recorder: a hidden value is a node of a linear graph over the keys, a product of two hidden values one rank-one row. A small Spartan proof, zero knowledge by a Libra mask of its own (a fixed protocol of its own), shows the keys satisfy the record, and one opening of the committed keys discharges it.

Every reduction, the Keccak GKR included, is covered by one generic argument: what the verifier sees of them is uniform pads, and the checks on them are proved inside the outer proof. No reduction and no table changes. The changes are the transcript (pads), the PCS (hiding), a new crate (recorder, Spartan, keys) and the verifier's recording mode. The earlier implementation measured, on leanXMSS-100 (Apple M1 Pro, 16 threads, from its commit message): proving 0.27 s plain against 0.29 s to 0.32 s, proof 296 KiB against 485 KiB, verifying 3.8 ms against 7.5 ms. Its size was about 3,500 lines of Rust and 220 lines of specification.

Rebase surface. The transcript and the PCS changes are local. The recorder is the costly part: upstream's `crates/verifier` computes over the concrete `E`, so recording needs either its arithmetic made generic (every module of the verifier touched, a large rebase surface) or a second, recording walk of the protocol kept in step with the verifier by a test that runs both on every proof. Soundness needs no change to the plain grinds: the keys are committed in the stack, whose OOD sample comes before any other challenge, so later challenges face one stack and one key vector (section 4.8).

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

Stage 1 implements the mode, its randomness, and (B') item 2: the hiding commitment and the opening after the lane fold, on a stack whose layout (section 3.3) also holds stage 2's key vector and whose uniform lanes mask the opening, which runs in the clear. It is sound on its own (it is the plain protocol over a padded code) and keeps plain proofs bit-identical. It does not make the proof zero knowledge: everything in section 1's table except the commitment's and the opening's symbol-level leakage is still sent in the clear (section 6).

### 3.1 The mode

`verifier::verify_execution_zk` and the stable prover's `cpu::prove_zk` take the mode's place in the API; the plain entry points are unchanged. A zk proof binds its mode through its Fiat-Shamir IV:

```text
iv_zk = Keccak-256(ZK_TAG || iv),   ZK_TAG = "leanvm-zk-v1"
```

`iv` the program's IV (`Bytecode::fiat_shamir_iv`). So no challenge of a zk proof is one of a plain proof, and a proof of either mode fails as the other.

### 3.2 The randomness

The prover takes one source of randomness, the trait `verifier::zk::ZkRandomness`, a stream of uniform 64-bit words. Every value it draws is one word, a `K` element, and the prover draws them on one thread, before any parallel work, in this order:

1. the key vector (section 4.4): for each of the two dummy rows, `u` then `v` (`w = u v` is not drawn), then the outer mask's `1 + 2l` coefficients, then one key per hidden scalar, then one per auxiliary value; every entry is two words, the low limb first;
2. the stack's uniform lanes (section 3.3), in `UNIFORM_LANES` order, each lane's words in stack order;
3. the paddings of the 64 lanes, lane 0 first (section 3.4, step 2);
4. the salts, leaf 0 first (section 3.4, step 3).

A proof whose challenges fail a hiding check (section 4.9) is discarded and the prover draws again from the stream's next words, in the same order. No other value of the proof is random. The provided source is `ZkStream`, a counter-mode Keccak stream, so that the Lean model draws the same words from the same seed:

```text
block b (b = 0, 1, ...):  state = [s_0, s_1, s_2, s_3, b, T, 0, ..., 0]   (25 lanes)
                          Keccak-f[1600](state); words 16 b .. 16 b + 15 are lanes 0 to 15 of the result
```

`s_0..s_3` are the 32-byte seed as four little-endian words, and the tag word `T` is the ASCII bytes of `"leanvmzk"` read as one little-endian word. A production caller draws the seed from the operating system (`cpu::os_zk_stream`, the default); tests and the vector hook pass it explicitly. The seed must be secret and used for one proof only.

### 3.3 The zk layout

The zk stack (`verifier::zk::zk_stack`, `ZkStack`) holds the plain stack's words and the key vector (section 4.4) in `2^m` words, 64 lanes of `2^kappa` words, `kappa = m - 6` (`INITIAL_FOLDING_FACTOR = 6`). Every lane is committed: there are no absent lanes.

- **Uniform lanes.** Lanes `UNIFORM_LANES = [0, 1, 2, 3, 51, 55, 59, 63]` hold uniform words. The opening runs in the clear (section 4.6), and these lanes, under the group claim's weight (section 4.7), mask its level-0 messages (section 3.7, "Why these lanes").
- **The plain blocks** are moved lane by lane around them (`ZkStack::lane_map`, `ZkStack::physical`). The blocks of a lane or more, and the key block, largest first, each take the lowest aligned run of free lanes; on a tie the plain block goes first. Then each lane of the smaller blocks (which the plain layout packs into lanes) takes the lowest free lane. A block keeps its alignment and its in-lane offsets, so a claim's point is unchanged and only its offset moves.
- **The key block** is one aligned run of a power of two lanes, at least one, from `keys_offset`: the key vector's words from there, zero to the end of the run.
- Every other lane is zero.

`m` is the least at least the plain stack's `stack_log` and `MIN_STACKED_LOG` with a zk query table at `(m, r)` (section 3.6) and a placement that fits; the key block, or a plain block of half the stack, can make it larger than the plain stack's. The prover lays the stack out from its placements and `shape.mu`, the verifier from its layout's `blocks` and `stack_log`; `the_prover_and_the_verifier_lay_out_one_zk_stack` checks that the two agree. TzEL's 2-input transfer: `m = 19` (39 plain lanes, one key lane).

Let `r` be the log inverse rate, `q_0` level 0's zk query count (`WHIR_QUERIES_ZK`, section 3.6), and

```text
npad = q_0 + 2,   s = e_(kappa + r) = K(2^(kappa + r))
```

`s` the first basis element past the level-0 domain `D_0 = {0, ..., 2^(kappa + r) - 1}` (a point is its index, read as a `K` element, as in the plain encoder).

### 3.4 Commit

1. Draw the uniform lanes' words: `UNIFORM_LANES` in order, each lane's `2^kappa` words in stack order. (The key vector, drawn before them, is laid in its block.)
2. Draw the paddings: for each lane `u = 0, ..., 63` in order, `npad` words `R_u[0..npad]`.
3. Draw the salts: for each leaf `x = 0, ..., 2^(kappa + r) - 1` in order, `SALT_WORDS = 4` words `salt_x[0..4]`.
4. Encode. Lane `u`'s codeword is the plain encoding of its words plus the padding's:

   ```text
   O[u, x] = Enc(f_u)[x] + M(x) * sum_(j < npad) R_u[j] X_j(x),     x in D_0
   M(X) = What_kappa(X + s) * What_1(X + s) * What_2(X + s)
   ```

   `X_j` the novel basis and `What_i` the normalized subspace polynomials (Annex D), each F_2-linear, so `What_i(x + s) = What_i(x) + What_i(s)`, nonzero on `D_0` (`x + s` lies outside the span of the first `i` basis elements). `M` has degree `2^kappa + 6`: its factor `Z(X) = What_1(X + s) What_2(X + s)`, of degree `6 = INITIAL_FOLDING_FACTOR`, is what makes the opening's level-0 check sound (section 3.6, Lemma U). The lane polynomial is `mpoly(f_u) + M(X) mpoly(R_u)`, a codeword of the code of dimension `2^kappa + 6 + npad` on `D_0`; its decoding is `f_u` plus `M` times the padding, unique since `deg M >= 2^kappa`, so the claims are unchanged. (`verifier::zk_padding_factor`.)
5. Hash the leaves and send the root as in a plain proof, each leaf salted. Leaf `x` is the `4 + 64` words

   ```text
   [salt_x[0..4]] [O[63, x], ..., O[0, x]]
   ```

   hashed as a plain leaf of that width (a plain leaf is its row behind the absent lanes' zeros, without the salt; the general rule puts the salt between the absent lanes' zeros and the row, and a zk stack has no absent lane). An opened level-0 row is sent as its `4 + 64` words, salt first; the verifier drops the salt before folding the row.
6. The OOD sample as in a plain proof, its answer the zk stack's multilinear (data, keys, uniform lanes and zeros) at `z_0`.

### 3.5 Open

Every claim and the batching are a plain proof's, on the zk stack. Level 0's six lane-fold rounds run on the unpadded lanes, as in a plain proof. Right after the last lane-fold challenge, before the next level's root, the prover sends the folded padding

```text
padfold = the paddings R_u (novel-basis polynomials of npad coefficients) folded by the level-0 challenges as the lanes are,
          P' = G + (alpha + beta X) F per round, lanes 2m (F) and 2m + 1 (G): npad + 6 scalars of E
```

At level 0's queries, the verifier folds each opened row as in a plain proof and adds, besides the high part's correction, `M(x) * padfold(x)`, `padfold` evaluated in the novel basis. Everything else is the plain opening. In zk mode every message is in the clear (section 4.6).

### 3.6 Soundness

Level 0's code is the padded code, of dimension `2^kappa + 6 + npad`, so level 0 is analysed at degree `2^kappa - 1 + 6 + npad + 6` in every level-0 term (lists, fold rounds, OOD, queries): the multiplier's `6` past `What_kappa` (`ZK_PADDING_DEGREE`), then the fold's six. `crates/verifier/tests/whir_table` derives `WHIR_QUERIES_ZK` with that degree at the fixed point `npad = q_0 + 2`, and pins the table to the derivation. The deeper levels keep their codes and counts. The zk stack commits all 64 lanes. At the least stack and rate 1/2 the padded code clears the target at no threshold, so the table has no entry there and the zk layout takes the next stack. The salts are prover-chosen words inside the leaf, so the Merkle commitment binds them and the rows as it binds a plain row; they do not enter the fold. Completeness: the honest folded oracle at `x` is `P(x) + M(x) padfold(x)`, by linearity of the fold, `M` being common to every lane.

**The level-0 check pins its parts.** After the lane fold the verifier holds, at each opened point `x`, the folded row `Q(x)`, and the prover's claim is that `Q = L + What_kappa H + M PF`, `L` the low part (committed as the next level), `H` the high part and `PF = padfold` (both sent). The check is sound only if `Q` determines the three:

> **Lemma U.** Let `L, H, PF` be polynomials over `E` with `deg L < 2^kappa`, `deg H <= f - 1`, `f = INITIAL_FOLDING_FACTOR = 6`, and let `M = W * Z` with `W = What_kappa(X + s) = What_kappa + c`, `c = What_kappa(s)`, `deg What_kappa = 2^kappa`, and `deg Z = f`, and suppose `deg PF + f < 2^kappa`. If `L + What_kappa H + M PF` vanishes on `D_0` then `L = H = PF = 0`.
>
> *Proof.* The sum has degree below `2^kappa + f + 2^kappa <= 2^(kappa + r) = |D_0|` (`r >= 1`), so it vanishes on `D_0` only if it is the zero polynomial. Suppose `PF != 0`. Rewrite the sum as `What_kappa (H + Z PF) = L + c Z PF`. Since `deg (Z PF) = f + deg PF >= f > deg H`, `H + Z PF != 0` and has degree `f + deg PF`, so the left side has degree `2^kappa + f + deg PF`. The right side has degree at most `max(2^kappa - 1, f + deg PF)`, smaller. Contradiction, so `PF = 0`. Then `What_kappa H = L` with `deg L < 2^kappa`, so `H = 0` and `L = 0`. ∎

The hypothesis holds in every admitted shape: `MIN_STACKED_LOG = 16` gives `kappa >= 10`, and `deg PF + f <= npad + 5 + 6 <= 291 < 1024` (`npad = q_0 + 2`, `q_0 <= 278`). Without it the degree count fails: a `PF` of degree `2^kappa - f` or more could make the sum vanish on `D_0` without being zero.

So for a fixed folded oracle the triple `(L, H, PF)` is unique, and the prover's choice of `(H, PF)` fixes `L`, hence the running claim. Before this fix `M` was `What_kappa(X + s)` alone (`Z = 1`, degree 0 < f): then `(L + c Delta, H + Delta, PF + Delta)` gives the same oracle for any `Delta` of degree below `f`, and the prover moved the claim at will (`dfac8660b2`'s `a_zk_opening_accepts_a_value_moved_between_its_parts`; the review of `3193114e28`). `a_zk_opening_refuses_a_value_moved_between_its_parts` checks that the move is refused for `Delta = X_0`, a random `Delta` of degree below `f` and one as long as `padfold`, in the zk stack's opening.

### 3.7 What level 0 hides

Fix the statement, the shape and the challenges. Write `x_1, ..., x_q` for level 0's distinct opened points (`q <= q_0 = npad - 2`), `(alpha_k, beta_k)` for the six lane-fold rounds' challenges, `gamma_k = alpha_k + beta_k X`, and `w_u(X) = prod_(k : bit k - 1 of u is 0) gamma_k` for lane `u`'s fold weight (`u` on the `F` side of round `k`), of degree `6 - popcount(u)`. After the rounds the folded lane is `P = sum_u w_u f_u = L + What_kappa H`, `L = P mod What_kappa` its low part (the next level's message), `H` its high part, and `padfold = sum_u w_u R_u`.

The opening runs in the clear (section 4.6), so it shows, at level 0: the six rounds' tables (24 `E` scalars), `L` and `H`, the group claim's value `mu` (section 4.7), the OOD answer `y_0`, the opened rows with their salts and paths, and `padfold`. Every later message of the opening is a function of `L` and the challenges, and the next level's root binds `L`. Every claim's value is public: the plain claims' values, which are nodes of the record, are moved onto the keys (section 4.6), and the row and mask claims' values are the verifier's own (section 4.5).

**The rank condition.** Every value shown is a `K`-linear function of the committed words and the paddings. Split those into the secret words `d` (the data and the keys) and the random ones `r` (the uniform lanes and the paddings), and write `A_d` and `A_r` for their maps to the shown values and `P_c` for the claims' map on `d`. The shown values hide `d` past the claims' values exactly when `A_d d` lies in the image of `A_r` whenever `P_c d = 0`, that is when `rank [[A_r, A_d], [0, P_c]] = rank A_r + rank P_c`. Lemma K' splits this into three parts, each closed at every `kappa` by a base case of fixed size. Write `T_N` for the space of `E`-polynomials of degree at most `N + 5` whose `X^(N + 5)` coefficient lies in `K beta_1 ... beta_6`, of `K`-dimension `2N + 11`: the folded lanes of lanes of `N` words are in `T_N`, as `w_0 = prod_k gamma_k` is the only weight of degree 6.

> **Lemma K'1 (rows and `padfold`).** Suppose that the `K`-span of `{w_u h : u < 64, deg h < 2}` is `T_2` (15 `K` words), and that no round's root `alpha_k / beta_k` lies in `K`. Then, given everything else the opening shows, the opened rows and `padfold` are uniform on the set cut out by the level-0 check at each opened point and by `padfold`'s top coefficient lying in `K prod beta`.
>
> *Proof.* The span hypothesis lifts to every `N >= 2`: `T_(N+1) = T_N + X T_N`, and the span at `N + 1` contains the span at `N` and `X` times it. The paddings appear only in the rows and `padfold`. Given target rows `rho_(u,i)` and a `padfold` `Phi` satisfying the conditions, let `I_u` interpolate `(rho_(u,i) - f_u(x_i)) / M(x_i)` at the `q` points (`M(x_i) != 0`, section 3.4) and `Z = prod (X - x_i)`. The check makes `Psi = Phi - sum_u w_u I_u` vanish at every `x_i`, so `Z | Psi`; `deg sum_u w_u I_u < npad + 5` as `q <= npad - 2`, so `Psi` has `Phi`'s top coefficient, and `Psi / Z` lies in `T_(npad - q)`. By the span, `Psi / Z = sum_u w_u S_u` with `deg S_u < npad - q`, and `R_u = I_u + Z S_u` gives the targets. Each target has as many preimages, so uniform paddings give uniform targets. ∎

> **Lemma K'2 (the folded lane).** If the `K`-span of `{w_u h : u in UNIFORM_LANES, deg h < 3}` is `T_3` (17 `K` words), the uniform lanes map onto every folded lane the layout admits, `T_(2^kappa)`, by the same lift, and the secret lanes' folded lane is one of them. So `P`, hence `L` and `H`, is uniform in `T_(2^kappa)` whatever the secret words.

> **Lemma K'3 (tables, `mu`, `y_0`).** On the kernel of the folded lane (`P = 0`, the claims' values zero), the 24 table scalars, `mu` and `y_0` are 52 `K` words. The claim after the last round is zero there, and it is an `E`-linear function of them, so they span at most 50. If the uniform lanes' kernel vectors reach 50, the secret words' kernel vectors show nothing more.

Lemmas K'1 to K'3 together give the rank condition: the shown values are the folded lane (K'2), then the tables, `mu` and `y_0` on its kernel (K'3), then the rows and `padfold` given those (K'1), the claims' values aside.

**Why these lanes.** The rank test at `kappa = 4` and 5 shows what the clear opening needs. Lane 0 must be uniform: it alone reaches the folded lane's top coefficient. So must its quad, lanes 0 to 3, the first two rounds' sides. Four more uniform lanes are needed, in four distinct quads, together setting bits 2 to 5, so that each of the last four rounds has a uniform lane on its `G` side. And the group claim must weight every uniform lane. A data-first layout (lane 0 data), or the two-commitment layout (four uniform lanes after the data), leaks 10 to 42 `K` words. Two late lanes leak at every size, and late lanes in one quad leak. A group claim on lanes 0 to 3 alone leaks 2 words when the data stays below lane 32. No bit permutation or XOR of the plain layout places more than 32 data lanes around such a set, hence the lane map (section 3.3).

**The checks.** `the_zk_stacks_base_cases_hold` checks K'1's and K'2's base cases (ranks 15 and 17) and that lanes `{0, 1, 2, 3, 63}` fall short of 17. Each base case fails only where a fixed minor vanishes, of size 15 or 17, whose entries are polynomials over `K` in the 24 `K`-coordinates of the fold challenges (uniform and independent: `alpha_k` and `beta_k` are sampled separately), column `(u, c)` of degree `6 - popcount(u)`, its fold weight's. The minor is a nonzero polynomial because it is nonzero at one point (any challenges that pass, e.g. the test's; the formal model's `zk-rank-witness.py`, on the unpublished zk-formal branch, gives a minimum-degree one), and its degree is at most the sum of its columns' degrees, so by Schwartz-Zippel over `K` the base cases fail with probability at most `38 / 2^64` and `45 / 2^64` (at most `90 / 2^64` and `102 / 2^64` with every entry at degree 6; `LeanVM.Zk.RankSZ.rank_lt_card_le` in the formal model, on the same branch, proves the bound given the witness). `the_zk_opening_hides_at_real_sizes` checks K'3 at `kappa = 10` and 12, with the batching by powers of one challenge and independently: the uniform lanes' kernel vectors of degree below 32 reach rank 50, their folded rank (75) equals all lanes', and every lane with the claims' values factored out reaches no more. `the_zk_opening_hides_proof_shaped_claims_at_real_sizes` does the same with claims shaped as a proof's (an `eq` on a block's lanes, random weights on the key lane) at three lane-mapped layouts. That vectors of fixed degree suffice makes the condition's size independent of `kappa`, but its entries involve the claims' weights at the low coefficients. K'3's check passes whenever `rank [F; S] = 125` for the 256 unit words' folded lanes `F` (76 `K` rows, rank at most 75: they lie in `T_32`) and shown values `S` (52 rows), since the rank on the kernel is `rank [F; S] - rank F` and is at most 50. The fold challenges are drawn after the weight, the group claim and the OOD point, so given those, a fixed `125 x 125` minor is a polynomial in the 24 fold coordinates of degree at most `76 * 6 + 8 * (0 + 2 + 4 + 6 + 8 + 10) = 696` (round `k`'s table is of degree `2k` in them; `mu` and `y_0` of degree 0), and K'3 fails with probability at most `696 / 2^64 < 2^-54` over the fold challenges, **provided** that minor is not identically zero at that weight, group claim and OOD point. That proviso is what remains assumed: it is a condition on the earlier challenges through the weight, whose degree in them (the batching powers, the claims' `eq` weights, the pulled-back key weights) is not bounded here; a passing attempt witnesses it only at its own weight. That the rank cannot exceed 50 is argued above, not formalized. The prover's predicate (section 4.9) makes K'1 to K'3 hold exactly on the transcripts it keeps.

**The root and the paths.** After the opened rows, an unopened leaf's lanes are still masked by the paddings only jointly, so the salts hide it: each unopened leaf's salt is 256 uniform bits independent of everything else the proof reveals, so in the random-permutation model the simulator sends a uniform root and uniform siblings, and a distinguisher making `Q` permutation queries tells them apart with probability at most about `Q N 2^-256` over the `N` leaves.

**The rank test** (`crates/stable_prover/pcs/src/whir_hiding.rs`) is the permanent check: every value level 0 reveals at once, the rows of every committed lane and `padfold` included, as a `K`-linear map of the secret words and of the uniform words and paddings, at random challenges; the leak is `rank [[A_r, A_d], [0, P_c]] - rank A_r - rank P_c` `K` words. `the_zk_opening_reveals_nothing_past_its_claims` finds no leak at every data lane count from 1 to 56 at `kappa = 4`, and at four counts at `kappa = 5`. `the_zk_opening_reveals_nothing_at_lane_mapped_layouts` finds none at eight layouts the lane map gives, with claims of random weight and claims shaped as a proof's, three and nine of them. `the_zk_opening_needs_each_part_of_its_layout` checks that each part of "Why these lanes" is needed. `the_hidden_stack_opening_hid_its_data` keeps the two-commitment design's hidden opening as the model's control.

### 3.8 Vectors

`leanvm-bench --prover stable fibonacci --n <N> --log-inv-rate <r> --zk-seed <64 hex digits> --proof-out <file>` writes the zk proof of the Fibonacci statement of `N` steps made from that seed. The same seed gives the same bytes at any thread count: the prover draws every word before its parallel work.

Any program: `leanvm-bench --prover stable --log-inv-rate <r> prove <source.py> [--replace NAME=VALUE] [--witness-file <file>] [--zk-seed <hex>] --out-dir <dir>` proves the statement of the source's `# public_input:` and `# witness` annotations (the test suite's, `crates/zkdsl_compiler/tests/suite/py_source.rs`), checks the proof, and writes `bytecode.bin`, `public_input.bin` and `proof.bin` as `formal/lean_vm/scripts/export-rust.sh` does.

## 4. Stages 2 and 3: the pads and the outer proof

Stages 2 and 3 implement (B') items 1 and 3 on top of stage 1. The plain protocol's messages are unchanged in number and order; a zk-mode proof announces the record's counts before the stack's root, commits the key vector in the stack, sends the hidden section's scalars padded, and ends with the auxiliary values, the outer proof, the group claim and the stack's one opening, in the clear. Plain proofs are bit-identical: none of this runs outside zk mode.

### 4.1 The transcript, in order

1. Setup: the announced shape, as in a plain proof.
2. The record's counts: three scalars, `hidden`, `aux` and `rows`, each a `K` element below `2^32` in the low word, the high word zero (section 4.3). They size the key block and so the zk stack, so they come before its root.
3. The stack's commitment (section 3.4): its root, then its OOD sample (a grind, `z_0`, the answer `y_0`). The stack holds the data and the key vector (section 3.3).
4. The hidden section (section 4.2), its bus grind the plain one.
5. The ring switch's map (its grind and challenges), where the plain walk draws it. The ring switch sends nothing.
6. The bus's bytecode check, recorded (section 4.3).
7. The auxiliary values, each under its key (section 4.3).
8. The outer proof (section 4.5): its grind and `tau`, `s_g`, `alpha`, the rounds, `a, b, c`, `gamma`.
9. The group claim (section 4.7): its point `p` and scalars `c_j`, the value `mu`, a grind of `BATCH_GRINDING_BITS`.
10. The batching challenge `lambda`, then the stack's opening, in the clear (section 4.6), its level-0 rows salted.

### 4.2 The hidden section and the pads

The hidden section runs from the bus's first message to the Keccak reduction's last bit slice: the bus GKR's roots, rounds and layer values and its leaf claims' column values; the bytecode share; the table sumcheck's rounds and column values; the Keccak reduction's claims, rounds, layer values and slices. Every `E` scalar the prover sends there is sent as `x + k_i`, `k_i` the `i`-th hidden key, `i` counting from zero in transcript order. A scalar's two limbs are XORed with the key's (addition in `E`). Grinding nonces are not scalars and are never padded; the transcript absorbs the sent bytes, so every challenge is a function of the sent values, as in a plain proof.

The ring switch sends nothing. The stack's opening hides nothing under keys: it runs in the clear, masked by the stack's layout (sections 3.7 and 4.6).

### 4.3 The record

The verifier's checks are generic over a trait `Value` (`crates/verifier/src/value.rs`). Over `E` they are the plain verifier's, unchanged. Over `Sym` (`crates/verifier/src/zk/record.rs`) they record instead of checking. A `Sym` is a public constant or a node of a linear graph over the key vector:

- reading the `i`-th hidden scalar, sent as `s`, makes the node `s + key(hidden i)`;
- a sum of two values, or a value times a public constant, makes a node `c + w_a a + w_b b` (or folds to a constant when both sides are);
- a product of two non-constant values makes an auxiliary value `z_j`, the node `key(aux j) + t_j` with `t_j` sent in step 7, and the row `a * b = z_j`;
- `require_nonzero(v)` of a non-constant `v` makes an auxiliary value `v^-1` and the row `v * v^-1 = 1`;
- `require_eq(l, r)` with a non-constant side makes the row `(l + r) * 1 = 0`;
- a check between two constants is checked on the spot, as in a plain proof.

The plain verifier's other checks (grinding, Merkle paths, the opening's queries) are on public values and are checked as in a plain proof. The rows are numbered in the order they are made. The counts `hidden`, `aux` and `rows` depend on the public shape alone, not on the witness or the challenges (`zk_proofs_of_two_witnesses_have_one_shape`), and the verifier refuses a proof whose announced counts differ from its walk's (`VerifierError::ZkShape`). The prover finds them before it commits the keys by the same walk over its proof so far followed by zeros (`verifier::zk::outer::dry_walk`). The same walk counts the stack opening's plain claims, also a function of the shape: the prover refuses a shape whose opening would batch more than `MAX_STACKED_CLAIMS` with the row, mask and group claims (`ProveError::TooManyClaims`) before it commits, as the verifier refuses its proof (`VerifierError::StackedClaims`).

### 4.4 The key vector

The key vector is a list of `E` entries:

```text
[u_1, v_1, w_1, u_2, v_2, w_2]   the dummy rows, w = u v
[g_c, g_00, g_01, ..., g_(l-1)0, g_(l-1)1]   the outer mask, 1 + 2l entries
[k_0, ..., k_(hidden - 1)]   the hidden scalars' keys
[k'_0, ..., k'_(aux - 1)]    the auxiliary values' keys
```

`l = max(1, ceil(log2(rows + 2)))`. Entry `e` is the key words `2e` (low limb) and `2e + 1` (high limb), word `j` at stack word `keys_offset + j` of the zk stack (section 3.3): the key vector is committed with the data, in one commitment, and opened by the stack's one opening (section 4.6). A linear claim `sum_e c_e entry_e` on the key vector is the claim with word weights `(c_e, c_e y)` on words `(2e, 2e + 1)` of the key block, `E = K + K y` (`zk::outer::entry_weight`).

### 4.5 The outer proof

The system is the record's rows followed by the two dummy rows `(u_1, v_1, w_1)` and `(u_2, v_2, w_2)`, `n = rows + 2` rows on the cube `{0,1}^l`, row `x = sum_i x_i 2^i`, the rows past `n` zero. Write `A(x), B(x), C(x)` for row `x`'s sides, evaluated at the keys, and `A~, B~, C~` their multilinear extensions. Every row holds (`A B = C`), so `F = A~ B~ + C~` vanishes on the cube. The outer proof is a sumcheck of `sum_x eq(tau, x) F(x) = 0` with Libra's mask (`crates/verifier/src/zk/spartan.rs`):

1. the prover grinds `grinding_bits(l)` bits and the verifier samples `tau` (`l` challenges);
2. the prover sends `s_g = sum_x eq(tau, x) g(x)`, `g(X) = g_c + sum_j (g_j0 + g_j1 X_j) X_j` the mask of section 4.4; then `alpha` is sampled;
3. `l` rounds of the eq-factored sumcheck of `F + alpha g` from the claim `alpha s_g`, variable 0 first: each round sends the coefficients 1 and 2 of its quadratic (the constant one is implied by the claim and `tau_i`), grinds `grinding_bits(3)` bits and samples `r_i`;
4. the prover sends `a = A~(r)`, `b = B~(r)`, `c = C~(r)`, and `gamma` is sampled.

The verifier derives `g(r) = (claim + a b + c) / alpha`. Two linear claims on the key vector remain:

- the row claim: `sum_x eq(r, x) (A(x) + gamma B(x) + gamma^2 C(x)) = a + gamma b + gamma^2 c`. Each side of a row is a constant or a node, and each node is a constant plus a combination of keys, so the claim pulls back to `sum_e c_e entry_e = a + gamma b + gamma^2 c + constant` (`Recorder::pull_back`), the dummy rows' entries weighted by their `eq(r, x)`;
- the mask claim: `[1, r_0, r_0^2, r_1, r_1^2, ...]` against the mask's entries is `g(r)`.

Both join the stack's opening (section 4.6).

### 4.6 The stack's opening in zk mode

**Why the opening is in the clear.** The keys are words of the stack, so the stack's opening is also the keys' opening, and it can only come after the outer proof, whose rows bind the keys. An opening that hid its own messages under keys, and carried its claim as a node into the record the outer proof proves, would be circular. So the one opening runs in the clear, and the stack's layout masks it (section 3.7).

**The claims.** After the outer proof and the group claim (section 4.7), the verifier samples `lambda`, and the opening batches, its powers in this order:

- the ring switch's claim;
- the point claims (the bus's leaf claims, the table sumcheck's column claims, the public input's two claims);
- the OOD claim;
- the row claim and the mask claim (section 4.5);
- the group claim, last.

At most `MAX_STACKED_CLAIMS` in all: `ZK_EXTRA_CLAIMS = 3` past the plain ones, which the prover counts before it commits (section 4.3). Their weights are on the zk stack's words, each plain claim's offset moved by the lane map (section 3.3).

**Every value is public.** A plain claim's value is a node of the record, `c + sum_i a_i k_i`: a public constant plus keys. It is moved onto the keys: its weight gains `a_i` at key `i`'s words, and its value becomes the public `c` (`Recorder::pull_back`). One pull-back covers every claim, the row claim's nodes included, each scaled by its power of `lambda`, after `lambda` is known (`zk::outer::opening_keys`, `entry_weight`). The row and mask claims' values are public, their weights on the key block. So the batched target is an `E` value, and the opening checks it as a plain one does (`verify_zk_opening`, `pcs::open_zk`). The record has no row for the opening.

**The opening** is stage 1's (sections 3.4 and 3.5) on the zk stack, every message in the clear: level 0's tables, `padfold`, the high part, every later level and the queries, with the salted rows. The prover builds level 0's batched weight densely (`2^m` `E` words, lanes interleaved) and runs its hiding check (`zk_checks::zk_opening_ok`, section 4.9) once level 0's rounds are done.

### 4.7 The group claim

Right after the outer proof, before the batching: the verifier samples a point `p` of `kappa = m - 6` variables and a scalar `c_j` for each uniform lane `u_j` (`UNIFORM_LANES`, in order); the prover sends

```text
mu = sum_j c_j lane_(u_j)(p),   lane_u(p) the multilinear of lane u's 2^kappa words at p
```

in the clear, then grinds `BATCH_GRINDING_BITS`, and `lambda` follows. Its weight at a stack point `(x_low, x_lane)` is `eq(p, x_low) sum_j c_j eq(x_lane, u_j)`, and it is batched last. It puts an independent uniform weight on every uniform lane, which the tables' masking needs (section 3.7, "Why these lanes"); its value is one more value the uniform lanes mask (Lemma K'3).

### 4.8 Soundness

The target is the plain protocol's: round by round, every verifier message's error is at most `2^-SECURITY_BITS = 2^-125` after its grind (`crates/verifier/src/transcript.rs`, `grinding_bits`; the PCS's terms are derived and pinned by `crates/verifier/tests/whir_table`). A zk-mode proof keeps every plain message and adds some. Below, `|E| = 2^128`, `L` the stack's level-0 Johnson list at its configured agreement (`ell(t_0, d)` in `whir_table/search.rs`), `m` its variables.

**Why the commitment binds to one polynomial before the bus.** A WHIR root binds the prover only to a list of at most `L` polynomials. Upstream's stack takes an OOD sample right after its root: by Lemma `lem:ood` (Annex B), distinct messages of the list take distinct values at `z_0` except with probability `C(L, 2) m / |E|`, which the search holds to `2^-125` after the 15-bit OOD grind. After `z_0` at most one message `g*` of the list matches the OOD answer, and every other member fails the OOD claim, which the opening batches with the others. So every later challenge faces `g*` alone: the plain bus grinds `bus_grinding_bits(mu)` for one polynomial, with no list factor. The keys are words of the stack, so `g*` fixes the data and the keys `k*` together, before the bus, and each hidden value is the fixed `x_i = sent_i - k*_i` from the moment it is sent.

**The 12 bits are not needed.** The spec branch (`zk:soundness`, on top of its ledger `sec:e2e-ledger`) grinds 12 more bits before the bus because its commitment takes no OOD sample. There, every challenge before the opening is a union over the list `L_0 <= 2^12`, and a second commitment squares the factor. With the OOD sample (this branch, and upstream's), every challenge between `z_0` and the opening faces the single `g*`, with its plain error. Stages 2 and 3 as first committed (`e7ef13baae`, `db3cd2cfa6`) took the spec's 12 bits over without this check. They are removed (section 4.10).

**Each claim is fixed before `lambda`.** Each claim the opening batches is a fixed linear functional of `g*` before `lambda` is drawn:

- the plain claims' weights come from challenges drawn before `lambda`;
- their nodes' coefficients `a_i` are fixed by the record, whose challenges are all drawn before `lambda`;
- the row and mask claims' weights come from `gamma` and the outer proof's point, drawn before `lambda`;
- the group claim's `p` and `c_j` are drawn before `mu` is sent, and `mu` before the grind and `lambda`.

Moving a node's key part onto the weight is the identity `<W, g> = c + <a, k>` iff `<W + a, g> = c`, applied before batching, so the batched claim is true iff each is, except with the batching error.

**Every term of a zk-mode proof**, per verifier message:

| message | error | grind |
| --- | --- | --- |
| the plain messages: the bus fingerprint and GKR, the table sumcheck, the Keccak reduction, the ring switch | the plain error on `g*`'s values | the plain grinds |
| the stack's OOD point `z_0` | `C(L, 2) m / |E|` at the padded degree | 15 bits (zk table at `(m, r)`) |
| the record | none: its rows hold at `(k*, aux)` exactly when the plain checks pass at the `x_i` (a product row fixes its auxiliary value, an inverse row requires a nonzero value, an equality row is the equality) | none |
| the outer proof's `tau` | `l / |E|`: `sum_x eq(tau, x) F(x)` is the multilinear extension of `F` on the cube, nonzero when a row fails | `grinding_bits(l)` (section 4.10) |
| `alpha` | `2 / |E|`: a false sum survives `F + alpha g` for one `alpha`, and `alpha = 0` | none |
| each of the `l` rounds | `3 / |E|` (the eq factor times a quadratic) | `grinding_bits(3) = 0` |
| `gamma` | `2 / |E|`: three side claims batched | none |
| the group claim's `p` and `c_j` | none: one more claim, true or false at any point | none |
| `lambda` | `(J + 1) L / |E|`, `J = 1 + points + 1 + 2 + 1 <= MAX_STACKED_CLAIMS` | 13 bits (zk table) |
| the opening's fold rounds, OOD points, queries and tail | as the zk table's search at `(m, r)` | the PCS's grinds |

Every entry is at most `2^-125`, and the protocol's round-by-round error is the largest entry, as in the plain protocol. The auxiliary values are sent before `tau`, so they are fixed before any outer challenge. The salts (section 3.4) are prover words inside the leaves and change no term. The zk query table's entry is read at the zk stack's `m`, which can exceed the plain stack's (section 3.3).

### 4.9 What a zk-mode proof hides

The target is honest-verifier zero knowledge of the public-coin protocol at the public shape, its hashes in the random-permutation model; the Fiat-Shamir proof is then simulated by programming the sponge's outputs at the challenges, as usual, and each grinding nonce is recomputed from the simulated transcript as the prover finds it. None of this is formalized.

**What a proof reveals.** In transcript order, with what masks it:

| sent | masked by |
| --- | --- |
| the announced shape, the record's counts | nothing: the public shape (`zk_proofs_of_two_witnesses_have_one_shape`) |
| the stack's root | the salts (Lemma M) |
| the stack's OOD answer `y_0` | the uniform lanes (Lemma K') |
| every hidden scalar: the bus, the bytecode share, the table sumcheck, the Keccak reduction | its key (Lemma P) |
| the auxiliary values | their keys (Lemma P) |
| the outer proof's `s_g`, `2l` round coefficients, `a, b, c` | the mask and the dummy rows (Lemma S) |
| the group claim's value `mu` | the uniform lanes (Lemma K') |
| the opening's level 0: tables, `L` and `H`, `padfold`, the rows | the uniform lanes and the paddings, given the claims' public values (Lemma K') |
| the opening's level-0 salts and paths | the salts (Lemma M) |
| the opening's later levels: roots, high parts, OOD answers, tables, the final lane, the tail sumcheck | functions of `L` and the challenges (Lemma K') |

Grinding nonces are a function of the transcript before them.

**The lemmas**, each a statement about one part, for fixed challenges unless it says otherwise:

- **Lemma P (pads).** A hidden scalar is sent as `x + k`, `k` a fresh uniform entry of the key vector used for no other scalar. If `k` appears nowhere else in the view, `x + k` is uniform and independent of `x` and of the rest of the view. (One seed per proof: two proofs from one seed share their keys.)
- **Lemma M (Merkle).** A level-0 leaf hashes its 256-bit uniform salt with its row. In the random-permutation model, the root and the siblings of the opened paths, with the unopened leaves' contents replaced by uniform salts and zero lanes, are distributed within `Q N 2^-256` of the real ones, `Q` the distinguisher's permutation queries, `N` the leaves.
- **Lemma S (outer proof, Libra).** The sent `s_g = g_c + sum_j tau_j (g_j0 + g_j1)`, round `i`'s coefficients 1 and 2, which contain `alpha g_i0` and `alpha g_i1` (`g_i0, g_i1` in no earlier message), and `a, b`, which contain `e_1 u_1 + e_2 u_2` and `e_1 v_1 + e_2 v_2` with `e_j = eq(r, dummy_j)`: the map from the mask and the dummy operands onto them is triangular, so they are uniform when `alpha != 0` and `e_1, e_2 != 0`. Given `a` and `b`, `u_2` and `v_2` are affine in the free `u_1` and `v_1`, and `c - (its public part) = k u_1 v_1 + l u_1 + m v_1 + n` with `k = e_1 (e_1 + e_2) / e_2`. When also `e_1 != e_2`, `k != 0` and this is `k (u_1 + m / k)(v_1 + l / k) + n'`: of the `|E|^2` pairs `(u_1, v_1)`, the value `n'` is hit `2|E| - 1` times and every other value `|E| - 1` times, so `c` is within `(|E| - 1) / |E|^2 < 1 / |E|` of uniform, within the `2 / |E|` counted below. The checks `alpha != 0`, `e_1, e_2 != 0` and `e_1 != e_2` fail with probability at most `4 / |E|`. The mask claim's value and the row claim's value are then the verifier's own functions of these.
- **Lemma K' (the opening)** (section 3.7). Given the claims' public values, the opening's view (`y_0`, `mu`, level 0's tables, `L`, `H`, `padfold`, the rows, and every later level, a function of `L`) is distributed independently of the secret words, data and keys, when Lemmas K'1 to K'3's conditions hold.

**The simulator**, given the statement and the shape:

1. samples every challenge uniformly (the honest verifier's), and the salts;
2. sends a uniform root over salted leaves whose opened rows it fixes in step 5 and whose unopened ones are salts and zeros (Lemma M), and a uniform `y_0`;
3. samples every hidden scalar and auxiliary value uniform;
4. samples the outer proof's `s_g`, round coefficients and `a, b` uniform and `c` as Lemma S says, and derives the row and mask claims' values as the verifier does; the plain claims' public values `c` follow from the sent values as the verifier's pull-back computes them; samples `mu` uniform;
5. picks any stack content whose claims take those public values, whose OOD answer is `y_0` and whose group claim's value is `mu`, with uniform lanes and paddings, and runs the honest opening on it.

**The hybrids**, from the real proof to the simulator's:

| hybrid | change | distance |
| --- | --- | --- |
| H1 | the root and paths from salts and zero unopened leaves (Lemma M) | `Q N 2^-256` |
| H2 | `y_0`, `mu` and the opening from a made-up stack with the same public claim values (Lemma K') | `epsilon_K'` |
| H3 | the outer proof's messages as step 4 (Lemma S) | `5 / |E|` |
| H4 | every hidden scalar and auxiliary value uniform: after H1 to H3 the keys appear nowhere else (Lemma P) | 0 |

H4 is the simulator's view. `epsilon_K'` is the probability over the challenges that a condition of Lemmas K'1 to K'3 fails: at most `6 / 2^64` for a root in `K`, `83 / 2^64` for the base cases, and K'3's, at most `696 / 2^64` over the fold challenges under the proviso of section 3.7 on the earlier challenges. **The target** is a statistical distance of at most `2^-100` per proof, which `epsilon_K'` does not meet: the masking rests on `K`-rank conditions, and a condition on how an `E` challenge sits relative to `K` fails with probability near `2^-64` times a degree. A Schwartz-Zippel bound over `E` does not apply, since the conditions are `K`-linear and not `E`-polynomial.

**The prover rejects bad challenges** (`crates/stable_prover/pcs/src/zk_checks.rs`, `lean_vm_core::zk::spartan_challenges_ok`). Every condition above is a predicate on public values only (challenges, the opening's batched weight, layout), and each has one function, which the prover runs and the tests call:

| predicate | lemma | function |
| --- | --- | --- |
| every round's root `alpha_k / beta_k` lies outside `K` (so no fold weight vanishes on a domain point, and `alpha_k != 0`) | K'1, K'3 | `zk_checks::fold_roots_outside_k` |
| every lane's words below coefficient 2 fold onto `T_2` (rank 15) | K'1 | in `zk_checks::zk_opening_ok` |
| the uniform lanes' words below coefficient 3 fold onto `T_3` (rank 17) | K'2 | in `zk_checks::zk_opening_ok` |
| (tables, `mu`, `y_0`) have rank `ZK_KERNEL_RANK = 50` on the uniform lanes' kernel vectors of degree below 32, under the opening's own weight | K'3 | in `zk_checks::zk_opening_ok` |
| `alpha != 0`, `eq(r, dummy_1)` and `eq(r, dummy_2)` nonzero and distinct | S | `spartan_challenges_ok` |

The opening runs `zk_checks::zk_opening_ok` once level 0's rounds are done; the outer proof runs Lemma S's after its sumcheck. A failure marks the transcript rejected (`ProverState::reject`); the attempt runs to its end and is discarded, and `cpu::prove_zk` proves again from the stream's next words, at most `MAX_ZK_ATTEMPTS = 8` times, then returns `ProveError::ZkChallengesRejected`. Each attempt fails with probability at most `(6 + 83 + 696) / 2^64 + 4 / |E| < 2^-53` plus the probability that section 3.7's proviso on the earlier challenges fails, which is not bounded here. A large `Pr[not G]` would cost only completeness (`ZkChallengesRejected` after eight failures) and, in the zero-knowledge bound, the restart factor `sum_(i<8) a^i` (`a = Pr[not G]`), at most 8 whatever `a`; it adds no leakage, since the simulator conditions on the same public event `G`. `Pr[not G] <= 2^-49` per attempt only tightens that factor from at most 8 to `1 + 2^-48`. The checks cost a few milliseconds per proof, mostly K'3's rank, and the verifier does not run them.

`a_rejected_attempt_is_proved_again_from_fresh_randomness` forces one failure, and checks that the second attempt gives a valid proof different from the first attempt's and that eight failures give the error. It forces it with a test-only hook, `zk_checks::force_rejections`, behind `stable_pcs`'s `test-hooks` feature; `verifier`'s `test-hooks` gates `verify_zk_point_opening`, which checks a zk stack's opening on its own. Only dev-dependencies turn these features on. A `compile_error!` outside debug builds cannot guard them, since `cargo test --release` builds them in release mode, so `test_hooks_reach_no_normal_build` checks the workspace's normal and build feature graph (`cargo tree -e normal,build,features`) for them instead; a shipped binary is built from that graph. `os_seeded_zk_proofs_verify_and_differ` checks that honest proofs pass at the first attempt; `the_hiding_checks_pass_at_random_challenges` and `the_spartan_check_fails_where_lemma_s_does` check the predicates.

**Soundness is unaffected.** The verifier and the proof format are unchanged, and a restart is only something any prover, honest or not, may always do: proving again from other randomness until it likes the challenges. Section 4.8's terms bound a cheating prover however many attempts it makes, within the grinding and query budget they count, so the honest prover's at most eight attempts change nothing.

**The simulator conditioned on the predicate.** Write `G` for the event that every predicate holds; it is a function of the public transcript. The honest prover's proof is distributed as a real proof conditioned on `G`: an attempt's randomness is fresh and independent of the discarded ones, and no random-oracle query repeats across attempts, since every challenge is drawn after the stack's root, which hashes the attempt's fresh 256-bit salts (a repeat has probability at most `Q^2 2^-256` over the queries). So each attempt's challenges are uniform and independent of the earlier attempts', and the proof kept is one uniform attempt conditioned on `G`. The simulator samples its challenges, as in step 1, and the rest as in steps 2 to 5, and starts again if `G` fails, at most eight times as the prover does. On `G`, Lemmas K' and S hold exactly, so hybrid H2 costs nothing and H3 costs only Lemma S's quadratic term. Conditioning both sides on the same public event keeps them equal up to the remaining terms:

```text
epsilon_ZK <= Q N 2^-256       (Lemma M: the root and paths, Q permutation queries, N leaves)
            + 2 / |E|          (Lemma S: c, a bilinear form in the two free dummy operands)
            + 8 Q^2 2^-256     (a random-oracle query repeated across the at most eight attempts)
           ~= 2^-127
```

with `epsilon_K'` gone, and the target of `2^-100` met. The Lemma S term is multiplied by the restart factor `sum_(i<8) a^i`, `a` the simulator's `Pr[not G]` (`ZkHybrids.hvzk` in the formal model on the unpublished zk-formal branch: the two loops need not stop at the same attempt), at most 8 whatever `a` and `1 + 2^-48` when `a <= 2^-49`: the target holds either way.

The tests that check the shape of this argument on real proofs: `zk_proofs_look_uniform_past_their_shape` (two witnesses of one public input, each from its own seed: no sent value repeats at its place, and the bits of the sent scalars and of the opened symbols are balanced, overall and bit by bit), `zk_proofs_of_two_witnesses_have_one_shape`, and `whir_hiding.rs` for the rank conditions of Lemma K' (section 3.7).

### 4.10 History

For the formal model, what changed between the versions of this series. Vectors made before a change no longer match after it. Section numbers below are this note's.

**Stages 2 and 3 as first committed** (`e7ef13baae`, with the salts of `db3cd2cfa6`), against stage 1 alone:

- Salted level-0 leaves (section 3.4, steps 3 and 5) changed stage 1's wire format and draw order (stage-1 vectors before `12f6a54644` no longer match).
- The bus ground 12 more bits (`LIST_GRINDING_BITS`), taken from the spec branch. Removed: with the OOD sample, every challenge faces one committed polynomial (section 4.8).
- The outer proof gained a grind of `grinding_bits(l)` bits before `tau`, `l = log_rows(rows + 2)` (two bits or fewer for `l <= 32`), its nonce between the auxiliary values and `tau`.

**After the review of `3193114e28`:**

- The padding multiplier became `M(X) = What_kappa(X + s) What_1(X + s) What_2(X + s)`, of degree `2^kappa + 6` (`ZK_PADDING_FACTORS = [1, 2]`), not `What_kappa(X + s)`. With the old one, `M = What_kappa + c` for a constant `c`, and a prover could move any `Delta` of degree at most 5 between the low part, the high part and `padfold` and open the commitment to any value (`a_zk_opening_refuses_a_value_moved_between_its_parts`). Lemma U (section 3.6) is the uniqueness argument, and `WHIR_QUERIES_ZK` was regenerated for level 0's degree `2^kappa + npad + 6 + ZK_PADDING_DEGREE` (level 0's counts rose by at most two).
- A zk-mode opening's level 0 is never its final level (`VerifierError::WhirShape`).
- The ring switch's target is computed by Horner in squarings (`ring_switch::ring_target`): the same value, so plain proofs are unchanged, but a recording walk makes 63 product rows there instead of 672.
- The default randomness is `cpu::os_zk_stream` (an OS seed).
- The honest prover became the loop of at most `MAX_ZK_ATTEMPTS = 8` attempts kept on the predicate `G` (section 4.9); the model's honest-prover distribution is the conditional one.

**One commitment** (this version), against the two-commitment design as it stood at `1505813f0c`. That design committed the key vector separately: a key commitment of 8 lanes (lanes 0 to 3 and 7 uniform, the keys from lane 4), with its own root, OOD sample, group claim on lanes 0 to 3 and opening in the clear, after the outer proof. The stack had its data first, a group of four uniform lanes after it and the lanes past them absent, and its opening hid level 0's tables, `padfold` and high part as hidden scalars, its claim a node of the record through every level, the terminal check one row. Its hiding argument was Lemmas L (the low part and the OOD answer, uniform through the group), R (the rows, through the paddings, `padfold` hidden) and K (the key opening, a rank condition with K1 to K3).

What changed, and why:

- **The key vector moved into the stack**, as a block of its own (section 3.3), so one commitment binds the data and the keys and one opening opens both. The key commitment, its OOD term, its group claim, its opening and its query terms are gone, and with them about `2^17` committed words and 2478 opened entries per TzEL transfer.
- **The opening runs in the clear**, after the outer proof: it opens the keys, so it can no longer hide its messages under them (section 4.6). The 113 hidden scalars of level 0 (in TzEL's transfer) and the opening's record row are gone, and `ZkOpening` with them.
- **The layout masks it**: 64 committed lanes, uniform lanes `[0, 1, 2, 3, 51, 55, 59, 63]`, the plain blocks moved around them by a lane map, and a group claim weighting every uniform lane. The rank test showed what the clear opening needs and that the two-commitment stack's layout leaks in the clear (section 3.7, "Why these lanes").
- **The counts come before the root**, since they size the key block; the plain claims' values are pulled back onto the keys so that every claim value is public (section 4.6); the draw order is section 3.2's.
- **The hiding argument** is Lemma K' (section 3.7), with `zk_checks::zk_opening_ok` in place of `stack_opening_ok` (with `low_part_onto` and `stack_ood_masked`) and `key_opening_ok`; K3's bound of 26 `K` words became K'3's 50 by the same argument.
- **Costs** (section 6): TzEL zk proofs 25 to 29% smaller, proving 5 to 20% faster, verifying 15 to 25% faster.

## 5. Formalization map

What each step of the argument would reuse in `formal/`:

| step | reuses |
| --- | --- |
| the zk mode's transcript and IV | `Statement/Verifier/Transcript.lean` (the sponge), `Statement/Keccak.lean` |
| the randomness `ZkStream` | `Statement/Keccak.lean`'s permutation, run as a counter-mode stream; in the security games, replaced by uniform coins (`Statement/Probability.lean`, `Coins`) |
| the padded encoding | `Statement/Prover/Ntt.lean` (the encoder), `Statement/Verifier/Whir.lean` (`novelEval`, `Subspace`) |
| `padfold` and the folds | `Statement/Prover/Whir.lean` (`mulXA`, `foldLanesA`), `Statement/Verifier/Whir.lean` (`foldRow`) |
| soundness of the padded level 0 | the WHIR soundness under `lean_vm/LeanVM/Protocol/Whir/Sound/` at the padded degree, and the OOD binding (`Protocol/EndToEnd/Front/OodBind.lean`) |
| hiding of the opening | new: Lemma K' (section 3.7): the base cases of K'1 and K'2 (a fixed minor's non-vanishing) and their lift in the degree, K'1's interpolation argument, K'3's rank on the kernel; and programming the permutation on high-entropy leaves (the random-permutation model of `Statement/Probability.lean`) |
| the draw order (3.2) | `ZkStream` words split in order: the key vector, the uniform lanes in `UNIFORM_LANES` order, the 64 lanes' paddings, the salts (`the_record_holds_at_the_documented_keys` reads the key vector at that place) |
| the pads (4.2) | new: one lemma, a padded value is uniform and independent of the value |
| the record (4.3) | the Lean verifier (`Statement/Verifier/*`) interpreted over a symbolic arithmetic: its checks over `E` hold at the opened values iff every recorded row holds at the keys (DHRR26, Lemma 4.3); the counts depend on the shape alone |
| the outer proof (4.5) | the sumcheck lemmas (`Protocol/TableSumcheck.lean`'s sumcheck soundness) for soundness; Libra's mask lemma for hiding (new, the mask's `1 + 2l` coefficients against `l + 2` revealed functionals) |
| the zk layout (3.3) and the group claim (4.7) | new: the lane map as a function of the block sizes and the key vector's length (`zk_stack`), and the group claim's row in Lemma K' |
| the pull-back of the claims (4.6) | the record's linear graph (`Recorder::pull_back`): a node's key part moved onto the weight, the identity `<W, g> = c + <a, k>` iff `<W + a, g> = c` |
| uniqueness of the padded level 0 (3.6) | new: Lemma U, a degree count |
| soundness (4.8) | the OOD separation lemma (`Protocol/EndToEnd/Front/OodBind.lean`) on the one stack, then the plain soundness proof on `g*` (data and keys); the sumcheck lemmas for the outer proof's `tau`, `alpha`, rounds and `gamma`; the batching lemma with the claims fixed before `lambda` |

## 6. Status

- Implemented: sections 3 and 4 in the stable prover and `crates/verifier`, behind the zk entry points. The experimental prover, the guest, the Lean verifier and the aggregation are unchanged and accept no zk proof.
- Tested (`crates/stable_prover/lean_vm_core/tests/verifiers/zk.rs`): zk proofs verify only in their mode; tampered proofs are refused; every sent scalar is bound; the proof is a function of the seed; two witnesses give one shape; the record holds at the keys read off the stream at their documented place and fails with one key changed; the uniformity statistics of section 4.9; an OS-seeded proof verifies; a rejected attempt is proved again. The PCS tests (`crates/stable_prover/pcs`): the forge of section 4.10 is refused; a zk stack's opening round-trips where the key block grows the stack; the rank tests of section 3.7. The prover and the verifier lay out one zk stack at random sizes (`lean_vm_core`'s `cpu::layout`), and a shape whose opening would pass `MAX_STACKED_CLAIMS` is refused before the commitment (`cpu`). The outer proof has a unit test of completeness and of a wrong row (`lean_vm_core::zk`), the recorder one of its rows and pull-back (`verifier::zk::record`). Plain proofs are bit-identical (`bench/tests/identical_proofs`).
- Not established: the hiding checks make Lemmas K' and S exact on the accepted transcripts (section 4.9), but that the predicates imply Lemma K' is argued in section 3.7, not formalized, and K'3's upper bound of 50 is argued for the opening's weight structure (the claims' weights on the data and key lanes, the group claim's on the uniform lanes); section 4.9's simulator is written at the level of lemmas and hybrids, not proved in full or formalized; the soundness accounting of section 4.8 is written out but not formalized.
- Costs: TzEL zk proofs, the two-commitment design against this one, measured on an M-series Mac mini, the two builds interleaved over two rounds of five repeats each (another job was running on the machine):

  | proof | rate | proof size (KiB) | prove (ms) | verify (ms) |
  | --- | --- | --- | --- | --- |
  | transfer, 2 inputs | 1/8 | 177.8 to 133.2 | 75 to 70 | 4.5 to 3.6 |
  | transfer, 2 inputs | 1/16 | 160.4 to 118.4 | 92 to 85 | 4.1 to 3.5 |
  | transfer, 1 input | 1/8 | 179.1 to 129.7 | 64 to 53 | 4.7 to 3.5 |
  | shield | 1/16 | 160.7 to 114.2 | 74 to 59 | 4.1 to 3.4 |

  Across the ten shapes measured, proofs are 25 to 29% smaller, proving is 5 to 20% faster and verifying is 15 to 25% faster. The key opening (2478 entries, `2^17` words), the 113 hidden scalars and the opening's record row are gone; the opened rows grow from 44 to 64 lanes. The in-guest verifier is estimated at about 74k cycles fewer per child: the key opening's WHIR, about 61k, and its `padfold` check, about 13k, against about 3k more in the main opening's group claim and lane remap. That is about 270k to 199k cycles at rate 1/8 and 236k to 180k at 1/16. The prover encodes 64 lanes instead of about 44 (zero lanes could be skipped) and builds level 0's batched weight densely (`2^m` `E` words).

## References

- [DHRR26] VEIL, the zero-knowledge compiler the spec branch `zk-stack/1-spec` follows (`doc/leanvm/refs.bib` there).
- [XZZPS19] Libra: masked sumcheck.
- [Set20] Spartan.
