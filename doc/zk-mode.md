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
| Ring switch | nothing: its map's challenges only | (its claim joins the opening) |
| Opening (WHIR) | level 0: six sumcheck rounds over the lane variables, two scalars each; level 1 on: roots, OOD answers, fold rounds; at each level the opened Merkle rows; the final polynomial and the tail sumcheck | level 0's opened rows are the codeword symbols of every lane at about `q_0` = 56 to 223 points: for each data lane, `q_0` `K`-linear functionals of its words. Every later message is a function of the folded lane `f^(1)`, itself a fixed linear function of the stack |

The public layout (`crates/verifier/src/layout.rs`) is a function of the shape alone, so it reveals the shape and nothing more.

Three kinds of leakage follow, and each needs its own remedy:

1. **The commitment and the opening** reveal linear functionals of the stack: the root (by confirmation), `q(z_0)`, level 0's round messages, the opened symbols, `f^(1)` and everything derived from it.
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

1. the key vector (section 4.4): for each of the two dummy rows, `u` then `v` (`w = u v` is not drawn), then the outer mask's `1 + 2l` coefficients, then one key per hidden scalar, then one per auxiliary value; every entry is three words (`verifier::zk::WORDS_PER_ENTRY`), the low limb first;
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

- **Uniform lanes.** Lanes `UNIFORM_LANES = [0, 1, 2, 3, 51, 55, 59, 63]` hold uniform words. The opening runs in the clear (section 4.6), and these lanes, under the group claim's weight (section 4.7), mask its level-0 messages (section 3.7).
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
   M(X) = What_kappa(X + s)
   ```

   `X_j` the novel basis and `What_kappa` the normalized subspace polynomial (Annex D), F_2-linear, so `What_kappa(x + s) = What_kappa(x) + What_kappa(s)`, nonzero on `D_0` (`x + s` lies outside the span of the first `kappa` basis elements), and in `K` there. `M` has degree `2^kappa`. The lane polynomial is `mpoly(f_u) + M(X) mpoly(R_u)`, a codeword of the code of dimension `2^kappa + npad` on `D_0`; its decoding is `f_u` plus `M` times the padding, unique since `deg M >= 2^kappa` (Lemma U, section 3.6), so the claims are unchanged. (`verifier::zk_padding_factor`, `pcs::whir::commit_padded`.)
5. Hash the leaves and send the root as in a plain proof, each leaf salted. Leaf `x` is the `4 + 64` words

   ```text
   [salt_x[0..4]] [O[63, x], ..., O[0, x]]
   ```

   hashed as a plain leaf of that width (a plain leaf is its row behind the absent lanes' zeros, without the salt; the general rule puts the salt between the absent lanes' zeros and the row, and a zk stack has no absent lane). An opened level-0 row is sent as its `4 + 64` words, salt first; the verifier drops the salt before folding the row.
6. The OOD sample as in a plain proof, its answer the zk stack's multilinear (data, keys, uniform lanes and zeros) at `z_0`.

### 3.5 Open

Every claim and the batching are a plain proof's, on the zk stack. Level 0's six sumcheck rounds over the lane variables run on the unpadded lanes, as in a plain proof: round `j` sends `h_j(0)` and the `X^2` coefficient and folds lanes `2m, 2m + 1` by `fc_j` (section 3.7). Right after the last round, before the next level's root, the prover sends the folded padding

```text
padfold = sum_u eq(fc, u) R_u     (npad scalars of E, the novel-basis coefficients)
```

the paddings folded by the level-0 challenges as the lanes are. At level 0's queries, the verifier folds each opened row (salt dropped) as in a plain proof and checks `fold_row(row)(x) - M(x) padfold(x) = Enc(f^(1))[x]`, `padfold` evaluated in the novel basis (`verify_whir`'s `zk` flag adds `M(x)` times the novel basis at `x` to the batch). Everything else is the plain opening. A zk-mode opening's level 0 is never its final level (`VerifierError::WhirShape`). In zk mode every message is in the clear (section 4.6).

### 3.6 Soundness

Level 0's code is the padded code, of dimension `2^kappa + npad`, so level 0 is analysed at the reduced rate `(2^kappa - 1 + npad) / n` in every level-0 term (lists, fold rounds, OOD, queries). `crates/verifier/tests/whir_table` (upstream's search, its `Code` given the padding) derives `WHIR_QUERIES_ZK` at the fixed point `npad = q_0 + ZK_PADDING_EXTRA`, `ZK_PADDING_EXTRA = 2`, and `whir_zk_query_table_matches_the_search` pins the table (its paddings, folds and rates) to the derivation. The deeper levels keep their codes and counts. At the least stack and rate 1/2 the padded code clears the target at no threshold, so the table has no entry there and the zk layout takes the next stack. Level 0's counts against the plain table (zk / plain, level 0 first):

| stack | rate 1/2 | 1/4 | 1/8 | 1/16 |
| --- | --- | --- | --- | --- |
| 16 | none / 223,56,30 | 121,45,27 / 112,45,27 | 77,37,24 / 75,37,24 | 57,32,22 / 56,32,22 |
| 17 | 272,56,31 / 223,56,31 | 116,45,28 / 112,45,28 | 76,37,25 / 75,37,25 | 57,32,22 / 56,32,22 |
| 20 | 228,56,32,22 / 223,56,32,22 | 112,45,28,20 | 75,38,25,18 | 56,32,23,17 |

The salts are prover-chosen words inside the leaf, so the Merkle commitment binds them and the rows as it binds a plain row; they do not enter the fold. Completeness: the honest folded row at `x` is `Enc(f^(1))[x] + M(x) padfold(x)`, by linearity of the fold, `M` being common to every lane.

**The level-0 check pins its parts.** After the fold the verifier holds, at each opened point `x`, the folded row `Q(x)`, and the prover's claim is that `Q = L + M PF`, `L` the folded message's encoding (committed as the next level) and `PF = padfold` (sent). The check is sound only if `Q` determines the two:

> **Lemma U.** Let `L, PF` be polynomials over `E` with `deg L < 2^kappa` and `deg PF < npad <= 2^kappa`, and `M = What_kappa(X + s)`, of degree `2^kappa`. If `L + M PF` vanishes on `D_0` then `L = PF = 0`.
>
> *Proof.* The sum has degree below `2^(kappa + 1) <= 2^(kappa + r) = |D_0|` (`r >= 1`), so it vanishes on `D_0` only if it is the zero polynomial, so `M PF = L`. If `PF != 0`, `deg (M PF) >= 2^kappa > deg L`, a contradiction; so `PF = 0`, then `L = 0`. ∎

The hypothesis holds in every admitted shape: `MIN_STACKED_LOG = 16` gives `kappa >= 10`, and `npad = q_0 + 2 <= 274 < 1024`. So for a fixed folded oracle the pair `(L, PF)` is unique, and the prover's `padfold` fixes `L`, hence the running claim. Plain WHIR sends no high part, so the factor `Z = What_1(X + s) What_2(X + s)` the `E[X]` lane fold needed (section 4.10) is gone. `a_zk_opening_refuses_a_value_moved_between_its_parts` checks that moving a value between `L` and `padfold` is refused, for `Delta = X_0`, a random `Delta` of degree below 6 and one as long as `padfold`, in the zk stack's opening.

### 3.7 What level 0 hides

Fix the statement, the shape and the challenges. Level 0 of plain WHIR runs six sumcheck rounds over the lane variables. Write `fc = (fc_0, ..., fc_5)` for their challenges and `e_u = eq(fc, u)` (in `E`, bit `j` of `u` read by `fc_j`) for lane `u`'s fold weight: round `j` folds lanes `2m, 2m + 1` into `(1 + fc_j) v_2m + fc_j v_(2m+1)` (`verifier::whir::fold_row`).

**What level 0 shows.** The opening runs in the clear (section 4.6), so it shows, at level 0: each round's `h_j(0)` and `X^2` coefficient (12 `E` scalars); the folded message `f^(1) = sum_u e_u f_u` (`2^kappa` `E` words), and through it everything after level 0 (the next root binds it, and every later message is a function of it and the challenges); the group claim's value `mu` (section 4.7); the OOD answer `y_0`; the opened rows at `q` distinct points (64 `K` words each, salted); and `padfold = sum_u e_u R_u` (`npad` `E` coefficients). The level-0 check at a query `x` is `fold_row(row)(x) - M(x) padfold(x) = Enc(f^(1))[x]`. The group claim's weight is `sum_j c_j eq(p_j, x_low) eq(x_lane, u_j)`, one point `p_j` per uniform lane. Every claim's value is public: the plain claims' values, which are nodes of the record, are moved onto the keys (section 4.6), and the row and mask claims' values are the verifier's own (section 4.5).

**The words.** The layout (section 3.3) is public, and fixes some committed words to zero: every lane neither uniform nor holding data or keys, the tail of the last data lane past the plain stack's words, and the key run past the key vector. The simulator commits the same zeros. Write `S` for the other non-uniform words (the data and the keys: the secret words), `U` for the uniform lanes' words, `R` for the paddings, `Phi : (S, U) -> f^(1)` for the fold, `P` for the public claims' map on `S` (the plain claims pulled back onto the keys, the row and the mask claims: none weights a uniform lane), and `T : (S, U) -> K^42` for the `K`-coordinates of the 12 table scalars, `mu` and `y_0`. Each is `K`-linear. The layout-fixed zeros are no variable: a word the layout fixes is the same for every secret, so it is left out of `S` and of every kernel below. (Counting them as secret makes `dim T(V) = 39` against `dim T(V_U) = 36` whenever at most 12 lanes hold data, so every small shape would fail K'3.)

The shown values hide `S` past the claims' values exactly when `rank [[A_r, A_d], [0, P]] = rank A_r + rank P`, `A_d` and `A_r` the shown values' maps on `S` and on `(U, R)`. Lemma K' splits this into three parts.

> **Lemma K'1 (rows and `padfold`).** If the 64 values `e_u` span `E` over `K` and `npad >= q`, then given everything else level 0 shows, the rows and `padfold` are uniform on the set cut out by the `q` level-0 checks.
>
> *Proof.* Given target rows `rho_(u,i)` and a `padfold` `Phi` meeting the checks, let `I_u` in `K[X]`, of degree below `q`, interpolate `(rho_(u,i) - Enc(f_u)(x_i)) / M(x_i)` (`M(x_i)` is a nonzero element of `K`, section 3.4). The checks make `Psi = Phi - sum_u e_u I_u` vanish at every `x_i`, so `Psi = Z S` with `Z = prod (X - x_i)` and `S` in `E[X]` of degree below `npad - q`. Since the `e_u` span `E` over `K`, `S = sum_u e_u S_u` with `S_u` in `K[X]` of the same degree bound, and `R_u = I_u + Z S_u` meets the targets. The map from the paddings onto the targets is `K`-linear and onto that set, so each target has as many preimages. ∎

> **Lemma K'2 (the folded message).** If the values `e_u`, `u` in `UNIFORM_LANES`, span `E` over `K`, then `f^(1)` is uniform in `E^(2^kappa)` whatever `S`.
>
> *Proof.* `f^(1)[c] = sum_u e_u f_u[c]`. At each position `c` the uniform lanes' words map onto `E`, and distinct positions use disjoint uniform words. ∎

K'2's hypothesis implies K'1's (the uniform lanes are among the 64), so one check serves both.

> **Lemma K'3 (tables, `mu`, `y_0`).** Let `V = ker Phi ∩ ker P` on the words of `S` and `U`, and `V_U = ker Phi` on the uniform lanes' words alone (`V_U ⊆ V`, as `P` weights no uniform lane). If `T(V) = T(V_U)`, then given `f^(1)` and the public claims' values, `T(S, U)` is uniform on a coset of `T(V_U)` that does not depend on `S`.
>
> *Proof.* Given `f^(1) = F`, `U` is uniform on `U_0 + V_U`, `U_0` any solution of `Phi(S, U_0) = F` (one exists by K'2), so `T(S, U)` is uniform on `T(S, U_0) + T(V_U)`. For another secret `S'` with the same public values, pick `U'_0` with `Phi(S', U'_0) = F`; then `(S' - S, U'_0 - U_0)` lies in `V`, so by the hypothesis its image lies in `T(V_U)`, and the two cosets coincide. ∎

Together: `f^(1)` (K'2), then the tables, `mu` and `y_0` given it (K'3), then the rows and `padfold` given those (K'1, the paddings entering nothing else), are distributed independently of `S` given the claims' public values; everything after level 0 is a function of `f^(1)` and the challenges.

**The bound 39.** On `ker Phi ∩ ker P` the claim after the last round is `<W', f^(1)> = 0`, and it is an `E`-linear function of the shown values and of the target `sum_i lambda_i v_i + lambda_ood y_0 + lambda_g mu`, whose claims' part vanishes on `ker P`; its coefficient on the last round's `h(0)` is one. So `T(V)` lies in the kernel of a surjection `K^42 -> E`, of dimension 39 (`SHOWN_ON_KERNEL`), and `T(V_U) ⊆ T(V) ⊆ ker`. When `dim T(V_U) = 39`, K'3 holds with no look at `S`.

**The predicates** (`crates/stable_prover/pcs/src/zk_checks.rs`, run once level 0's rounds are done; section 4.9 adds Lemma S's):

| predicate | lemma | function |
| --- | --- | --- |
| `rank_K {e_u : u in UNIFORM_LANES} = 3` | K'2, and K'1 | `uniform_lanes_span_e` |
| `dim T(V) = dim T(V_U)` | K'3 | `kernel_hides` |

Both run in `zk_checks::zk_opening_ok`. K'3's check is exact (no sketching, whose error would enter `epsilon_ZK`), on an explicit basis of `ker Phi` (`Kernel`): three uniform pivot lanes whose `e_p` span `E`, and per position `c` and other lane `v` the vector `unit(v, c) + sum_p a_(v,p) unit(p, c)`, `e_v = sum_p a_(v,p) e_p` over `K`. `ShownMap` gives `T` at a kernel vector from the batched weight, the group claim, the OOD point and `fc`.

1. *Fast path.* `dim T(V_U)` over the five non-pivot uniform lanes' kernel vectors, column by column, stopping once it reaches 39 (`KernelCheck::Full`): then K'3 holds by the bound. Every data-lane count of 13 or more takes this path at random challenges, so TzEL's shapes do, at the cost of a few hundred columns.
2. *Full check*, only when `dim T(V_U) < 39`. Project `T` past `T(V_U)` (`g`, `42 - dim T(V_U)` rows) and run over the kernel vectors of the words of `S` alone (layout-fixed zeros left out): K'3 holds exactly when `rank [P; g] = rank P` there. A column-echelon pass over `[P; g]` fails the moment a column's pivot lands in `g`'s rows (`KernelCheck::Larger`), and passes otherwise (`KernelCheck::Equal`). Its cost is `O(|S| (3J + 42)^2)` `K` products, `J` the public claims; section 6 gives its measured cost.

**Failure probabilities and completeness.** K'2's 3 x 3 minor of the `K`-coordinates of the `e_u` has degree at most 18 in the 18 `K`-coordinates of `fc`, so it fails with probability at most `18 / 2^64`, given a nonzero witness (`challenges_in_k_fail_the_span` checks that challenges in `K` fail it). K'3 has no a priori bound, and whether it can pass depends on the shape (the layout, the claims' supports): its failure is structural, not a matter of the challenges, wherever `dim T(V) > dim T(V_U)` holds identically. So completeness is checked over the shape space the lane map produces: `the_kernel_check_passes_at_every_layout_shape` runs K'3 at every data-lane count `d = 1..56`, at four key-block sizes, at `kappa = 10`, with claims shaped as a proof's (a point claim per block, sub-lane blocks, the ring switch's `Phi(eq)` on a block, a key part per claim, the row and mask claims), each failure naming its shape; and `count_zk_rejections` counts the rejections over random proofs (section 6). A large `Pr[not G]` would cost completeness and the restart factor, never leakage (section 4.9).

**What the lane set and the group shape decide.** With the exact predicate, the uniform lanes and the group claim's shape decide only whether K'3 passes (completeness) and its cost, never leakage: on the transcripts the prover keeps the lemmas hold exactly. The layout keeps `UNIFORM_LANES = [0, 1, 2, 3, 51, 55, 59, 63]` with one point per uniform lane, which passes at every shape tested; one shared point fails K'3 structurally when at most four lanes hold data (the rank model leaks 3 words there and the predicate refuses), so it would cost completeness there, not hiding.

**The root and the paths.** After the opened rows, an unopened leaf's lanes are still masked by the paddings only jointly, so the salts hide it: each unopened leaf's salt is 256 uniform bits independent of everything else the proof reveals, so in the random-permutation model the simulator sends a uniform root and uniform siblings, and a distinguisher making `Q` permutation queries tells them apart with probability at most about `Q N 2^-256` over the `N` leaves.

**The rank model** (`crates/stable_prover/pcs/src/whir_hiding.rs`) is the permanent check of the lemmas, computed apart from `zk_checks`: every value level 0 reveals at once (tables, the folded message, `mu`, `y_0`, the rows of every committed lane and `padfold`) as a `K`-linear map of the secret words and of the uniform words and paddings, the layout's zero words no variable, at random challenges; the leak is `rank [[A_r, A_d], [0, P]] - rank A_r - rank P` `K` words. `the_zk_opening_reveals_nothing_past_its_claims` finds no leak at every data-lane count from 1 to 56 at `kappa = 4` and at four counts at `kappa = 5`, with per-lane group points, and checks there that the predicate holds, its fast path exactly where `dim T(V_U) = 39`. `the_zk_opening_reveals_nothing_at_proof_shaped_claims` does the same with nine claims shaped as a proof's at five lane-mapped layouts. `the_controls_leak` checks what must leak: one shared group point with at most four data lanes (3 words, and the predicate refuses it), no group claim (12), lanes 0 to 3 as the only uniform lanes (18), three uniform lanes (33 or 39), and `npad = q - 1`, while `npad = q` leaks nothing.

**The simulator for level 0.** Given the statement, the shape and the claims' public values `v`: take any `S'` with `P S' = v` and the layout's zeros, sample fresh uniform lanes `U`, paddings `R` and salts, and run the honest commitment and opening on `(S', U)` at the challenges. On the event `G` that the predicates hold, Lemmas K'1 to K'3 make this view identically distributed to the real one (section 4.9).

### 3.8 Vectors

`leanvm-bench --prover stable fibonacci --n <N> --log-inv-rate <r> --zk-seed <64 hex digits> --proof-out <file>` writes the zk proof of the Fibonacci statement of `N` steps made from that seed. The same seed gives the same bytes at any thread count: the prover draws every word before its parallel work.

Any program: `leanvm-bench --prover stable --log-inv-rate <r> prove <source.py> [--replace NAME=VALUE] [--witness-file <file>] [--zk-seed <hex>] --out-dir <dir>` proves the statement of the source's `# public_input:` and `# witness` annotations (the test suite's, `crates/zkdsl_compiler/tests/suite/py_source.rs`), checks the proof, and writes `bytecode.bin`, `public_input.bin` and `proof.bin` as `formal/lean_vm/scripts/export-rust.sh` does.

## 4. Stages 2 and 3: the pads and the outer proof

Stages 2 and 3 implement (B') items 1 and 3 on top of stage 1. The plain protocol's messages are unchanged in number and order; a zk-mode proof announces the record's counts before the stack's root, commits the key vector in the stack, sends the hidden section's scalars padded, and ends with the auxiliary values, the outer proof, the group claim and the stack's one opening, in the clear. Plain proofs are bit-identical: none of this runs outside zk mode.

### 4.1 The transcript, in order

1. Setup: the announced shape, as in a plain proof.
2. The record's counts: three scalars, `hidden`, `aux` and `rows`, each an `E` element below `2^32` in the low word, the two upper words zero (section 4.3). They size the key block and so the zk stack, so they come before its root.
3. The stack's commitment (section 3.4): its root, then its OOD sample (`z_0`, the answer `y_0`). The stack holds the data and the key vector (section 3.3).
4. The hidden section (section 4.2).
5. The ring switch's map (its challenges), where the plain walk draws it. The ring switch sends nothing.
6. The bus's bytecode check, recorded (section 4.3).
7. The auxiliary values, each under its key (section 4.3).
8. The outer proof (section 4.5): `tau`, `s_g`, `alpha`, the rounds, `a, b, c`, `gamma`.
9. The group claim (section 4.7): its points `p_j`, its scalars `c_j`, the value `mu`.
10. The batching challenge `lambda`, then the stack's opening, in the clear (section 4.6), its level-0 rows salted.

At `|E| = 2^192` every error outside the PCS's queries is `N / |E|` with `N` far below `2^30`, so no message but the queries grinds (`QUERY_GRINDING_BITS = 17`, before each level's queries): upstream dropped the fold, OOD, bus and ring-switch grinds, and zk mode drops its own (the outer proof's grind before `tau`, the group claim's `BATCH_GRINDING_BITS`; section 4.8).

### 4.2 The hidden section and the pads

The hidden section runs from the bus's first message to the Keccak reduction's last bit slice: the bus GKR's roots, rounds and layer values and its leaf claims' column values; the bytecode share; the table sumcheck's rounds and column values; the Keccak reduction's claims, rounds, layer values and slices. Every `E` scalar the prover sends there is sent as `x + k_i`, `k_i` the `i`-th hidden key, `i` counting from zero in transcript order. A scalar's three limbs are XORed with the key's (addition in `E`). Grinding nonces are not scalars and are never padded; the transcript absorbs the sent bytes, so every challenge is a function of the sent values, as in a plain proof.

The ring switch sends nothing. The stack's opening hides nothing under keys: it runs in the clear, masked by the stack's layout (sections 3.7 and 4.6).

### 4.3 The record

The verifier's checks are generic over a trait `Value` (`crates/verifier/src/value.rs`). Over `E` they are the plain verifier's, unchanged. Over `Sym` (`crates/verifier/src/zk/record.rs`) they record instead of checking. A `Sym` is a public constant or a node of a linear graph over the key vector:

- reading the `i`-th hidden scalar, sent as `s`, makes the node `s + key(hidden i)`;
- a sum of two values, or a value times a public constant, makes a node `c + w_a a + w_b b` (or folds to a constant when both sides are);
- a product of two non-constant values makes an auxiliary value `z_j`, the node `key(aux j) + t_j` with `t_j` sent in step 7, and the row `a * b = z_j`;
- `require_nonzero(v)` of a non-constant `v` makes an auxiliary value `v^-1` and the row `v * v^-1 = 1`;
- `require_eq(l, r)` with a non-constant side makes the row `(l + r) * 1 = 0`;
- a check between two constants is checked on the spot, as in a plain proof.

The plain verifier's other checks (the query grinds, Merkle paths, the opening's queries) are on public values and are checked as in a plain proof. The rows are numbered in the order they are made. The counts `hidden`, `aux` and `rows` depend on the public shape alone, not on the witness or the challenges (`zk_proofs_of_two_witnesses_have_one_shape`), and the verifier refuses a proof whose announced counts differ from its walk's (`VerifierError::ZkShape`). The prover finds them before it commits the keys by the same walk over its proof so far followed by zeros (`verifier::zk::outer::dry_walk`). The same walk counts the stack opening's plain claims, also a function of the shape: the prover refuses a shape whose opening would batch more than `MAX_STACKED_CLAIMS` with the row, mask and group claims (`ProveError::TooManyClaims`) before it commits, as the verifier refuses its proof (`VerifierError::StackedClaims`).

### 4.4 The key vector

The key vector is a list of `E` entries:

```text
[u_1, v_1, w_1, u_2, v_2, w_2]   the dummy rows, w = u v
[g_c, g_00, g_01, ..., g_(l-1)0, g_(l-1)1]   the outer mask, 1 + 2l entries
[k_0, ..., k_(hidden - 1)]   the hidden scalars' keys
[k'_0, ..., k'_(aux - 1)]    the auxiliary values' keys
```

`l = max(1, ceil(log2(rows + 2)))`. Entry `e` is the key words `3e` (low limb), `3e + 1` and `3e + 2`, word `j` at stack word `keys_offset + j` of the zk stack (section 3.3): the key vector is committed with the data, in one commitment, and opened by the stack's one opening (section 4.6). A linear claim `sum_e c_e entry_e` on the key vector is the claim with word weights `(c_e, c_e y, c_e y^2)` on words `(3e, 3e + 1, 3e + 2)` of the key block, `E = K + K y + K y^2`, `y^3 = y + 1` (`zk::outer::entry_weight`).

### 4.5 The outer proof

The system is the record's rows followed by the two dummy rows `(u_1, v_1, w_1)` and `(u_2, v_2, w_2)`, `n = rows + 2` rows on the cube `{0,1}^l`, row `x = sum_i x_i 2^i`, the rows past `n` zero. Write `A(x), B(x), C(x)` for row `x`'s sides, evaluated at the keys, and `A~, B~, C~` their multilinear extensions. Every row holds (`A B = C`), so `F = A~ B~ + C~` vanishes on the cube. The outer proof is a sumcheck of `sum_x eq(tau, x) F(x) = 0` with Libra's mask (`crates/verifier/src/zk/spartan.rs`):

1. the verifier samples `tau` (`l` challenges);
2. the prover sends `s_g = sum_x eq(tau, x) g(x)`, `g(X) = g_c + sum_j (g_j0 + g_j1 X_j) X_j` the mask of section 4.4; then `alpha` is sampled;
3. `l` rounds of the eq-factored sumcheck of `F + alpha g` from the claim `alpha s_g`, variable 0 first: each round sends the coefficients 1 and 2 of its quadratic (the constant one is implied by the claim and `tau_i`), and the verifier samples `r_i`;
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

**The opening** is stage 1's (sections 3.4 and 3.5) on the zk stack, every message in the clear: level 0's tables, `padfold`, every later level and the queries, with the salted rows. The prover builds level 0's batched weight densely (`2^m` `E` words, lanes interleaved) and runs its hiding check (`zk_checks::zk_opening_ok`, section 4.9) once level 0's rounds are done.

### 4.7 The group claim

Right after the outer proof, before the batching: the verifier samples a point `p_j` of `kappa = m - 6` variables for each uniform lane `u_j` (`UNIFORM_LANES`, in order), then a scalar `c_j` for each; the prover sends

```text
mu = sum_j c_j lane_(u_j)(p_j),   lane_u(p) the multilinear of lane u's 2^kappa words at p
```

in the clear, and `lambda` follows. Its weight at a stack point `(x_low, x_lane)` is `sum_j c_j eq(p_j, x_low) eq(x_lane, u_j)`, and it is batched last. It puts an independent weight on every uniform lane; its value is one more value the uniform lanes mask (Lemma K'3). The points are per lane because one shared point makes K'3 fail structurally when at most four lanes hold data (section 3.7): a matter of completeness, not of hiding.

### 4.8 Soundness

The target is the plain protocol's: round by round, every verifier message's error is at most `2^-SECURITY_BITS = 2^-128` (`crates/verifier/src/transcript.rs`; the PCS's terms are derived and pinned by `crates/verifier/tests/whir_table`). A zk-mode proof keeps every plain message and adds some. Below, `|E| = 2^192`, `L` the stack's level-0 Johnson list at its configured agreement (`ell(t_0, d)` in `whir_table/search.rs`), `m` its variables.

**Why the commitment binds to one polynomial before the bus.** A WHIR root binds the prover only to a list of at most `L` polynomials. Upstream's stack takes an OOD sample right after its root: by Lemma `lem:ood` (Annex B), distinct messages of the list take distinct values at `z_0` except with probability `C(L, 2) m / |E|`, far below `2^-128` with no grind. After `z_0` at most one message `g*` of the list matches the OOD answer, and every other member fails the OOD claim, which the opening batches with the others. So every later challenge faces `g*` alone: the plain bus's errors are for one polynomial, with no list factor. The keys are words of the stack, so `g*` fixes the data and the keys `k*` together, before the bus, and each hidden value is the fixed `x_i = sent_i - k*_i` from the moment it is sent.

**The 12 bits are not needed.** The spec branch (`zk:soundness`, on top of its ledger `sec:e2e-ledger`) grinds 12 more bits before the bus because its commitment takes no OOD sample. There, every challenge before the opening is a union over the list `L_0 <= 2^12`, and a second commitment squares the factor. With the OOD sample (this branch, and upstream's), every challenge between `z_0` and the opening faces the single `g*`, with its plain error. Stages 2 and 3 as first committed (`e7ef13baae`, `db3cd2cfa6`) took the spec's 12 bits over without this check. They were removed (section 4.10).

**Each claim is fixed before `lambda`.** Each claim the opening batches is a fixed linear functional of `g*` before `lambda` is drawn:

- the plain claims' weights come from challenges drawn before `lambda`;
- their nodes' coefficients `a_i` are fixed by the record, whose challenges are all drawn before `lambda`;
- the row and mask claims' weights come from `gamma` and the outer proof's point, drawn before `lambda`;
- the group claim's `p_j` and `c_j` are drawn before `mu` is sent, and `mu` before `lambda`.

Moving a node's key part onto the weight is the identity `<W, g> = c + <a, k>` iff `<W + a, g> = c`, applied before batching, so the batched claim is true iff each is, except with the batching error.

**Every term of a zk-mode proof**, per verifier message:

| message | error | grind |
| --- | --- | --- |
| the plain messages: the bus fingerprint and GKR, the table sumcheck, the Keccak reduction, the ring switch | the plain error on `g*`'s values | none (upstream's) |
| the stack's OOD point `z_0` | `C(L, 2) m / |E|` at the padded rate | none |
| the record | none: its rows hold at `(k*, aux)` exactly when the plain checks pass at the `x_i` (a product row fixes its auxiliary value, an inverse row requires a nonzero value, an equality row is the equality) | none |
| the outer proof's `tau` | `l / |E|`: `sum_x eq(tau, x) F(x)` is the multilinear extension of `F` on the cube, nonzero when a row fails | none |
| `alpha` | `2 / |E|`: a false sum survives `F + alpha g` for one `alpha`, and `alpha = 0` | none |
| each of the `l` rounds | `3 / |E|` (the eq factor times a quadratic) | none |
| `gamma` | `2 / |E|`: three side claims batched | none |
| the group claim's `p_j` and `c_j` | none: one more claim, true or false at any point | none |
| `lambda` | `(J + 1) L / |E|`, `J = 1 + points + 1 + 2 + 1 <= MAX_STACKED_CLAIMS = 512` | none |
| the opening's fold rounds, OOD points, queries and tail | as the zk table's search at `(m, r)` | `QUERY_GRINDING_BITS` before the queries |

With `l <= 32`, `J <= 512` and `L`, `m` far below `2^30`, every `N / |E|` entry is below `2^-160`, and every entry is at most `2^-128`; the protocol's round-by-round error is the largest entry, as in the plain protocol. The auxiliary values are sent before `tau`, so they are fixed before any outer challenge. The salts (section 3.4) are prover words inside the leaves and change no term. The zk query table's entry is read at the zk stack's `m`, which can exceed the plain stack's (section 3.3).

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
| the opening's level 0: tables, the folded message `f^(1)`, `padfold`, the rows | the uniform lanes and the paddings, given the claims' public values (Lemma K') |
| the opening's level-0 salts and paths | the salts (Lemma M) |
| the opening's later levels: roots, OOD answers, tables, the final message, the tail sumcheck | functions of `f^(1)` and the challenges (Lemma K') |

The query grinds' nonces are a function of the transcript before them.

**The lemmas**, each a statement about one part, for fixed challenges unless it says otherwise:

- **Lemma P (pads).** A hidden scalar is sent as `x + k`, `k` a fresh uniform entry of the key vector used for no other scalar. If `k` appears nowhere else in the view, `x + k` is uniform and independent of `x` and of the rest of the view. (One seed per proof: two proofs from one seed share their keys.)
- **Lemma M (Merkle).** A level-0 leaf hashes its 256-bit uniform salt with its row. In the random-permutation model, the root and the siblings of the opened paths, with the unopened leaves' contents replaced by uniform salts and zero lanes, are distributed within `Q N 2^-256` of the real ones, `Q` the distinguisher's permutation queries, `N` the leaves.
- **Lemma S (outer proof, Libra).** The sent `s_g = g_c + sum_j tau_j (g_j0 + g_j1)`, round `i`'s coefficients 1 and 2, which contain `alpha g_i0` and `alpha g_i1` (`g_i0, g_i1` in no earlier message), and `a, b`, which contain `e_1 u_1 + e_2 u_2` and `e_1 v_1 + e_2 v_2` with `e_j = eq(r, dummy_j)`: the map from the mask and the dummy operands onto them is triangular, so they are uniform when `alpha != 0` and `e_1, e_2 != 0`. Given `a` and `b`, `u_2` and `v_2` are affine in the free `u_1` and `v_1`, and `c - (its public part) = k u_1 v_1 + l u_1 + m v_1 + n` with `k = e_1 (e_1 + e_2) / e_2`. When also `e_1 != e_2`, `k != 0` and this is `k (u_1 + m / k)(v_1 + l / k) + n'`: of the `|E|^2` pairs `(u_1, v_1)`, the value `n'` is hit `2|E| - 1` times and every other value `|E| - 1` times, so `c` is within `(|E| - 1) / |E|^2 < 1 / |E|` of uniform, within the `2 / |E|` counted below. The checks `alpha != 0`, `e_1, e_2 != 0` and `e_1 != e_2` fail with probability at most `4 / |E|`. The mask claim's value and the row claim's value are then the verifier's own functions of these.
- **Lemma K' (the opening)** (section 3.7). Given the claims' public values, the opening's view (`y_0`, `mu`, level 0's tables, `f^(1)`, `padfold`, the rows, and every later level, a function of `f^(1)`) is distributed independently of the secret words, data and keys, when Lemmas K'2 (which gives K'1) and K'3's conditions hold.

**The simulator**, given the statement and the shape:

1. samples every challenge uniformly (the honest verifier's);
2. samples every hidden scalar and auxiliary value uniform;
3. samples the outer proof's `s_g`, round coefficients and `a, b` uniform and `c` as Lemma S says, and derives the row and mask claims' values as the verifier does; the plain claims' public values `v` follow from the sent values as the verifier's pull-back computes them;
4. takes any secret words `S'` with `P S' = v` and the layout's zeros (section 3.7, "The words"), samples fresh uniform lanes `U`, paddings `R` and salts, and runs the honest commitment and opening on `(S', U)` at the challenges of step 1. It does not sample `y_0` or `mu`: they come out of this honest run, as the root and the paths do.

**The hybrids**, from the real proof to the simulator's:

| hybrid | change | distance |
| --- | --- | --- |
| H1 | the root and paths from salts and zero unopened leaves (Lemma M) | `Q N 2^-256` |
| H2 | the real `(S, U, R)` and salts replaced by `(S', U', R')` and fresh salts: `y_0`, `mu` and the opening from the honest run on `S'` (Lemma K') | `epsilon_K'` |
| H3 | the outer proof's messages as step 3 (Lemma S) | `5 / |E|` |
| H4 | every hidden scalar and auxiliary value uniform: after H1 to H3 the keys appear nowhere else (Lemma P) | 0 |

H4 is the simulator's view. `epsilon_K'` is the probability over the challenges that a condition of Lemmas K'2 and K'3 fails: at most `18 / 2^64` for K'2, and for K'3 no a priori bound (its failure is structural where it fails, section 3.7). **The target** is a statistical distance of at most `2^-100` per proof, which `epsilon_K'` does not meet: the masking rests on `K`-rank conditions, and a condition on how an `E` challenge sits relative to `K` fails with probability near `2^-64` times a degree. A Schwartz-Zippel bound over `E` does not apply, since the conditions are `K`-linear and not `E`-polynomial.

**The prover rejects bad challenges** (`crates/stable_prover/pcs/src/zk_checks.rs`, `lean_vm_core::zk::spartan_challenges_ok`). Every condition above is a predicate on public values only (challenges, the opening's batched weight, layout), and each has one function, which the prover runs and the tests call:

| predicate | lemma | function |
| --- | --- | --- |
| `rank_K {e_u : u in UNIFORM_LANES} = 3` | K'2, and K'1 | `zk_checks::uniform_lanes_span_e` |
| `dim T(V) = dim T(V_U)` (fast path at 39, section 3.7) | K'3 | `zk_checks::kernel_hides` |
| `alpha != 0`, `eq(r, dummy_1)` and `eq(r, dummy_2)` nonzero and distinct | S | `spartan_challenges_ok` |

The opening runs `zk_checks::zk_opening_ok` once level 0's rounds are done; the outer proof runs Lemma S's after its sumcheck. A failure marks the transcript rejected (`ProverState::reject`); the attempt runs to its end and is discarded, and `cpu::prove_zk` proves again from the stream's next words, at most `MAX_ZK_ATTEMPTS = 8` times, then returns `ProveError::ZkChallengesRejected`. Each attempt fails with probability at most `18 / 2^64 + 4 / |E|` plus K'3's, which is not bounded a priori; section 6 gives the measured rate. The opening's check also refuses `lambda_g = 0` (probability `1 / |E|`), at which `mu` would drop out of `T` and K'3 would not be exact; the verifier refuses `alpha = 0`, which the prover never sends (Lemma S's check). A large `Pr[not G]` would cost only completeness (`ZkChallengesRejected` after eight failures) and, in the zero-knowledge bound, the restart factor `sum_(i<8) a^i` (`a = Pr[not G]`), at most 8 whatever `a`; it adds no leakage, since the simulator conditions on the same public event `G`. A small `Pr[not G]` only tightens that factor from at most 8 towards 1. The checks' cost is K'3's (section 6), and the verifier does not run them.

`a_rejected_attempt_is_proved_again_from_fresh_randomness` forces one failure, and checks that the second attempt gives a valid proof different from the first attempt's and that eight failures give the error. It forces it with a test-only hook, `zk_checks::force_rejections`, behind `stable_pcs`'s `test-hooks` feature; `verifier`'s `test-hooks` gates `verify_zk_point_opening`, which checks a zk stack's opening on its own. Only dev-dependencies turn these features on. A `compile_error!` outside debug builds cannot guard them, since `cargo test --release` builds them in release mode, so `test_hooks_reach_no_normal_build` checks the workspace's normal and build feature graph (`cargo tree -e normal,build,features`) for them instead; a shipped binary is built from that graph. `os_seeded_zk_proofs_verify_and_differ` and `the_hiding_checks_pass_on_varied_proofs` check that honest proofs pass at the first attempt; `kernel_vectors_fold_to_zero`, `challenges_in_k_fail_the_span`, `the_kernel_check_passes_at_every_layout_shape` and `the_spartan_check_fails_where_lemma_s_does` check the predicates.

**Soundness is unaffected.** The verifier and the proof format are unchanged, and a restart is only something any prover, honest or not, may always do: proving again from other randomness until it likes the challenges. Section 4.8's terms bound a cheating prover however many attempts it makes, within the query budget they count, so the honest prover's at most eight attempts change nothing.

**The simulator conditioned on the predicate.** Write `G` for the event that every predicate holds; it is a function of the public transcript. The honest prover's proof is distributed as a real proof conditioned on `G`: an attempt's randomness is fresh and independent of the discarded ones, and no random-oracle query repeats across attempts, since every challenge is drawn after the stack's root, which hashes the attempt's fresh 256-bit salts (a repeat has probability at most `Q^2 2^-256` over the queries). So each attempt's challenges are uniform and independent of the earlier attempts', and the proof kept is one uniform attempt conditioned on `G`. The simulator samples its challenges, as in step 1, and the rest as in steps 2 to 4, and starts again if `G` fails, at most eight times as the prover does. On `G`, Lemmas K' and S hold exactly, so hybrid H2 costs nothing and H3 costs only Lemma S's quadratic term. Conditioning both sides on the same public event keeps them equal up to the remaining terms:

```text
epsilon_ZK <= Q N 2^-256       (Lemma M: the root and paths, Q permutation queries, N leaves)
            + 2 / |E|          (Lemma S: c, a bilinear form in the two free dummy operands; 2^-191)
            + 8 Q^2 2^-256     (a random-oracle query repeated across the at most eight attempts)
           <= 2^-128           (for Q <= 2^62)
```

with `epsilon_K'` gone, and the target of `2^-100` met. The Lemma S term is multiplied by the restart factor `sum_(i<8) a^i`, `a` the simulator's `Pr[not G]` (`ZkHybrids.hvzk` in the formal model on the unpublished zk-formal branch: the two loops need not stop at the same attempt), at most 8 whatever `a`: the target holds either way.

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

**One commitment** (the version before the F192 port, at F128), against the two-commitment design as it stood at `1505813f0c`. That design committed the key vector separately: a key commitment of 8 lanes (lanes 0 to 3 and 7 uniform, the keys from lane 4), with its own root, OOD sample, group claim on lanes 0 to 3 and opening in the clear, after the outer proof. The stack had its data first, a group of four uniform lanes after it and the lanes past them absent, and its opening hid level 0's tables, `padfold` and high part as hidden scalars, its claim a node of the record through every level, the terminal check one row. Its hiding argument was Lemmas L (the low part and the OOD answer, uniform through the group), R (the rows, through the paddings, `padfold` hidden) and K (the key opening, a rank condition with K1 to K3).

What changed, and why:

- **The key vector moved into the stack**, as a block of its own (section 3.3), so one commitment binds the data and the keys and one opening opens both. The key commitment, its OOD term, its group claim, its opening and its query terms are gone, and with them about `2^17` committed words and 2478 opened entries per TzEL transfer.
- **The opening runs in the clear**, after the outer proof: it opens the keys, so it can no longer hide its messages under them (section 4.6). The 113 hidden scalars of level 0 (in TzEL's transfer) and the opening's record row are gone, and `ZkOpening` with them.
- **The layout masks it**: 64 committed lanes, uniform lanes `[0, 1, 2, 3, 51, 55, 59, 63]`, the plain blocks moved around them by a lane map, and a group claim weighting every uniform lane. The rank test showed what the clear opening needs and that the two-commitment stack's layout leaks in the clear (then section 3.7's "Why these lanes").
- **The counts come before the root**, since they size the key block; the plain claims' values are pulled back onto the keys so that every claim value is public (section 4.6); the draw order is section 3.2's.
- **The hiding argument** was a first Lemma K' (on the `E[X]` lane fold, replaced at F192), with `zk_checks::zk_opening_ok` in place of `stack_opening_ok` (with `low_part_onto` and `stack_ood_masked`) and `key_opening_ok`; K3's bound of 26 `K` words became K'3's 50 by the same argument.
- **Costs** (section 6): TzEL zk proofs 25 to 29% smaller, proving 5 to 20% faster, verifying 15 to 25% faster.

**The F192 port** (this version), across upstream #1160 (`c2ca69cbae`: `E = F192 = K[y]/(y^3 + y + 1)`, plain WHIR, every grind but the queries' dropped). The decisions, first written in a separate impact note on the porting branch, live here now:

- **Encodings.** Every `E` value is three `K` words: the record's counts, the hidden scalars' and keys' limbs, the key vector's entries (`WORDS_PER_ENTRY = 3`, word weights `(c, c y, c y^2)`).
- **Grinds.** At `|E| = 2^192` every zk addition is an `N / |E|` term below `2^-160`, so the outer proof's grind before `tau` and the group claim's `BATCH_GRINDING_BITS` went, as upstream's OOD, bus and ring-switch grinds did (section 4.8). Lemma S's and the salts' terms are unchanged in form.
- **Level 0.** The `E[X]` lane fold (challenges `(alpha_k, beta_k)`, weights `w_u(X)`, a sent high part `H`) is gone; level 0 is six sumcheck rounds with scalar weights `e_u = eq(fc, u)`. `padfold = sum_u e_u R_u` is sent after the rounds, and the check is `fold_row(row)(x) - M(x) padfold(x)`. With no high part, Lemma U is a two-line degree count and the multiplier is `What_kappa(X + s)` again (`Z` and `ZK_PADDING_DEGREE` dropped, section 3.6). `ZK_PADDING_EXTRA = 2` is kept, though K'1 needs only `npad >= q`.
- **The query table.** `WHIR_QUERIES_ZK` re-derived by upstream's new search at level 0's reduced rate `(2^kappa - 1 + npad) / n`, `npad = q_0 + 2` (section 3.6).
- **Lemma K'.** Section 3.7's lemmas replace the `T_N` lemmas of the lane fold (base cases of rank 15 and 17, K'3's bound 50, the proviso on the earlier challenges, `fold_roots_outside_k`): K'2's rank-3 span over `K` implies K'1; K'3 is checked exactly, on an explicit basis of `ker Phi` with the layout's zero words left out, by a fast path at rank 39 on the uniform lanes, then a full check on the secret words. An independent review shaped it: the layout's zeros out of K'3, the fast path, K'1's own rank check dropped, completeness tested over the lane map's shape space, the simulator run honestly on `S'` with `P S' = v` (section 4.9).
- **The group claim** draws one point per uniform lane (section 4.7). The lane set and the group shape now decide only K'3's completeness and cost, never leakage.

## 5. Formalization map

What each step of the argument would reuse in `formal/`:

| step | reuses |
| --- | --- |
| the zk mode's transcript and IV | `Statement/Verifier/Transcript.lean` (the sponge), `Statement/Keccak.lean` |
| the randomness `ZkStream` | `Statement/Keccak.lean`'s permutation, run as a counter-mode stream; in the security games, replaced by uniform coins (`Statement/Probability.lean`, `Coins`) |
| the padded encoding | `Statement/Prover/Ntt.lean` (the encoder), `Statement/Verifier/Whir.lean` (`novelEval`, `Subspace`) |
| `padfold` and the folds | `Statement/Verifier/Whir.lean` (`foldRow`), to be ported to the plain WHIR level 0 of upstream #1160 |
| soundness of the padded level 0 | the WHIR soundness under `lean_vm/LeanVM/Protocol/Whir/Sound/` at the padded degree, and the OOD binding (`Protocol/EndToEnd/Front/OodBind.lean`) |
| hiding of the opening | new: Lemma K' (section 3.7): K'2's span over `K`, K'1's interpolation argument, K'3's coset argument and the bound 39; the predicate (`zk_checks::kernel_hides`) as a decision procedure for `T(V) = T(V_U)`; and programming the permutation on high-entropy leaves (the random-permutation model of `Statement/Probability.lean`) |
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
- Tested (`crates/stable_prover/lean_vm_core/tests/verifiers/zk.rs`): zk proofs verify only in their mode; tampered proofs are refused; every sent scalar is bound; the proof is a function of the seed; two witnesses give one shape; the record holds at the keys read off the stream at their documented place and fails with one key changed; the uniformity statistics of section 4.9; an OS-seeded proof verifies; a rejected attempt is proved again. The PCS tests (`crates/stable_prover/pcs`): the move of section 3.6 is refused; a zk stack's opening round-trips where the key block grows the stack; the rank model and K'3's shape-space test of section 3.7 (`whir_hiding.rs`), and the predicate's own tests (`zk_checks.rs`). The query table matches its derivation (`crates/verifier/tests/whir_table`). Proofs of four program sizes at rates 1 and 2 pass the hiding checks at the first attempt (`the_hiding_checks_pass_on_varied_proofs`), and `count_zk_rejections` (ignored, long) counts rejections over thousands: 0 in 2000 proofs (four program sizes, rates 1 to 4, seeds 0 to 1999; 76 minutes on six threads of a loaded box). The prover and the verifier lay out one zk stack at random sizes (`lean_vm_core`'s `cpu::layout`), and a shape whose opening would pass `MAX_STACKED_CLAIMS` is refused before the commitment (`cpu`). The outer proof has a unit test of completeness and of a wrong row (`lean_vm_core::zk`), the recorder one of its rows and pull-back (`verifier::zk::record`). Plain proofs are bit-identical between the provers (`bench/tests/identical_proofs`) and to upstream's (`bench/tests/plain_golden`, Fibonacci at rates 1 to 4).
- Not established: the hiding checks make Lemmas K' and S exact on the accepted transcripts (section 4.9), but that the predicates imply Lemma K' is argued in section 3.7, not formalized; K'3's failure probability has no a priori bound, only the shape-space test and the measured rate; section 4.9's simulator is written at the level of lemmas and hybrids, not proved in full or formalized; the soundness accounting of section 4.8 is written out but not formalized.
- The K'3 predicate's cost (`kernel_check_cost`, ignored; one thread, on a loaded machine; the shown map and the check, set-up excluded): the fast path (40 data lanes) takes 0.08 to 0.33 s at stacks `2^19` to `2^21`. The full check (8 data lanes, where `dim T(V_U) = 36` structurally) takes 0.6, 1.2 and 2.2 s at `2^18`, `2^19` and `2^20` with 36 claims, but 33, 73 and 112 s with 306 claims: its column elimination is dense, of rank about `3 J`. That is to be optimized (sparse or blocked elimination) before proofs with hundreds of claims take the full path.
- Costs (measured before the F192 port, at F128): TzEL zk proofs, the two-commitment design against this one, measured on an M-series Mac mini, the two builds interleaved over two rounds of five repeats each (another job was running on the machine):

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
