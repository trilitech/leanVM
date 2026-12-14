# Aggregating zk-mode proofs of a foreign program

Status: the series on the F192 `zk-mode` (upstream #1160: `E = K[y]/(y^3 + y + 1)`, plain WHIR, the WHIR query grind alone; `doc/zk-mode.md`). Branch `zk-agg-f192` of the fork, ported from `zk-agg` on the F128 `zk-mode` (tag `zk-mode-f128-final`). Complete for the test program and for TzEL's 11 programs: their entries (`TZEL_CHILDREN`) are their F192 zk proofs' announcements, and the zk leaf's acceptance, rows, entry and tamper tests pass on each (section 6, `tzels_shapes_pass_the_zk_leafs_tests`).

TzEL's users prove each transaction in zk mode, with a zkDSL program of their own (a *foreign* program: not the aggregation guest). An aggregator proves, in plain mode, a tree of nodes whose leaves verify those zk-mode proofs inside the guest, and TzEL's kernel verifies only the root. Every hint the aggregator gives a guest is a deterministic function of the children's proofs, which are public, so the plain root is as private as the zk children are. The kernel never verifies a zk proof itself.

## 1. The pieces

| piece | where | what |
| --- | --- | --- |
| aggregation trees | `crates/aggregation/src/tree.rs`, `tree/batch.rs`, `guests/tree_{leaf,node,batch}.py` | leaves over children of a foreign program, internal nodes over leaves or nodes, the bytecode claims batched (section 2) |
| zk leaves | `crates/aggregation/src/tree/zk.rs` | the leaf with `verify_sub_zk` for `verify_sub`; the nodes are the plain tree's |
| the guest-shaped model | `crates/verifier/src/zk/guest.rs` | a zk-mode verification in one forward pass of pairs, native, checked against the record's (section 3) |
| the zk child in the guest | `guests/zk_child.py` (`verify_sub_zk`) | the model, in zkDSL (section 4) |
| its constants and witness | `crates/aggregation/src/zk_child.rs`, `zk_child/{entries,tables}.rs`; `zk_child/check.rs` checks a leaf's rows and entry against the native verifier, for tests | the zk opening's shapes, the record's rows, the admitted child shapes, `zk_child_hints` (section 5) |
| deferral | `verifier::verify_execution_zk_deferred` | a zk-mode verification with its bytecode claim's value given, for an aggregation to batch |

The API: `tree::{prove_leaf, prove_node, TreeProof::verify}` for plain children, `tree::{prove_leaf_zk, prove_node_zk, TreeProof::verify_zk, zk_leaf_cycles}` for zk ones, with `zk_child::ZkShapes::TZEL` the shapes a TzEL leaf admits.

## 2. Trees

**Two bytecodes, one size.** The leaf (`tree_leaf.py`) verifies 1 to 16 proofs of one foreign program; the internal node (`tree_node.py`) verifies 2 to 16 children (the guest range-checks `n - 2`, so a node of one child, which the host never builds, is refused too), all leaves or all internal nodes, a meta flag saying which. Both are upstream's `guests/lean_ethereum.py` without its `main` (`tree::library`), then `tree_batch.py`, then their own `main`: every function `verify_sub` reaches is upstream's, unchanged. `verify_sub` is specialised by placeholders to its inner bytecode's size only; the inner program's IV rides its arguments. So one `verify_sub` verifies both kinds of child if the leaf and the node have the same size: `Guests::new` compiles the node at a fixed point from the leaf's size up and pads both to it with `zkdsl_compiler::compile_padded`, which keeps the halt sentinel in the last slot. TzEL's leaves and nodes are `2^19` instructions.

**Statements.** Leaf: `H(iv_F | h_in | h_out | F)`. Internal node: `H(iv_F | iv_L | iv_I | h_in | h_out | F | L | I)`. `h_out` is the chain `h_in -> H(h | pi_0) -> H(. | pi_1) ...` over the leaf's children's public inputs; a node takes `h_in` from its first child and `h_out` from its last and requires each child's `h_in` to be the previous child's `h_out`. A root with `h_in = 0` proves the chain over every transaction in order, whatever the tree's shape; its verifier needs only the ordered public inputs. The IVs ride every statement a node rebuilds, so a tree is on one foreign program and two bytecodes, which the root's verifier pins.

**Deferred claims, batched.** Each node carries one claim per stacked bytecode: `F` on the foreign program's, `L` on the leaf's, `I` on the node's. `tree_batch.py` is upstream's `aggregate_claims` made generic in the claim list and the size: a fresh transcript (label `leanvm/foreign-tree-batch/v1`) over the count and the claims, `lam` (no grind: at F192 no challenge grinds but the WHIR queries), `n_vars` degree-2 rounds, and the end check `running == P(r) sum_i lam^i eq(p_i, r)` with `P(r)` hinted.

| node | `F` | `L` | `I` |
| --- | --- | --- | --- |
| leaf | its children's fresh claims | none | none |
| node over leaves | its children's `F` | its fresh claims | the all-zeros point, its value hinted (as upstream's leaf) |
| node over nodes | its children's `F` | its children's `L` | its fresh claims, then its children's `I` |

`TreeProof::verify` evaluates three bytecodes once each, whatever the tree's size.

**The invariant: a node is accepted only with its deferred claims evaluated.** No guest checks a deferred claim's value; a proof that verifies shows only that its guest ran on its statement. A node over leaves hints its `I` claim's value at the all-zeros point outright, and a zk child's `v*` (`zk_child_meta[2]`, section 4 step 5) is hinted and not absorbed before its outer Spartan's `tau`: the child's checks pin it, through the bytecode row, to the value its proof's bus implies, not to the program's bytecode. Only `TreeProof::verify_in`'s evaluation of the three claims on their bytecodes ties them to the programs. So any path that accepts a node, a root or a subtree, without evaluating all three is forgeable: `tree::tests::a_root_with_a_wrong_deferred_value_is_refused` proves a node whose `I` hint is one off, whose proof verifies on its statement, and which only that evaluation refuses. The host side, `tree/batch.rs`, is upstream's `deferred` prover made generic in the table. Upstream's `deferred.rs` is hard-wired to the aggregation guest's own bytecode, so this is a copy rather than an edit of it; `tree::tests::the_batch_sums_are_upstreams` checks that the two agree on upstream's bytecode.

**zk leaves.** The zk leaf is `tree_leaf.py` with its one `verify_sub(` call replaced textually by `verify_sub_zk(` (same signature), compiled on the zk guest's library, its statement's `iv_F` the zk IV `Keccak(ZK_TAG || iv)`. A zk child's deferred claim `(point, v*)` is a fresh claim like any other. The nodes above are the plain tree's, unchanged.

## 3. The guest-shaped model (`verifier::zk::guest`)

A zk-mode verification (`zk::outer::verify`) walks the proof once recording a graph over the keys, then pulls the row claim back onto them in a reverse pass, which write-once guest memory cannot do. The model makes one forward pass instead, in which every value derived from a hidden scalar is a pair `(c, l)`: `c` its constant, `l = sum_e w_e phi_e(p)` its linear part over the key vector, evaluated at the point `p` where the stack's one clear opening ends. `phi_e(p) = eq(p, word keys_offset + 3e) + y eq(p, word keys_offset + 3e + 1) + y^2 eq(p, word keys_offset + 3e + 2)` is key entry `e`'s weight on the zk stack (an entry is an `E` element, three `K` words), the key block one aligned run of lanes. Linear steps act on both coordinates; constants fold exactly as in the record, so the rows match the record's one for one.

**Hints.** `p` is drawn at the very end, so three kinds of value are hinted (`hints`, a deterministic function of the proof): `phi_e(p)` of each hidden scalar's key, `phi_e(p)` of each auxiliary value's key, and each auxiliary value's sent constant (the proof carries it after the walk, which needs it first).

**End checks.**

1. Each auxiliary constant equals the scalar the transcript reads after the walk.
2. The rows are folded by `eq(r, .)` and `gamma` after the outer Spartan: the constants into the row claim's value, the linear parts into its weight at `p`; the two dummy rows' entries are read at `p` directly.
3. A stack claim whose value is a pair `(c, l)` is moved onto the keys as the record's pull-back moves it (`doc/zk-mode.md` 4.13 item 5): its value becomes `c`, its weight at `p` gains `l`. So every claim value is public.
4. The one opening (`verify_zk_opening`: the group claim, a point per uniform lane, `mu`, `lambda`, then plain WHIR with a salted, padded level 0) evaluates the row claim's weight once, at `p`, and there compares every hinted `phi_e` with `phi_e(p)` computed from `p`. The verification fails unless that comparison ran and held.

**Why it is sound.** The record's verification is the reference (`doc/zk-mode.md`). The model computes the same affine forms of the keys, row for row: its pairs are the record's symbolic values evaluated at `p`, given the hints. Check 1 pins the auxiliary constants to the proof's; check 4 pins every `phi` hint to its true value at `p`, a point fixed by the transcript only after everything the hints feed has been absorbed. Given those, every claim the opening batches is the claim the record's pull-back makes, so the model accepts iff `zk::outer::verify_with` does, with the same deferred value. The tests check this on real proofs (section 6).

**Deferral.** `verify_execution_zk_deferred(bytecode, input, proof, v*)` is `verify_execution_zk` with the bus's bytecode claim taken at `v*` instead of evaluated: the record's bytecode row holds `v*`, so the proof verifies iff it does undeferred and `v*` is the bytecode's value at the summary's point, which the caller checks (the tree batches it). The point and `v*` are functions of the public bytecode and the challenges. The tree evaluates the claim at its root (section 2, the invariant); nothing before it does.

## 4. The zk child in the guest (`guests/zk_child.py`)

`verify_sub_zk(pi_0, pi_1, iv_0, iv_1, g_squares, defer_out)` is the model in zkDSL, with `verify_sub`'s signature. It runs in `walk_core`'s order:

1. **Announcement and entry.** It absorbs the statement, reads the announcement (memory log size, the six table heights, the rate, the record's three counts) and the stack's root, and requires the announcement to be the baked entry the child names (`zk_entry`, word for word). The entry carries what the native verifier would compute by placement: the zk stack's size, `keys_offset`, each committed column's physical offset (the lane map), and the counts as g-powers and bits. A child whose announcement is no entry's key is refused.
2. **The OOD sample and the bus's fingerprint**, as upstream's `verify_sub`.
3. **The hidden section**: the bus (`verify_bus_zk`: GKR, the count root's inverse, the framework values, the bytecode share and its sumcheck), the table sumcheck (`verify_tables_zk`), the public input's binding, the Keccak reduction (`verify_keccak_zk`). Hidden scalars are pairs: `c` is the stream word, absorbed exactly where a plain scalar is; `l` sits `ZK_STREAM_CAP` cells past it (hint `zk_phi`). At F192 nothing in the section grinds (the F128 Keccak layers' nonces are gone with their grinds), so its words are one run of hidden scalars: `the_hidden_section_has_no_grind` walks the section's call graph, upstream's functions included, for any grinding constant or nonce absorb, and the host refuses a proof whose hidden positions are not one run. The hidden count is pinned: the hidden run ends at `h0 hidden`.
4. **The ring switch** (`ring_rows_zk`): its map, the 63 squares' rows, `B_0` (section 4.3). The roots `f_p^(2^-(8p+7))` and `g_b^(2^-b)` (in `E`, of order dividing `2^192 - 1`) are hinted (`zk_ring_roots`) and squared forward to the map's challenges, which pins them. The map's first challenge is drawn by the permutation that takes the last slices, as upstream's.
5. **The bus's bytecode row**: `v*` is hinted (`zk_child_meta`), the row `(v* + value, value_l)` is the record's last, and the row count is pinned: that row sits at `rows`.
6. **The auxiliary section** (`zk_aux_section`): the main cursor must stand where the walk's aux pointer started; it absorbs the auxiliary constants, the cursor must end where the aux pointer stopped (pinning the aux count), then tau's first challenge; a zero `alpha` is refused. The constants the rows multiplied are the very stream words absorbed here (end check 1).
7. **The outer Spartan** (`spartan_zk`, `l = ZK_SPARTAN_L = 10`: rows and dummies in `(512, 1024]`) and **the row fold** (`zk_row_fold`, blocks of `2^ZK_FOLD_LO` rows sharing `eq`'s high half).
8. **The group claim and the batch**, in `walk_core`'s order: the ring claim, the pool (the Keccak words left out), the OOD claim, the row claim (its weight plus the fold's linear part and the dummies'), the mask, the group claim. The pairs' `c`s are the values, their `l`s go to the weight.
9. **The clear opening** (`open_stacked_zk`): upstream's `open_stacked` over the zk shapes (`ZLIG_*`), level 0 salted (34-cell leaves, the salt from `zk_leaf_salts`, every lane committed) and padded: `padfold`, `padding = queries[0] + 2` coefficients, is read after level 0's rounds and before the next root; each opened level-0 row's fold (by the eq table of the level's challenges, upstream's `level0_fold`) takes off `M(x) padfold(x)`, `M(x) = What_kappa(x) + What_kappa(s)`, summed through public weights in `level_residual_zk`.
10. **The terminal**: every seed checked once (`zk_check_phis`: the hidden run, then the aux run, each against the key table built from `p` and `keys_offset`'s bits by `zk_key_table`: word `i` of the key block weighs `C B[i >> 7] A[i & 127]`, entry `e` is words `3e..3e+2`, taken in groups of 128 entries, three of `B`'s blocks), then upstream's `check_opening_terminal` at the entry's lane-mapped offsets, the extra weights (the pairs' `l`s, the dummies', the mask's, the group claim's) added to its total.
11. **Deferral**: `(zeta, bc_point, v*)` exported to `defer_out` as `verify_sub` exports its claim.

### 4.1 Pairs

A hidden-derived scalar is two adjacent cells, `c` then `l`; a public one is one cell. Which values are pairs is fixed by protocol position, so it is static in the source. `(c1, l1) + (c2, l2) = (c1 + c2, l1 + l2)`, `a (c, l) = (a c, a l)`. A sumcheck round's `q(0) + q(1) = claim` is linear and makes no row. A step whose inputs are all public is computed and checked on the spot, as the native `GuestValue` folds constants.

### 4.2 Rows

A product of two pairs is the next auxiliary value `j`: its constant `t_j` the proof sends in the auxiliary section (read through the aux pointer, a stream cell), its linear part the cell `ZK_STREAM_CAP` past it. It writes row `rho` as six cells `c_a, l_a, c_b, l_b, t_j, phi_j` at `rows * g^(6 rho)`. `require_nonzero(v)` makes the auxiliary value `v^-1` and the row `(v, v^-1, (1, 0))`; `require_eq(x, y)` the row `(x + y, (1, 0), (0, 0))`. The outer Spartan proves the prover's rows, which are the record's, so the guest's row `rho` must be the record's as an affine form of the keys, with the same operands in the same order. The hidden section therefore follows `walk_core::<GuestValue>`, not upstream's guest, wherever it multiplies two pairs (for example the GKR's product check runs tree 0 first and multiplies children left to right). Each step writes at offsets its shape fixes (`ZK_GKR4_ROWS`, `ZK_KECCAK_ROWS`, ...). The table sumcheck's rows are baked from the native forms (`zk_child::tables`): per table its constraints' products, then per tree its form's degree-2 monomials in the native `BTreeMap` order, then the terminal's `require_eq`; a form's value is computed through upstream's coordinate terms, each product term reading its tree's row (`ZK_TERM_ROW`).

### 4.3 The ring switch

`ring_target` would evaluate 64 slices at 64 points on both coordinates (17.6k cycles). The `B_k` enter only linearly into the rows the squares make and into the target, so a ring row stores `t_j`'s auxiliary part `sq_(j-1)` alone, and the row fold adds `sum_i s_i Omega_i`, `Omega_i = sum_k w_k y_k^i` with `w_k` the fold's public weight on `B_k` and `y_k^i` baked (`ZK_RING_YPOW`): one public pass. The target is `z_0 + B_0`.

## 5. Constants: how they are generated and checked

Every constant the guest reads is a placeholder the host fills from one Rust source, or a literal the tests check.

| constants | source | check |
| --- | --- | --- |
| `ZLIG_*` (`ZLIG_WHAT_S` is `W_kappa(s)`, unnormalized), `ZK_WS_CAP`, the raised shared caps | `zk_child::add_zk_opening_placeholders`, from `verifier::derive_zk_config` at every size and rate the admitted children span | `zk_shapes_fit_the_guest` (every zk shape meets the guest's assumptions and differs from the plain one only in its queries and level 0); `zk_tables_extend_upstreams_map` (upstream's map unchanged but the shared caps, which only grow); `ZK_WS_CAP` asserted against every shape's level-0 columns |
| `ZK_UNIFORM_LANES`, `ZK_N_UNIFORM`, `ZLIG_SALT_CELLS`, `ZLIG_LEAF0_CELLS` | `verifier::zk::{UNIFORM_LANES, SALT_WORDS}` | generated |
| `ZK_TROW*`, `ZK_FORM_*`, `ZK_TERM_ROW`, `ZK_JUMP_*` | `zk_child::tables`, from `verifier::layout::tables()`'s flushes and upstream's coordinate terms | asserted while baking (every product term is in its form); a wrong row fails every acceptance test |
| `ZK_RING_Y`, `ZK_RING_YPOW` | `zk_child::tables`: the `K_BITS` points `x^(2^-k)` and their powers | generated |
| `ZK_SPARTAN_L`, `ZK_FOLD_LO` | `zk_child::tables` | `FOLD_LO <= ZK_SPARTAN_L` at compile time; every admitted shape's `log_rows` asserted to be `ZK_SPARTAN_L` |
| `ZKE_*` (the entries), `ZK_KEYS_AT`, `ZK_STREAM_CAP`, `ZK_PHI_BITS`, `ZK_PHI_CHUNK` | `zk_child::entries::add_zk_child_placeholders`, from `ZkShapes::children` and the native `verifier::zk::zk_stack` | `the_baked_lane_maps_are_the_native_zk_stacks`; `the_baked_entry_is_the_native_verifiers_stack` (the stack the native verifier lays out for a real proof, and the program's own bytecode's offsets: an entry depends on the announcement and the bytecode's size alone); no grind in the hidden section (`the_hidden_section_has_no_grind`); the key table's groups asserted to fit its two eq tables, and the key block aligned to its size (`keys_offset` a multiple of the next power of two past `3 entries`); every entry's front scalars, counted by a dry walk of the native verifier over its shape (`ZkChild::front_scalars`, `verifier::zk::outer::dry_front_scalars`), asserted under `ZK_STREAM_CAP` (and equal to a real proof's in `the_baked_entry_is_the_native_verifiers_stack`); at least one auxiliary value; the batch's claim count asserted under `MAX_STACKED_CLAIMS` |
| `TZEL_CHILDREN` | TzEL's 11 programs at 1/16, as their F192 zk proofs announce them (TzEL's `zk_agg_cost`, `KIND=shapes`, branch `zk-agg-f192`) | TzEL's `circuit/tests/zk_children.rs` proves each program and compares its announcement with its entry; `circuit/tests/zk_leaf_programs.rs` runs and proves a zk leaf over a proof of each; `tzels_shapes_pass_the_zk_leafs_tests` runs the guest's tests on each |
| the upstream functions `zk_child.py` mirrors | upstream's guest | `the_mirrored_upstream_functions_are_unchanged` pins a hash of each upstream function a `*_zk` function mirrors over pairs: the weekly rebase fails when one changes, and the mirror is re-checked before the pin is updated; the F192 re-pin's changes are listed beside `MIRRORED` |
| the native zk-mode verifier `zk_child.py` follows | `verifier::zk::outer::{verify_with, verify_keys, opening_keys, entry_weight, KeySection::read_counts}`, `zk::spartan::verify`, `zk::SALT_WORDS`, `verifier::{verify_zk_opening, walk_core}`, `whir::{verify_whir, zk_padding_factor, ZK_PADDING_EXTRA, derive_zk_config}` | `the_native_zk_reference_is_unchanged` pins a hash of each item's source (`NATIVE_REFERENCE`; `walk_core` and `verify_whir` whole, as their zk branches run through them) and names the one that changed: the guest is re-checked against it before the pin is updated |

The remaining literals in `zk_child.py` are the guest's own layout (record offsets `ZKL_*`, `ZKR_*`, `ZKO_*`, the six-cell row) or protocol structure (the radix-4 GKR).

## 6. Tests

leanVM (`cargo test --release -p aggregation`, and `lean_vm_core`'s verifier tests):

| test | what |
| --- | --- |
| `tree::tests::a_tree_of_foreign_children_aggregates` | a three-level plain tree of four transactions: each node verifies as the root of its subtree; refused on another order, fewer transactions, another statement, each claim changed, a chain not from zero; the host refuses unjoined or mixed children; the guest refuses a leaf over a tampered proof and a node over a forged child |
| `tree::tests::a_root_with_a_wrong_deferred_value_is_refused` | a node over leaves with its `I` claim's hinted value one off: the guest accepts, the proof verifies on its statement, `TreeProof::verify` refuses (section 2, the invariant) |
| `tree::tests::the_batch_sums_are_upstreams` | the tree's batch prover agrees with upstream's `deferred` on upstream's bytecode |
| `tree::zk::tests::a_tree_of_zk_children_aggregates` | the same tree over zk children at 1/16, refused on another order, another statement, each claim changed, a plain-tree verify, reordered children, a leaf over a tampered proof, a node over a forged leaf |
| `zk_child::tests::the_zk_leaf_verifies_zk_children` | in both test shapes (below), a zk leaf of 1 and of 2 children accepts with no unconstrained read; prints cycles per child |
| `zk_child::tests::the_zk_leafs_rows_are_the_records` | `zk_child::check::rows_agree` on the small program at 1/16, in both test shapes: the zk leaf's rows, read from its memory after it accepts, against the guest-shaped model's and the record's (`verify_execution_zk`'s recorder, each side evaluated at the opening's point), row for row, all six cells; the ring switch's rows in the form the guest stores them (section 4.3) |
| `zk_child::tests::the_zk_leaf_refuses_tampered_hints{,_at_an_odd_bus_depth}` | in each test shape, a wrong `v*`, another entry, and every hint stream the child reads, tampered: every 7th proof scalar (each of its three limbs), seed, Merkle row, sibling and salt, and every cell of the short streams (entry meta, table logs, block order, ring roots, count groupings, chunk counts, the opening's distinct counts, slots and repeats). A count, `g^n`, is also tampered off by one either way (times `g`, times `g^-1`): one added to it leaves the exponent's range, which a range check refuses before any consistency check runs. Every tamper is refused but those of the Merkle caps' and flags' cells no check reads, computed from the honest flags (`free_cap_cell`: node 0's cells, the root's flag, a digest under an unhashed parent, the flag of an unreached cap leaf under a hashed one), and the accepted set must be exactly that set; the pull side's block-group order, which upstream's guest does not read either, is left out |
| `zk_child::tests::the_test_shapes_cover_both_bus_parities` | the two test shapes, the small program at 1024 and 512 steps, have zk stacks of `2^20` and `2^19` words and bus GKR depths 18 and 17, so the guest's tests take both of `verify_bus_gkr_zk`'s branches (a root-most layer of four children, and of two) |
| `zk_child::tests::tzels_shapes_pass_the_zk_leafs_tests` (ignored: needs TzEL's proofs, `TZEL_ZK_FIXTURES`, from TzEL's `zk_agg_cost` with `KIND=fixtures`; 8 minutes on the shared box) | on each of TzEL's 11 programs, two zk proofs at 1/16 in the leaf of `ZkShapes::TZEL`: both announce the program's entry, every entry is a program's; a leaf of 1 and of 2 accepts with no unconstrained read; `check::entry_is_native`; `check::rows_agree`; the tamper test (`tampered_hints_refused`: a wrong `v*`, each other entry of the program's size, every hint stream, every count off by one either way, the free set exact). Last run: 10,153 to 11,245 tampers a program, every one refused but the 12 to 35 free cap cells, which are accepted, as computed |
| `zk_child::tests::the_zk_leaf_refuses_a_plain_proof_and_another_rate` | a plain proof's stream, and a zk proof at 1/8 (refused by the host, and by the guest under an entry that admits it on the host) |
| `zk_child::tests::{zk_shapes_fit_the_guest, zk_tables_extend_upstreams_map, the_baked_lane_maps_are_the_native_zk_stacks, the_baked_entry_is_the_native_verifiers_stack, the_hidden_section_has_no_grind, the_mirrored_upstream_functions_are_unchanged, the_native_zk_reference_is_unchanged}` | the constants (section 5) |
| `zk::guest::tests::a_walk_after_a_panicking_one` (`verifier`) | a guest-shaped walk that panics clears its thread's model (a drop guard), and the next walk runs |
| `verifiers::zk::a_zk_proof_verifies_with_its_bytecode_claim_deferred` (`lean_vm_core`) | deferral: the right `v*` accepted, three wrong ones refused |
| `verifiers::zk::the_guest_shaped_model_agrees_with_the_record` (`lean_vm_core`) | `zk::guest::check::agreement` at rates 1/4 and 1/8, every 37th case: a wrong `v*`, every hint kind tampered or missing, hidden scalars, auxiliary values, Spartan and opening scalars (every limb), the opening's Merkle bytes |

TzEL (branch `zk-agg-f192`, against this series; branch `zk-agg` is the F128 one):

| test or example | what |
| --- | --- |
| `circuit/tests/zk_guest_model.rs` | `check::agreement` on a 2-input transfer at 1/8 and an unshield at 1/16, every case (`ZK_MODEL_STRIDE`, default 1) |
| `circuit/tests/zk_children.rs` | each of the 11 programs' zk proof announces its `TZEL_CHILDREN` entry |
| `circuit/tests/zk_leaf_programs.rs` | `check::entry_is_native` and `check::rows_agree` on a 2-input transfer; ignored by default, the same on each of the 11 programs and a zk leaf proved over each, verified as a root and refused on another public input |
| `circuit/examples/zk_agg_cost.rs` | `KIND=shapes` prints each program's entry; `KIND=node` runs zk leaves over two witnesses of each program and prints cycles per child; `KIND=fixtures DIR=...` writes the guest and two zk proofs of each program for `tzels_shapes_pass_the_zk_leafs_tests` |
| `circuit/examples/aggregate_tree.rs` | a three-level tree of TzEL transfers, zk (`ZK=1`, default) or plain, verified as a two- and a three-level root and refused on another order and a changed claim; prints cycles, times and sizes |

### TzEL's entries

The guest's tests run by default on two shapes of the small program (1024 and 512 steps at 1/16: stacks of `2^20` and `2^19`, bus depths of both parities). TzEL's 11 shapes were measured on F192 zk proofs (`TZEL_CHILDREN`: the table rows are F128's, as the programs compile to the same bytecode; the record grew by 7 hidden scalars and 14 auxiliary values and rows) and pass the same tests in `tzels_shapes_pass_the_zk_leafs_tests`, which is ignored by default because it needs TzEL's proofs and takes minutes. Rerun it when the guest, the zk mode or TzEL's programs change.

## 7. Measured costs

Cycles are deterministic. The F192 series has not been timed on arthurs-mac-mini.local yet; the times below are from a shared 16-core Linux box under load (load average 11 to 18), so they are only indicative, and the F128 series was timed there alongside for comparison.

**In-guest cycles per zk child**, the small program of `zk_child::tests` at 1/16, a zk leaf of 2 children less a leaf of 1 (`the_zk_leaf_verifies_zk_children`):

| series | per child | leaf of 1 | leaf of 2 | rows |
| --- | --- | --- | --- | --- |
| F128 (`zk-agg`) | 185,069 | 195,750 | 380,819 | 523 |
| F192 (`zk-agg-f192`) | 204,406 | 215,217 | 419,623 | 537 |

A zk child costs about 10% more at F192. The F192 guest's scalar operations cost more (an `E` element is three words, its products wider), and the key table is larger: an entry is three words, so it builds 384 words per 128 entries where F128's built 128 per 64; `zk_key_table` computes whole groups of 128 entries, folding an entry's three words into one table where they share a block (about 16.5k cycles a child, 88k when it computed every word first). The rest of the increase is spread over the Keccak layers, the level-0 rows and the opening's queries.

**TzEL's programs**, cycles per zk child at 1/16 (TzEL's `zk_agg_cost`, `KIND=node`: a zk leaf of 2 children less a leaf of 1, two witnesses each), F128 on `zk-agg-f128-final`, F192 on this series:

| program | F128 | F192 | change | F192 leaf of 1 | rows (F192) |
| --- | --- | --- | --- | --- | --- |
| shield | 177,826 | 197,044 | +10.8% | 208,030 | 531 |
| transfer 1 | 177,815 | 197,006 | +10.8% | 207,959 | 531 |
| transfer 2 | 180,822 | 200,438 | +10.8% | 211,440 | 531 |
| transfer 3 | 181,548 | 205,029 | +12.9% | 216,004 | 537 |
| transfer 4 | 183,739 | 203,710 | +10.9% | 214,768 | 537 |
| transfer 5 | 183,661 | 203,674 | +10.9% | 214,697 | 537 |
| unshield 1 | 177,709 | 196,958 | +10.8% | 208,011 | 531 |
| unshield 2 | 180,795 | 200,423 | +10.9% | 211,403 | 531 |
| unshield 3 | 181,601 | 205,064 | +12.9% | 216,007 | 537 |
| unshield 4 | 183,680 | 203,719 | +10.9% | 214,729 | 537 |
| unshield 5 | 183,654 | 203,674 | +10.9% | 214,704 | 537 |

A child's cycles depend a little on its proof, not only on its shape (the opening's queried positions, and so its Merkle witness, are the transcript's): the same 3-input unshield shape cost 216,007 and 216,113 cycles in a leaf of 1 on two proofs. The 3-input programs' extra 1.3k cycles over the 4- and 5-input ones at F192, with the same stack size and counts, is not explained yet (at F128 they cost 2k less). On the F192 series a TzEL child costs 11% more than at F128, as the small program does.

**Guests.** Leaves and nodes are padded to `2^19` instructions as before: the zk leaf's code is 346,322 instructions (F128 341,371), the node's 255,351 (252,323).

**Trees** (node rate 1/2). The four-transaction trees of the tests:

| tree | leaf of 1 | node over 2 leaves | node over 2 nodes | root |
| --- | --- | --- | --- | --- |
| plain, F128 | 183.3k | 293,691 | 311,878 | 185,528 B |
| plain, F192 | 193.8k | 327,389 | 341,905 | 222,168 B |
| zk, F192 | 215.2k | 443,751 | 463,996 | 327,664 B |

Full trees of the small program's zk children on the shared box (one leaf of `A` children and one node over `A` leaves timed; seconds per transaction for a full tree of arity `A` is `t_leaf / A + t_node / A^2 * A / (A - 1)`):

| series | arity | leaf cycles | leaf prove | node cycles | node prove | s per tx | node proof |
| --- | --- | --- | --- | --- | --- | --- | --- |
| F128 | 16 | 2.97M | 9.09 s | 3.02M | 15.18 s | 0.631 | 298,112 B |
| F192 | 16 | 3.28M | 10.84 s | 3.47M | 13.85 s | 0.735 | 367,384 B |
| F128 | 8 | 1.49M | 5.92 s | 1.52M | 8.88 s | 0.898 | 286,656 B |
| F192 | 8 | 1.65M | 4.68 s | 1.74M | 6.41 s | 0.699 | 352,864 B |

The two arity-8 rows contradict the cycle counts, which shows how noisy the box was; the cycles (+10% at the leaf, +15% at the node) are the reliable comparison until the series is timed on the mini. The F128 series measured 0.0902 s per transaction at arity 16 there. A root stays under 400 KB, against F128's 300 KB, mostly because a scalar is 24 bytes.

## 8. Upstream footprint

The series is rebased weekly onto upstream main (TzEL's `tools/leanvm-rebase/weekly-rebase.sh`), so new behaviour goes in new files and an edit to an upstream file must be small and generic. The files upstream has that the series edits, against `zk-mode`:

| file | lines | what |
| --- | --- | --- |
| `crates/verifier/src/bytecode.rs` | +86 | a bytecode's prepared form (TzEL's verifier ships its programs prepared); not aggregation proper |
| `crates/verifier/src/lib.rs` | +25 -7 | `verify_execution_zk_deferred`; the deferred value in `walk_core`'s last check; a re-export |
| `crates/verifier/src/transcript.rs` | +32 | `hidden_at`, `remaining`, the scalars' byte offsets, for the model's witness and the tamper test |
| `crates/verifier/src/ring_switch.rs` | +1 | `zk::guest::note_ring_map`, the ring map's challenges for the model's hints |
| `crates/zkdsl_compiler/src/lib.rs` | +9 -3 | `compile_padded` |
| `crates/aggregation/src/placeholders.rs` | +7 -7 | upstream's guest over small inner programs: `ZERO_LANES_CAP` at the PCS floor |
| `crates/aggregation/src/child.rs` | +7 -2 | `block_group_order`, `merkle_hints` `pub(super)` for the zk child's witness |
| `crates/aggregation/src/lib.rs` | +2 | `pub mod tree; pub mod zk_child;` |
| `guests/lean_ethereum.py` | +4 -4 | two comments, for the small-program caps |

9 files, +173 -23, of which 86 are the prepared bytecode. Upstream now derives `QUERY_WINDOWS_CAP` itself, and the model's values implement `zk-mode`'s own `Value` trait (`value.rs`) rather than an upstream `layout.rs` hook. The series as a whole, this document aside, is 27 files, +6,337 -28.

`guests/lean_ethereum.py`, upstream's guest, is not edited but for two comments: every tree guest reuses it as a library, its `main` cut out textually (`tree::library`).

## 9. For an independent soundness review

- **The model's equivalence** (section 3): that the pairs are the record's symbolic values at `p`, and that checking every `phi` hint at the opening's point, inside the row claim's weight, pins them; that the opening is refused unless that check ran (`checked == Some(true)` in the model, `zk_check_phis` before `check_opening_terminal` in the guest).
- **The guest against the model**: the rows' order and operands (section 4.2), since the outer Spartan proves the prover's rows. `check::rows_agree` compares the guest's rows, cell for cell, with the model's and the record's, on the small program and on TzEL's 11 programs; a misordered row also makes honest proofs fail.
- **Counts and positions**: the hidden count (one run of cursor arithmetic), the aux count (the cursor against the aux pointer), the row count (the bytecode row's position), and that the hidden section has no grind, so the hidden run has no clear word (`the_hidden_section_has_no_grind` walks the section's call graph for any grinding constant or nonce absorb).
- **The entries**: the guest runs no placement; a child's announcement must equal a baked key, and the lane map, `keys_offset` and the counts come from the entry. A wrong entry would verify against a wrong layout: `the_baked_lane_maps_are_the_native_zk_stacks` compares the entries with the native `zk_stack`, `check::entry_is_native` with the stack the native verifier lays out for a real proof (the small program's by default, TzEL's 11 in `zk_leaf_programs`), TzEL's `zk_children` test compares the keys with real proofs, and `zk_leaf_programs` runs and proves a leaf over a proof of each program.
- **Free hint cells**: the tamper test accepts tampered cells only in the Merkle caps and flags that no check reads, as upstream's guest does, and requires the accepted set to be exactly the set computed from the honest flags (`free_cap_cell`).
- **The textual edits**: the zk leaf is `tree_leaf.py` with one call renamed; `tree::library` cuts upstream's `main` by text.
- **Deferral**: `v*` is the record's bytecode row's public value; the tree batches it with the leaf's other claims, and the root's verifier evaluates the foreign bytecode once. `v*` is not absorbed before `tau`, so that evaluation is what binds it: a path accepting a node without evaluating its deferred claims is forgeable (section 2, the invariant).

## 10. History

Built on branches `zk-aggregation` (a node over foreign children, plain then zk, phase by phase against the model), `agg-tree` (trees, batched claims) and `zk-tree` (the zk leaf), consolidated here as one series; those branches are kept. The first design committed the keys separately and opened them on their own (phases (c) and (f)); `zk-mode`'s one-commitment design removed both. The per-phase harnesses that checked the guest against the model step by step were replaced by the end-to-end tamper test, the stand-alone foreign node by the tree's leaf, and the native op counts that estimated the guest's cost before it existed by its measured cycles. The series was then ported from the F128 `zk-mode` (`zk-agg`) to the F192 one (`zk-agg-f192`): plain WHIR at level 0 with its padfold, no grind but the queries' (so no nonce in the hidden section), three-word key entries, a group claim point per uniform lane, three public-input lines.
