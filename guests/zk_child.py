# The verification of a ZK-MODE child, `verify_sub_zk`: zkDSL, joined by the host
# (`aggregation::zk_child`) to guests/lean_ethereum.py, whose functions it calls unchanged.
# This file's constants go after upstream's and its functions after upstream's (a program's
# constants precede its functions). Nothing here is upstream's; the functions named `*_zk`
# mirror upstream's over pairs (`zk_child::tests::MIRRORED` pins the upstream ones). Design:
# doc/zk-aggregation.md, section 4; the native reference is crates/verifier/src/zk/guest.rs.
#
# A zk-mode proof sends its hidden scalars under one-time pads, the keys, which are lanes of
# its one stack (doc/zk-mode.md, section 4.13). The guest verifies it in one forward pass in
# which every value derived from a hidden scalar is a PAIR (c, l): c its constant, l its
# linear part over the keys, evaluated at the point where the stack's clear opening ends. A
# hidden scalar's c is the word as sent, read from the shared proof stream and absorbed
# exactly where a plain scalar is; its l is hinted in the stream-parallel cell ZK_STREAM_CAP
# past the word (`ZK_PHI`), and pinned at the very end by the opening's terminal.
# Linear steps act on both coordinates; a public value is one cell. Which values are pairs
# is fixed by protocol position, so it is static here.

# ------------------------------------------- the zk-mode opening's shapes (zk_child)
# Tables like upstream's LIG_*, rate-major: a candidate's scalars at m_idx + r ZLIG_N_LOG_SIZES,
# its levels' at that times ZLIG_MAX_LEVELS plus the level. The candidates are every stack size
# and rate the admitted children span (`zk_child::ZkShapes`); one the zk table has no entry for
# compiles from a stand-in and is refused (ZLIG_VALID). The geometry (folds, columns, the
# residual) is read at the first rate's row.
ZLIG_MIN_LOG_SIZE = ZLIG_MIN_LOG_SIZE_PLACEHOLDER
ZLIG_N_LOG_SIZES = ZLIG_N_LOG_SIZES_PLACEHOLDER
ZLIG_MAX_LEVELS = ZLIG_MAX_LEVELS_PLACEHOLDER
ZLIG_RATE_STRIDE = ZLIG_N_LOG_SIZES * ZLIG_MAX_LEVELS
# The admitted rates: ZLIG_N_RATES of them from rate index ZLIG_RATE0 (upstream's rate_sel = g^index).
ZLIG_RATE0 = ZLIG_RATE0_PLACEHOLDER
ZLIG_N_RATES = ZLIG_N_RATES_PLACEHOLDER
ZLIG_LEAF0_CELLS = ZLIG_LEAF0_CELLS_PLACEHOLDER  # a level-0 leaf: its salt and 2^6 lanes, two words a cell
ZLIG_SALT_CELLS = ZLIG_SALT_CELLS_PLACEHOLDER
ZK_UNIFORM_LANES = ZK_UNIFORM_LANES_PLACEHOLDER  # verifier::zk::UNIFORM_LANES, the group claim's lanes
ZK_N_UNIFORM = ZK_N_UNIFORM_PLACEHOLDER
ZLIG_PF_CAP = ZLIG_PF_CAP_PLACEHOLDER  # the most coefficients a candidate's padfold has
ZLIG_WHAT_S = ZLIG_WHAT_S_PLACEHOLDER  # per candidate, W_kappa(s), W_1(s), W_2(s), unnormalized
ZLIG_VALID = ZLIG_VALID_PLACEHOLDER
ZLIG_N_LEVELS = ZLIG_N_LEVELS_PLACEHOLDER
ZLIG_YR_LEVEL = ZLIG_YR_LEVEL_PLACEHOLDER
ZLIG_YR_LOG_LEN = ZLIG_YR_LOG_LEN_PLACEHOLDER
ZLIG_YR_LEN = ZLIG_YR_LEN_PLACEHOLDER
ZLIG_TOTAL_FOLDS = ZLIG_TOTAL_FOLDS_PLACEHOLDER
ZLIG_POS_TOTAL = ZLIG_POS_TOTAL_PLACEHOLDER
ZLIG_PADDING = ZLIG_PADDING_PLACEHOLDER
ZLIG_QUERIES = ZLIG_QUERIES_PLACEHOLDER
ZLIG_FOLDS = ZLIG_FOLDS_PLACEHOLDER
ZLIG_LEAF_CELLS = ZLIG_LEAF_CELLS_PLACEHOLDER
ZLIG_TREE_DEPTH = ZLIG_TREE_DEPTH_PLACEHOLDER
ZLIG_CAP_DEPTH = ZLIG_CAP_DEPTH_PLACEHOLDER
ZLIG_SQUEEZES = ZLIG_SQUEEZES_PLACEHOLDER
ZLIG_LOG_MSG_COLS = ZLIG_LOG_MSG_COLS_PLACEHOLDER
ZLIG_RESIDUAL_FOLD_OFF = ZLIG_RESIDUAL_FOLD_OFF_PLACEHOLDER
ZLIG_RESIDUAL_PREFIX_LEN = ZLIG_RESIDUAL_PREFIX_LEN_PLACEHOLDER
ZLIG_HIGH_BITS = ZLIG_HIGH_BITS_PLACEHOLDER
ZLIG_FOLDS_OFF = ZLIG_FOLDS_OFF_PLACEHOLDER
ZLIG_POS_OFF = ZLIG_POS_OFF_PLACEHOLDER
INITIAL_FOLDS = ZK_INITIAL_FOLDS_PLACEHOLDER  # level 0's folds, log LANES_0
# The W_i(x) a level-0 query keeps, i < ZK_WS_CAP: enough for the bits of every high-part and padfold index, and for
# M's W_1 and W_2 (derived by `zk_child::add_zk_opening_placeholders`).
ZK_WS_CAP = ZK_WS_CAP_PLACEHOLDER
# Level 0's residual pass sums a weight per high-part and padfold coefficient.
ZK_W_CAP = INITIAL_FOLDS + ZLIG_PF_CAP

# ------------------------------------------------- the record's rows (doc section 4.2)
# Row rho is six cells at rows * GEN ** (ZK_ROW rho): c_a, l_a, c_b, l_b, t, phi, its sides A, B and C as pairs. The
# rows are made in the native record's order, so a step writes its rows at offsets its shape fixes from the row
# pointer it is handed, and its auxiliary values' constants t_j from the aux pointer, one stream cell each.
ZK_ROW = 6
# The bus's framework values as pairs (c's, then l's), then the bytecode share's pair (`verify_bus_zk`).
ZK_FRAMEWORK = 2 * N_BUS_CLAIMS + 2
# The proof stream's capacity, and right past it the stream-parallel run of linear parts: the cell ZK_STREAM_CAP past a
# hidden scalar's word, or past an auxiliary value's constant, holds its l (`ZK_PHI`), hinted whole and checked once,
# entry by entry, at the opening's terminal (`zk_check_phis`).
ZK_STREAM_CAP = ZK_STREAM_CAP_PLACEHOLDER
# The bus GKR's rows per layer: a radix-four layer three products a tree and its check, a binary one one a tree.
ZK_GKR4_ROWS = 3 * N_GKR_TREES + 1
ZK_GKR4_AUX = 3 * N_GKR_TREES
ZK_GKR2_ROWS = N_GKR_TREES + 1
ZK_GKR2_AUX = N_GKR_TREES
# A zk GKR layer's record, upstream's with its claims as pairs.
ZKL_FS = 0
ZKL_CURSOR = 1
ZKL_VALS = 2
ZKL_VALS_L = ZKL_VALS + N_GKR_TREES
ZKL_POS = ZKL_VALS_L + N_GKR_TREES
ZKL_SLOTS = ZKL_POS + 1
ZKR_FS = 0
ZKR_CURSOR = 1
ZKR_CLAIM = 2
ZKR_CLAIM_L = 3
ZKR_SLOTS = 4


# ======================================= the table sumcheck =======================================
# verifier::bus::verify_bus_balance's totals and table_sumcheck over pairs (walk_core's step 4). The selectors, the
# padding weights and the tables' certified heights are upstream's `verify_tables`, public. What differs: the
# framework values, the bytecode's share and the leaves are pairs, so the totals and the target are; the rounds and
# the column values are hidden; and the terminal is checked as the record makes it, its products rows. The rows, in
# the record's order (zk_child::tables): per table, JUMP's two constraint products, then per tree its form's
# degree-2 monomials in the native BTreeMap's order; then the terminal's `require_eq`. A form's value is computed
# through upstream's coordinate terms, each product term reading its tree's row (`ZK_TERM_ROW`): the same linear
# combination of the same pairs as the native form, so the same pair.
ZK_TROWS = ZK_TROWS_PLACEHOLDER
ZK_TROW_OFF = ZK_TROW_OFF_PLACEHOLDER
ZK_FORM_OFF = ZK_FORM_OFF_PLACEHOLDER
ZK_FORM_END = ZK_FORM_END_PLACEHOLDER
ZK_FORM_A = ZK_FORM_A_PLACEHOLDER
ZK_FORM_B = ZK_FORM_B_PLACEHOLDER
ZK_TERM_ROW = ZK_TERM_ROW_PLACEHOLDER
ZK_JUMP_TABLE = ZK_JUMP_TABLE_PLACEHOLDER
ZK_JUMP_COND = ZK_JUMP_COND_PLACEHOLDER
ZK_JUMP_INV = ZK_JUMP_INV_PLACEHOLDER
ZK_JUMP_FLAG = ZK_JUMP_FLAG_PLACEHOLDER

# =============================== the Keccak reduction and the ring switch ===============================
# A layer's rows: its product polynomial's check, (t1 + kappa) t2, its terminal; one auxiliary value. Then the
# opening's check, then the ring switch's 63 squares, each an auxiliary value.
ZK_KLAYER_ROWS = 3
ZK_KECCAK_ROWS = ZK_KLAYER_ROWS * KECCAK_DEPTH + 1
ZK_KECCAK_AUX = KECCAK_DEPTH
ZK_RING_ROWS = BASE_FIELD_BITS - 1
# The opening's round record: upstream's, its claim a pair.
ZK_OPEN_CLAIM_L = OPEN_SLOTS
ZK_OPEN_SLOTS = OPEN_SLOTS + 1
# The ring switch's evaluation points x^(2^-k), k < 64 (verifier::ring_switch::ring_target).
ZK_RING_Y = ZK_RING_Y_PLACEHOLDER
# y_k^i at 64 k + i (the row fold's Omega pass).
ZK_RING_YPOW = ZK_RING_YPOW_PLACEHOLDER
# The outer Spartan's variables, and tau's grind (`grinding_bits(ZK_SPARTAN_L)`); a round's grind is zero.
ZK_SPARTAN_L = ZK_SPARTAN_L_PLACEHOLDER
ZK_TAU_GRIND = ZK_TAU_GRIND_PLACEHOLDER
# The row fold's blocks: 2^ZK_FOLD_LO rows sharing eq's high factor.
ZK_FOLD_LO = ZK_FOLD_LO_PLACEHOLDER
ZK_FOLD_BLOCK = 2 ** ZK_FOLD_LO

# ==================== the shapes a leaf admits, baked (zk_child::entries::ZkChild) ====================
# One entry per admitted child shape: its key, the words a proof of that shape announces (the memory's log size, each
# table's rows, the rate, the record's three counts), then its zk stack: the size, each committed column's offset moved
# by the lane map, the key block's first word. A child whose announcement is no entry's key is refused.
ZKE_N = ZKE_N_PLACEHOLDER
ZKE_KL = N_TABLES + 5
ZKE_KEY = ZKE_KEY_PLACEHOLDER
ZKE_MIDX = ZKE_MIDX_PLACEHOLDER
ZKE_KOFF = ZKE_KOFF_PLACEHOLDER
ZKE_COLS = ZKE_COLS_PLACEHOLDER
# Per entry, the exponents `zk_entry` writes as g-powers.
ZKE_GMV = ZKE_GMV_PLACEHOLDER
ZKE_HIDDEN = ZKE_HIDDEN_PLACEHOLDER
ZKE_AUX = ZKE_AUX_PLACEHOLDER
ZKE_ROWS = ZKE_ROWS_PLACEHOLDER
ZKE_NHI = ZKE_NHI_PLACEHOLDER
ZKE_LOG_MEM = ZKE_LOG_MEM_PLACEHOLDER
ZKE_RATE_SEL = ZKE_RATE_SEL_PLACEHOLDER
# The key vector's first hidden key: after the dummy rows' six entries and the outer mask's 1 + 2 ZK_SPARTAN_L.
ZK_KEYS_AT = ZK_KEYS_AT_PLACEHOLDER
ZK_MAX_STACK_LOG = ZLIG_MIN_LOG_SIZE + ZLIG_N_LOG_SIZES - 1
# An entry's index e < 2^(2 ZK_PHI_BITS), split in two eq tables of 2^ZK_PHI_BITS.
ZK_PHI_BITS = ZK_PHI_BITS_PLACEHOLDER
ZK_PHI_BLOCK = 2 ** ZK_PHI_BITS
# The linear parts' check compares runs in chunks of ZK_PHI_CHUNK cells (`zk_phi_run`).
ZK_PHI_CHUNK = ZK_PHI_CHUNK_PLACEHOLDER
# What `zk_entry` writes: g-powers, then the key block offset's bits, the rows' and rows + 1's bits, the columns.
ZKO_SIZE_SEL = 0
ZKO_GMV = 1
ZKO_HIDDEN = 2
ZKO_AUX = 3
ZKO_ROWS = 4
ZKO_NHI = 5
ZKO_LOG_MEM = 6
ZKO_RATE_SEL = 7
ZKO_KBITS = 8
ZKO_RBITS = ZKO_KBITS + ZK_MAX_STACK_LOG
ZKO_COLS = ZKO_RBITS + 2 * ZK_SPARTAN_L
ZKO_SIZE = ZKO_COLS + N_COMMITTED_COLS


# ======================================== hidden scalars =====================================


@inline
def zk_hidden(rate, k: Const, cursor):
    # Hidden scalar: its constant, the word as sent, fetched and absorbed as waiting scalar k
    # exactly as a plain one (`fs_next`), and its linear part, the stream-parallel cell
    # ZK_STREAM_CAP past it (`ZK_PHI`).
    l = cursor[GEN ** ZK_STREAM_CAP]
    c, cursor = fs_next(rate, k, cursor)
    return c, l, cursor


# ======================================= the clear opening =======================================
# verifier::whir::verify_whir with `zk` (doc/zk-mode.md, section 4.13): upstream's opening (`open_stacked`) over the
# zk shapes, every message in the clear. What differs from upstream's: the shapes (ZLIG_*), level 0's leaves are
# salted and commit all 64 lanes, and level 0 is padded: right after its fold rounds the prover sends padfold, and
# each opened level-0 row's value takes off M(x) padfold(x) as well as the high part's share,
# M(x) = What_kappa(x + s) What_1(x + s) What_2(x + s). The group claim and the batching come before it
# (`zk_group_claim`), the claims' weights after it (the caller's terminal).


def zk_group_claim_from(sp, p_first, cursor, p, cs, tabs, lane_vars: Const):
    # verify_zk_opening's group claim, after the stack's last claim and the outer proof: the point p of the lanes'
    # lane_vars variables from its first coordinate, which a permutation of the sponge `sp` drew; a scale c_j per
    # uniform lane; then mu, sent in the clear, a grind of BATCH_GRIND_BITS and the batching challenge lambda. Returns
    # the sponge, the cursor, mu and lambda.
    sp = squeeze_point_from(sp, p_first, p, lane_vars)
    no_rate = StackBuf(8)
    for j in unroll(0, ZK_N_UNIFORM):
        sp, c = squeeze(sp, no_rate, 0)
        cs[GEN ** j] = c
    rate = StackBuf(8)
    mu, cursor = fs_next(rate, 0, cursor)
    sp, lam, cursor = fs_grind_squeeze(sp, rate, 1, cursor, tabs, BATCH_GRIND_BITS)
    return fs_ptr(sp), cursor, mu, lam


def zk_group_weight(p, cs, point, lane_vars: Const):
    # The group claim's weight at the opening's point (witness order, the lane's bits last):
    # eq(p, point[0:lane_vars]) sum_j c_j eq(u_j, point[lane_vars:]), u_j the uniform lanes.
    w = 1 + p[GEN ** 0] + point[GEN ** 0]
    for i in unroll(1, lane_vars):
        w = w * (1 + p[GEN ** i] + point[GEN ** i])
    lanes = 0
    for j in unroll(0, ZK_N_UNIFORM):
        u = ZK_UNIFORM_LANES[j]
        if const(u % 2 == 1):
            e = point[GEN ** lane_vars]
        else:
            e = 1 + point[GEN ** lane_vars]
        for i in unroll(1, INITIAL_FOLDS):
            if const((u // 2 ** i) % 2 == 1):
                e = e * point[GEN ** (lane_vars + i)]
            else:
                e = e * (1 + point[GEN ** (lane_vars + i)])
        lanes = lanes + cs[GEN ** j] * e
    return w * lanes


def zk_level0_message(sp, cursor, pf, roots, hs, cand: Const):
    # Level 0's message after its rounds: padfold, the next level's root, the high part, then the OOD nonce. Returns
    # what `opening_message` does. Each coefficient is stored scaled by the What_i normalizers of its basis element,
    # so that the residual pass (`level_residual_zk`) weighs it with the unnormalized W_i(x) products; padfold's also
    # by M's three, so that M is read unnormalized too.
    ml = const(cand * ZLIG_MAX_LEVELS)
    folds = const(ZLIG_FOLDS[ml])
    n_pf = const(ZLIG_PADDING[cand] + folds)
    mu = const(ZLIG_LOG_MSG_COLS[ml])
    vanish = const(mu * (mu + 1) // 2)
    n = const(n_pf + 2 + folds)
    m_norm = VANISH_INVS_BY_COLS[vanish + mu] * VANISH_INVS_BY_COLS[vanish + 1] * VANISH_INVS_BY_COLS[vanish + 2]
    rate = StackBuf(8)
    for pos in unroll(0, n):
        if pos % 4 == 0:
            if pos != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        value, cursor = fs_next(rate, pos % 4, cursor)
        if const(pos // n_pf == 0):
            sc = m_norm
            for i in unroll(0, ZK_WS_CAP):
                if const((pos // 2 ** i) % 2 == 1):
                    sc = sc * VANISH_INVS_BY_COLS[vanish + i]
            pf[GEN ** pos] = value * sc
        elif const((pos - n_pf) // 2 == 0):
            roots[GEN ** (pos - n_pf)] = value
        else:
            j = const(pos - n_pf - 2)
            sc = VANISH_INVS_BY_COLS[vanish + mu]
            for i in unroll(0, ZLIG_HIGH_BITS[ml]):
                if const((j // 2 ** i) % 2 == 1):
                    sc = sc * VANISH_INVS_BY_COLS[vanish + i]
            hs[GEN ** j] = value * sc
    if const(n % 4 == 0):
        sp = fs_perm(sp, rate, 4)
        rate = StackBuf(8)
    sp = fs_absorb_nonce(sp, rate, n % 4, cursor[GEN ** 0])
    cursor = cursor * GEN
    return sp[0], sp[1], fs_ptr(sp), cursor


@inline
def level0_leaf_zk(row, digest):
    # A salted level-0 leaf: the salt, then the 64 lanes from the top down (doc/zk-mode.md, "Commit", step 5), hashed
    # as ZLIG_LEAF0_CELLS cells. The lanes land in row[0:LANES_0] as upstream's do, so upstream's fold reads them; the
    # salt, its own hint stream, is hashed only.
    salt = StackBuf(2 * ZLIG_SALT_CELLS)
    hint_witness(salt, "zk_leaf_salts")
    hint_witness(row[0:LANES_0], "merkle_leaf_rows")
    packed = StackBuf(ZLIG_LEAF0_CELLS)
    for jb in unroll(0, ZLIG_LEAF0_CELLS):
        w = 2 * jb
        if const(jb // ZLIG_SALT_CELLS == 0):
            packed[jb] = pack64x2(salt[w], salt[w + 1])
        else:
            packed[jb] = pack64x2(row[w - 2 * ZLIG_SALT_CELLS], row[w - 2 * ZLIG_SALT_CELLS + 1])
    keccak_cells(packed[0:ZLIG_LEAF0_CELLS], digest)
    return


def level0_row_zk(coefs, query):
    # `level0_row` on a salted leaf: the digest, and the row folded at its point into the query's fold cell.
    row = StackBuf(LANES_0)
    digest = StackBuf(2)
    level0_leaf_zk(row, digest)
    acc = StackBuf(LANES_0)
    x = query[GEN ** 0]
    for j in unroll(0, INITIAL_FOLDS):
        level0_fold_round(row, acc, coefs[GEN ** (2 * j)] + coefs[GEN ** (2 * j + 1)] * x, LANES_0, INITIAL_FOLDS, j, 0)
    query[GEN ** Q_FOLD] = acc[LANES_0 - 2]
    return digest[0], digest[1]


def level0_rows_zk(coefs, query0, query1):
    # `level0_rows` on salted leaves.
    row0 = StackBuf(LANES_0)
    row1 = StackBuf(LANES_0)
    digest0 = StackBuf(2)
    digest1 = StackBuf(2)
    level0_leaf_zk(row0, digest0)
    level0_leaf_zk(row1, digest1)
    acc0 = StackBuf(LANES_0)
    acc1 = StackBuf(LANES_0)
    x0 = query0[GEN ** 0]
    x1 = query1[GEN ** 0]
    for j in unroll(0, INITIAL_FOLDS):
        alpha = coefs[GEN ** (2 * j)]
        beta = coefs[GEN ** (2 * j + 1)]
        level0_fold_round(row0, acc0, alpha + beta * x0, LANES_0, INITIAL_FOLDS, j, 0)
        level0_fold_round(row1, acc1, alpha + beta * x1, LANES_0, INITIAL_FOLDS, j, 0)
    query0[GEN ** Q_FOLD] = acc0[LANES_0 - 2]
    query1[GEN ** Q_FOLD] = acc1[LANES_0 - 2]
    return digest0[0], digest0[1], digest1[0], digest1[1]


def opening_first_zk(cap, flags, coefs, queries, link, tabs, n_last, path_depth: Const):
    # `opening_first` on a salted level 0: the odd first position, tied to nothing.
    query, tie = open_query(queries, n_last)
    walk = walk_run(path_depth)
    d0, d1 = level0_row_zk(coefs, query)
    walk[0] = d0
    walk[1] = d1
    run = addr(walk)
    link[GEN ** 1] = run
    walk_path(walk, run, query[GEN ** Q_WINS], link[GEN ** 0], tie, tabs, cap, flags, path_depth)
    return


def opening_queries_zk(cap, flags, coefs, queries, tabs, n_iters_g, odd_g, n_last, path_depth: Const):
    # `opening_queries` at a salted level 0: two positions an iteration, after one alone when odd_g = g, each path
    # tied to the one before it.
    links = HeapBuf(n_iters_g * n_iters_g * GEN * GEN)
    links[GEN ** 0] = 0
    if odd_g != 1:
        assert odd_g == GEN
        opening_first_zk(cap, flags, coefs, queries, links, tabs, n_last, path_depth)
    loop_links = links * odd_g
    for xi in mul_range(1, n_iters_g):
        link = loop_links * xi * xi
        query_a, tie_a = open_query(queries, n_last)
        query_b, tie_b = open_query(queries, n_last)
        walk_a = walk_run(path_depth)
        walk_b = walk_run(path_depth)
        a0, a1, b0, b1 = level0_rows_zk(coefs, query_a, query_b)
        walk_a[0] = a0
        walk_a[1] = a1
        walk_b[0] = b0
        walk_b[1] = b1
        run_a = addr(walk_a)
        link[GEN ** 1] = run_a
        walk_path(walk_a, run_a, query_a[GEN ** Q_WINS], link[GEN ** 0], tie_a, tabs, cap, flags, path_depth)
        run_b = addr(walk_b)
        link[GEN ** 2] = run_b
        walk_path(walk_b, run_b, query_b[GEN ** Q_WINS], run_a, tie_b, tabs, cap, flags, path_depth)
    return


def level_queries_zk(lam, coefs, queries, tabs, n_queries: Const, depth: Const, cap_depth: Const):
    # `level_queries` at a salted level 0, never the final level: the cap, the distinct positions walked into it,
    # the repeats. Returns the root and lam^n_queries.
    cap = HeapBuf(GEN ** (4 * 2 ** cap_depth))
    hint_witness(cap[0:4 * 2 ** cap_depth], "merkle_caps")
    flags = HeapBuf(GEN ** (2 ** (cap_depth + 1)))
    hint_witness(flags[0:2 ** (cap_depth + 1)], "merkle_cap_active")
    counts = StackBuf(2)
    hint_witness(counts, "merkle_distinct")
    odd_g = counts[1]
    distinct_g = counts[0] * counts[0] * odd_g
    assert log(counts[0]) < LIG_POS_CAP
    root_0, root_1 = verify_merkle_cap(cap, flags, cap_depth)
    opening_queries_zk(cap * GEN ** (2 ** (cap_depth + 1)), flags * GEN ** (2 ** cap_depth), coefs, queries, tabs, counts[0], odd_g, GEN ** (n_queries - 1), depth - cap_depth)
    level_repeats(queries, GEN ** n_queries / distinct_g, GEN ** (n_queries - 1))
    return root_0, root_1, lam ** n_queries


@inline
def residual_step_zk(x, fold, row_d, h, h_fold, p, lam, lam_inv, e, base: Const, cand: Const):
    # One query of level 0's residual pass. Upstream's chains for its column weight's prefix,
    # prod_t (d_t + W_t(x)), and for its row's fold, h <- (h + term) lam_inv; and, for the hidden
    # part of its value, the query's share of the public weights the pass sums: its power p = lam^q
    # times W_kappa(x) X_j(x) for the high part's coefficients j, and times M(x) X_j(x) for padfold's,
    # into e[base:], each X_j one product from X_(j - 2^i), i j's top bit.
    ml = const(cand * ZLIG_MAX_LEVELS)
    n_cols = const(ZLIG_LOG_MSG_COLS[ml])
    vb = const(n_cols * (n_cols + 1) // 2)
    n_hi = const(ZLIG_FOLDS[ml])
    n_pf = const(ZLIG_PADDING[cand] + n_hi)
    ws = StackBuf(ZK_WS_CAP)
    ws[0] = x
    chain = x
    prefix_eq = row_d[GEN ** 0] + x
    for t in unroll(1, n_cols + 1):
        chain = chain * (chain + VANISH_BY_COLS[vb + t - 1])
        if const(t // ZK_WS_CAP == 0):
            ws[t] = chain
        if const(t != n_cols):
            prefix_eq *= row_d[GEN ** t] + chain
    e[base] = p * chain
    pf = const(base + n_hi)
    e[pf] = p * (chain + ZLIG_WHAT_S[3 * cand]) * (ws[1] + ZLIG_WHAT_S[3 * cand + 1]) * (ws[2] + ZLIG_WHAT_S[3 * cand + 2])
    for i in unroll(0, ZK_WS_CAP):
        for j in unroll(2 ** i, 2 ** (i + 1)):
            if const(j // n_hi == 0):
                e[base + j] = e[base + j - 2 ** i] * ws[i]
            if const(j // n_pf == 0):
                e[pf + j] = e[pf + j - 2 ** i] * ws[i]
    return (h + prefix_eq) * lam_inv, (h_fold + fold) * lam_inv, p * lam


def level_residual_zk(queries, row_d, hs, pf, lam, lam_inv, batches_g, rest_g, cand: Const):
    # `level_residual` at level 0 of a zk opening, over n = RES_BATCH b + r queries in the same order. The column
    # weight's chain and the folds' are upstream's. The rest of query q's value is W_kappa(x_q) H(x_q) +
    # M(x_q) padfold(x_q), so the batch's share of it is sum_j H_j T_j + sum_j padfold_j U_j over the weights
    # T_j = sum_q lam^q W_kappa(x_q) X_j(x_q) and U_j = sum_q lam^q M(x_q) X_j(x_q): the pass sums them, one product
    # a coefficient a query, then takes one dot product. Returns the two chains and that share.
    ml = const(cand * ZLIG_MAX_LEVELS)
    n_hi = const(ZLIG_FOLDS[ml])
    n_w = const(n_hi + ZLIG_PADDING[cand] + n_hi)
    size = const(3 + n_w)  # a step's record: the two chains, lam^q, the weights
    chain = HeapBuf((batches_g * rest_g * GEN) ** size)
    chain[GEN ** 0] = 0
    chain[GEN ** 1] = 0
    chain[GEN ** 2] = 1
    for j in unroll(0, n_w):
        chain[GEN ** (3 + j)] = 0
    for xr in mul_range(1, batches_g):
        # A loop body is a function of its own: the counts again, from the candidate.
        n_w = const(2 * ZLIG_FOLDS[cand * ZLIG_MAX_LEVELS] + ZLIG_PADDING[cand])
        size = const(3 + n_w)
        batch = queries * xr ** RES_BATCH
        rec = chain * xr ** size
        nxt = rec * GEN ** size
        e = StackBuf(RES_BATCH * ZK_W_CAP)
        h = rec[GEN ** 0]
        h_fold = rec[GEN ** 1]
        p = rec[GEN ** 2]
        for k in unroll(0, RES_BATCH):
            at = const(k * n_w)
            h, h_fold, p = residual_step_zk(batch[GEN ** k], batch[GEN ** (Q_FOLD + k)], row_d, h, h_fold, p, lam, lam_inv, e, at, cand)
        nxt[GEN ** 0] = h
        nxt[GEN ** 1] = h_fold
        nxt[GEN ** 2] = p
        for j in unroll(0, n_w):
            t = rec[GEN ** (3 + j)]
            for k in unroll(0, RES_BATCH):
                t = t + e[k * n_w + j]
            nxt[GEN ** (3 + j)] = t
    rest = chain * batches_g ** size
    tail = queries * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        n_w = const(2 * ZLIG_FOLDS[cand * ZLIG_MAX_LEVELS] + ZLIG_PADDING[cand])
        size = const(3 + n_w)
        rec = rest * xq ** size
        nxt = rec * GEN ** size
        e = StackBuf(ZK_W_CAP)
        h, h_fold, p = residual_step_zk(tail[xq], tail[xq * GEN ** Q_FOLD], row_d, rec[GEN ** 0], rec[GEN ** 1], rec[GEN ** 2], lam, lam_inv, e, 0, cand)
        nxt[GEN ** 0] = h
        nxt[GEN ** 1] = h_fold
        nxt[GEN ** 2] = p
        for j in unroll(0, n_w):
            nxt[GEN ** (3 + j)] = rec[GEN ** (3 + j)] + e[j]
    end = rest * rest_g ** size
    share = 0
    for j in unroll(0, n_hi):
        share = share + hs[GEN ** j] * end[GEN ** (3 + j)]
    for j in unroll(0, n_w - n_hi):
        share = share + pf[GEN ** j] * end[GEN ** (3 + n_hi + j)]
    return end[GEN ** 0], end[GEN ** 1], share


@inline
def zk_level_rate(ml: Const, r: Const):
    # `level_rate` over the zk tables.
    q = ZLIG_QUERIES[ml + r * ZLIG_RATE_STRIDE]
    return GEN ** ZLIG_POS_OFF[ml + r * ZLIG_RATE_STRIDE], GEN ** ZLIG_SQUEEZES[ml + r * ZLIG_RATE_STRIDE], GEN ** (q // RES_BATCH), GEN ** (q % RES_BATCH)


@inline
def zk_candidate(m_idx: Const, r: Const):
    # Whether the zk table has the candidate, and every level's query positions at it.
    return ZLIG_VALID[m_idx + r * ZLIG_N_LOG_SIZES], GEN ** ZLIG_POS_TOTAL[m_idx + r * ZLIG_N_LOG_SIZES]


def open_stacked_zk(m_idx: Const, rate_sel, fs0, target, commit_root_0, commit_root_1, cursor, tabs, g_squares):
    # `open_stacked` for a zk-mode stack of 2^(ZLIG_MIN_LOG_SIZE + m_idx) words, in the clear: level 0's leaves are
    # salted and its rows take off M(x) padfold(x). Returns, as upstream's, the closing claim, the point in witness
    # order (and 1 + it), the glued claims' weights at it, and the final lane's low part at the closing point.
    n_levels = ZLIG_N_LEVELS[m_idx]
    last = ZLIG_YR_LEVEL[m_idx]
    lane_folds = ZLIG_FOLDS[m_idx * ZLIG_MAX_LEVELS]
    yr_log = ZLIG_YR_LOG_LEN[m_idx]
    yr_len = ZLIG_YR_LEN[m_idx]
    n_folds = ZLIG_TOTAL_FOLDS[m_idx]
    # The rate among the admitted ones; one below them wraps to a huge log.
    zrate = rate_sel / GEN ** ZLIG_RATE0
    assert log(zrate) < ZLIG_N_RATES

    final_msg = HeapBuf(GEN ** (yr_len + ZLIG_FOLDS[m_idx * ZLIG_MAX_LEVELS + last]))
    level_roots = HeapBuf(GEN ** (2 * n_levels))
    level_roots[GEN ** 0] = commit_root_0
    level_roots[GEN ** 1] = commit_root_1
    fold_challenges = HeapBuf(GEN ** n_folds)
    round_coefs = HeapBuf(GEN ** (2 * n_folds))
    level_scales = HeapBuf(GEN ** n_levels)
    level_lam_invs = HeapBuf(GEN ** n_levels)
    level_hs = HeapBuf(GEN ** (n_levels * 2 ** HIGH_BITS_CAP))
    ood_z = HeapBuf(GEN ** (n_levels * LIG_LOG_MSG_COLS_CAP))
    ood_scalars = HeapBuf(GEN ** n_levels)
    # Level 0's padfold, normalizers in.
    pf = HeapBuf(GEN ** ZLIG_PF_CAP)
    sent0 = HeapBuf(GEN ** 2)
    valids = HeapBuf(ZLIG_N_RATES)
    pos_totals = HeapBuf(ZLIG_N_RATES)
    for r in unroll(0, ZLIG_N_RATES):
        valid, total = zk_candidate(m_idx, r)
        valids[GEN ** r] = valid
        pos_totals[GEN ** r] = total
    assert valids[zrate] == 1
    pos_total = pos_totals[zrate]
    queries = HeapBuf(pos_total * GEN ** Q_FOLD)

    claim_c = target
    rates = StackBuf(4 * ZLIG_MAX_LEVELS)
    for lvl in unroll(0, n_levels):
        ml = m_idx * ZLIG_MAX_LEVELS + lvl
        folds = ZLIG_FOLDS[ml]
        mu = ZLIG_LOG_MSG_COLS[ml]
        folds_off = ZLIG_FOLDS_OFF[ml]
        vanish = mu * (mu + 1) // 2
        rates[4 * lvl], rates[4 * lvl + 1], rates[4 * lvl + 2], rates[4 * lvl + 3] = match(log(zrate), range(0, ZLIG_N_RATES), lambda r: zk_level_rate(ml, r))
        squeezes_g = rates[4 * lvl + 1]
        lvl_queries = queries * rates[4 * lvl]
        if const(lvl == 0):
            for j in unroll(0, folds):
                fs0, cursor, claim_c = opening_round(fs0, cursor, claim_c, tabs, fold_challenges * GEN ** j, round_coefs * GEN ** (2 * j))
            hs = level_hs
            z_first, pow_ood, fs0, cursor = match(log(zrate), range(0, ZLIG_N_RATES), lambda r: zk_level0_message(fs0, cursor, pf, sent0, hs, m_idx + r * ZLIG_N_LOG_SIZES))
            grind_check(pow_ood, tabs, OOD_GRIND_BITS)
            level_roots[GEN ** 2] = sent0[GEN ** 0]
            level_roots[GEN ** 3] = sent0[GEN ** 1]
        else:
            for j in unroll(0, folds):
                fs0, cursor, claim_c = opening_round(fs0, cursor, claim_c, tabs, fold_challenges * GEN ** (folds_off + j), round_coefs * GEN ** (2 * (folds_off + j)))
            if const(lvl == last):
                word0, pow0, fs0, cursor = opening_message(fs0, cursor, final_msg, const(yr_len + folds), 1)
            else:
                sent = HeapBuf(GEN ** (2 + folds))
                z_first, pow_ood, fs0, cursor = opening_message(fs0, cursor, sent, 2 + folds, 1)
                grind_check(pow_ood, tabs, OOD_GRIND_BITS)
                level_roots[GEN ** (2 * lvl + 2)] = sent[GEN ** 0]
                level_roots[GEN ** (2 * lvl + 3)] = sent[GEN ** 1]
        if const(lvl != last):
            ood_row = ood_z * GEN ** ((lvl + 1) * LIG_LOG_MSG_COLS_CAP)
            sp = squeeze_point_from(fs0, z_first, ood_row, mu)
            rate = StackBuf(8)
            ood_y, cursor = fs_next(rate, 0, cursor)
            sp = fs_absorb_nonce(sp, rate, 1, cursor[GEN ** 0])
            cursor = cursor * GEN
            word0 = sp[0]
            pow0 = sp[1]
            fs0 = fs_ptr(sp)
        grind_check(pow0, tabs, QUERY_GRIND_BITS)
        fs0 = match(log(zrate), range(0, ZLIG_N_RATES), lambda r: level_positions(word0, fs0, lvl_queries, tabs, squeezes_g, ZLIG_TREE_DEPTH[ml + r * ZLIG_RATE_STRIDE], ZLIG_CAP_DEPTH[ml + r * ZLIG_RATE_STRIDE]))
        if const(lvl != last):
            no_rate = StackBuf(8)
            sp, lam = squeeze(fs0, no_rate, 0)
            lam_inv = 1 / (lam + is_zero(lam))
            fs0 = fs_ptr(sp)
        else:
            lam = 0
            lam_inv = 0

        if const(lvl == last):
            n_hs = const(yr_len + folds)
            hs_bits = const(yr_log + 1)
            hs = HeapBuf(GEN ** n_hs)
            for c in unroll(0, n_hs):
                sc = 1
                for i in unroll(0, hs_bits):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = final_msg[GEN ** c] * sc
        elif const(lvl != 0):
            n_hs = 0
            hs_bits = 0
            hs = level_hs * GEN ** (lvl * 2 ** HIGH_BITS_CAP)
            for c in unroll(0, folds):
                sc = VANISH_INVS_BY_COLS[vanish + mu]
                for i in unroll(0, ZLIG_HIGH_BITS[ml]):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = sent[GEN ** (2 + c)] * sc

        if const(lvl == 0):
            root_0, root_1, lam_pow = match(log(zrate), range(0, ZLIG_N_RATES), lambda r: level_queries_zk(lam, round_coefs, lvl_queries, tabs, ZLIG_QUERIES[ml + r * ZLIG_RATE_STRIDE], ZLIG_TREE_DEPTH[ml + r * ZLIG_RATE_STRIDE], ZLIG_CAP_DEPTH[ml + r * ZLIG_RATE_STRIDE]))
        else:
            fin = (lvl + 1) // (last + 1)
            root_0, root_1, lam_pow = match(log(zrate), range(0, ZLIG_N_RATES), lambda r: level_queries(lam, round_coefs * GEN ** (2 * folds_off), hs, lvl_queries, 1, tabs, ZLIG_QUERIES[ml + r * ZLIG_RATE_STRIDE], 0, folds, ZLIG_LEAF_CELLS[ml], ZLIG_TREE_DEPTH[ml + r * ZLIG_RATE_STRIDE], ZLIG_CAP_DEPTH[ml + r * ZLIG_RATE_STRIDE], mu * fin, n_hs, hs_bits, fin))
        level_roots[GEN ** (2 * lvl)] = root_0
        level_roots[GEN ** (2 * lvl + 1)] = root_1

        if const(lvl != last):
            ood_scalars[GEN ** (lvl + 1)] = lam
            claim_c = claim_c + lam * ood_y
            level_scales[GEN ** lvl] = lam * lam * lam_pow
            level_lam_invs[GEN ** lvl] = lam_inv

    # ---- the closing sumcheck over the final lane's low part ----
    tail_challenges = HeapBuf(GEN ** YR_LOG_CAP)
    for j in unroll(0, yr_log):
        fs0, cursor, claim_c, tail_c = opening_tail_round(fs0, cursor, claim_c, tabs)
        tail_challenges[GEN ** j] = tail_c
    for j in unroll(yr_log, YR_LOG_CAP):
        tail_challenges[GEN ** j] = 0

    yr_at_tail = fold_final_msg(final_msg, tail_challenges, yr_log)

    # ---- the same point, indexed by committed-witness coordinate (as upstream's) ----
    fold_head = n_folds - lane_folds
    point = HeapBuf(SIZE_BITS + QKECCAK_SLOT_LOG)
    point1 = HeapBuf(SIZE_BITS + QKECCAK_SLOT_LOG)
    for j in unroll(0, fold_head):
        point[GEN ** j] = fold_challenges[GEN ** (lane_folds + j)]
        point1[GEN ** j] = 1 + fold_challenges[GEN ** (lane_folds + j)]
    for j in unroll(0, yr_log):
        point[GEN ** (fold_head + j)] = tail_challenges[GEN ** j]
        point1[GEN ** (fold_head + j)] = 1 + tail_challenges[GEN ** j]
    for j in unroll(0, lane_folds):
        point[GEN ** (fold_head + yr_log + j)] = fold_challenges[GEN ** j]
        point1[GEN ** (fold_head + yr_log + j)] = 1 + fold_challenges[GEN ** j]
    for j in unroll(n_folds + yr_log, SIZE_BITS + QKECCAK_SLOT_LOG):
        point[GEN ** j] = 0
        point1[GEN ** j] = 1

    # ---- each non-final level's glued query batch, at the terminal point (as upstream's) ----
    basis_d = HeapBuf(GEN ** (n_levels * LIG_LOG_MSG_COLS_CAP))
    level_scale = HeapBuf(GEN ** n_levels)
    level_after = HeapBuf(GEN ** n_levels)
    for lvl in unroll(0, last):
        ml = m_idx * ZLIG_MAX_LEVELS + lvl
        prefix_len = ZLIG_RESIDUAL_PREFIX_LEN[ml]
        vanish = ZLIG_LOG_MSG_COLS[ml] * (ZLIG_LOG_MSG_COLS[ml] + 1) // 2
        scale = level_scales[GEN ** lvl]
        after = GEN ** 0
        for t in unroll(0, prefix_len):
            after *= fold_challenges[GEN ** (ZLIG_RESIDUAL_FOLD_OFF[ml] + t)]
        for j in unroll(0, yr_log):
            after *= tail_challenges[GEN ** j]
        zero = is_zero(after)
        nonzero = 1 + zero
        for t in unroll(0, prefix_len):
            fold_c = fold_challenges[GEN ** (ZLIG_RESIDUAL_FOLD_OFF[ml] + t)]
            coef_b = fold_c * VANISH_INVS_BY_COLS[vanish + t]
            basis_d[GEN ** (lvl * LIG_LOG_MSG_COLS_CAP + t)] = (1 + fold_c) * (1 / (coef_b * nonzero + zero))
            scale *= coef_b
        for j in unroll(0, yr_log):
            tail_c = tail_challenges[GEN ** j]
            coef_b = tail_c * VANISH_INVS_BY_COLS[vanish + prefix_len + j]
            basis_d[GEN ** (lvl * LIG_LOG_MSG_COLS_CAP + prefix_len + j)] = (1 + tail_c) * (1 / (coef_b * nonzero + zero))
            scale *= coef_b
        level_scale[GEN ** lvl] = scale
        level_after[GEN ** lvl] = after
    inner_chain = HeapBuf(GEN ** (2 * n_levels))
    inner_chain[GEN ** 0] = 0
    inner_chain[GEN ** 1] = claim_c
    for lvl in unroll(0, last):
        ml = m_idx * ZLIG_MAX_LEVELS + lvl
        lvl_queries = queries * rates[4 * lvl]
        row_d = basis_d * GEN ** (lvl * LIG_LOG_MSG_COLS_CAP)
        if const(lvl == 0):
            h, h_high, share = match(log(zrate), range(0, ZLIG_N_RATES), lambda r: level_residual_zk(lvl_queries, row_d, level_hs, pf, ood_scalars[GEN ** 1], level_lam_invs[GEN ** 0], rates[2], rates[3], m_idx + r * ZLIG_N_LOG_SIZES))
        else:
            h, h_high = level_residual(lvl_queries, row_d, level_hs * GEN ** (lvl * 2 ** HIGH_BITS_CAP), level_lam_invs[GEN ** lvl], rates[4 * lvl + 2], rates[4 * lvl + 3], ZLIG_LOG_MSG_COLS[ml], ZLIG_FOLDS[ml], ZLIG_HIGH_BITS[ml])
        zero = is_zero(level_after[GEN ** lvl])
        slow = level_residual_slow(lvl_queries, fold_challenges * GEN ** ZLIG_RESIDUAL_FOLD_OFF[ml], tail_challenges, ood_scalars[GEN ** (lvl + 1)], zero, rates[4 * lvl + 2], rates[4 * lvl + 3], ZLIG_RESIDUAL_PREFIX_LEN[ml], yr_log, ZLIG_LOG_MSG_COLS[ml] * (ZLIG_LOG_MSG_COLS[ml] + 1) // 2)
        acc = inner_chain * GEN ** (2 * lvl)
        acc[GEN ** 2] = acc[GEN ** 0] + level_scale[GEN ** lvl] * h + slow
        if const(lvl == 0):
            # Level 0's query batch enters the claim as lam^2 sum_q lam^q (value_q): the folds through upstream's
            # chain, the high part's and padfold's share whole.
            lam0 = ood_scalars[GEN ** 1]
            acc[GEN ** 3] = acc[GEN ** 1] + level_after[GEN ** 0] * (level_scales[GEN ** 0] * h_high + lam0 * lam0 * share)
        else:
            acc[GEN ** 3] = acc[GEN ** 1] + level_scales[GEN ** lvl] * level_after[GEN ** lvl] * h_high

    ood_inner = 0
    for ood_lvl in unroll(1, n_levels):
        ml = m_idx * ZLIG_MAX_LEVELS + ood_lvl
        z_folded = ZLIG_LOG_MSG_COLS[ml - 1] - yr_log
        ris_start = ZLIG_FOLDS_OFF[ml]
        oz = ood_z * GEN ** (ood_lvl * LIG_LOG_MSG_COLS_CAP)
        scalar = ood_scalars[GEN ** ood_lvl]
        for t in unroll(0, z_folded):
            scalar *= (1 + oz[GEN ** t] + fold_challenges[GEN ** (ris_start + t)])
        for t in unroll(0, yr_log):
            scalar *= (1 + oz[GEN ** (z_folded + t)] + tail_challenges[GEN ** t])
        ood_inner += scalar
    total = inner_chain * GEN ** (2 * last)
    return total[GEN ** 1], point, point1, total[GEN ** 0] + ood_inner, yr_at_tail


# ===================================== the record's rows =====================================
# doc/zk-aggregation.md, section 4.2. A product of two pairs is the next auxiliary value j: its constant t_j the
# proof sends in its auxiliary section (read through the aux pointer; `zk_aux_section` binds that section), its linear part
# phi_j its stream-parallel cell (`ZK_PHI`). Nothing is checked here: the outer proof shows the rows hold, and the opening's
# terminal pins every phi.


@inline
def zk_row(row, a_c, a_l, b_c, b_l, t, phi):
    row[GEN ** 0] = a_c
    row[GEN ** 1] = a_l
    row[GEN ** 2] = b_c
    row[GEN ** 3] = b_l
    row[GEN ** 4] = t
    row[GEN ** 5] = phi
    return


@inline
def zk_mul(row, aux, a_c, a_l, b_c, b_l):
    # The product of two pairs: the row (a, b, z_j), z_j = (t_j, phi_j) returned.
    t = aux[GEN ** 0]
    phi = aux[GEN ** ZK_STREAM_CAP]
    zk_row(row, a_c, a_l, b_c, b_l, t, phi)
    return t, phi


@inline
def zk_require_eq(row, d_c, d_l):
    # `require_eq(x, y)` of a pair difference d = x + y: the row (d, (1, 0), (0, 0)).
    zk_row(row, d_c, d_l, 1, 0, 0, 0)
    return


@inline
def zk_require_nonzero(row, aux, v_c, v_l):
    # `require_nonzero(v)`: the auxiliary value v^-1 and the row (v, v^-1, (1, 0)).
    t = aux[GEN ** 0]
    phi = aux[GEN ** ZK_STREAM_CAP]
    zk_row(row, v_c, v_l, t, phi, 1, 0)
    return


# ============================================ the bus ============================================
# verifier::bus::verify_bus_balance over pairs: upstream's batched GKR (`verify_bus_gkr`) with its sent values pairs,
# then the framework blocks' values and the bytecode's share as the native verifier reads them. The rows, in the
# record's order: each GKR layer's products, tree by tree, each tree's children multiplied left to right, then the
# layer's check; the count root's inverse; the bytecode share's check.


@inline
def gkr_children_zk(sp, cursor, ev_c, ev_l, n: Const):
    # `gkr_children`, every child a hidden pair.
    rate = StackBuf(8)
    for i in unroll(0, N_GKR_TREES * n):
        if i % 4 == 0:
            if i != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        c, l, cursor = zk_hidden(rate, i % 4, cursor)
        ev_c[i] = c
        ev_l[i] = l
    return sp, rate, cursor


@inline
def gkr_product_check_zk(ev_c, ev_l, lam, claim_c, claim_l, rows, aux, n: Const):
    # `gkr_product_check` as the record makes it: each tree's product, children left to right, a row a product, then
    # the check claim == sum_t lam^t product_t, a row.
    pc = StackBuf(N_GKR_TREES)
    pl = StackBuf(N_GKR_TREES)
    for t in unroll(0, N_GKR_TREES):
        p_c = ev_c[n * t]
        p_l = ev_l[n * t]
        for j in unroll(1, n):
            k = const(t * (n - 1) + j - 1)
            p_c, p_l = zk_mul(rows * GEN ** (ZK_ROW * k), aux * GEN ** k, p_c, p_l, ev_c[n * t + j], ev_l[n * t + j])
        pc[t] = p_c
        pl[t] = p_l
    comb_c = pc[N_GKR_TREES - 1]
    comb_l = pl[N_GKR_TREES - 1]
    for i in unroll(1, N_GKR_TREES):
        comb_c = pc[N_GKR_TREES - 1 - i] + lam * comb_c
        comb_l = pl[N_GKR_TREES - 1 - i] + lam * comb_l
    zk_require_eq(rows * GEN ** (ZK_ROW * N_GKR_TREES * (n - 1)), claim_c + comb_c, claim_l + comb_l)
    return


@inline
def gkr_round_zk(sp, cur, claim_c, claim_l, pt, npt, q: Const, tabs):
    # `gkr_round` on hidden coefficients: c0 and the claim at the challenge are linear in them.
    rate = StackBuf(8)
    c1, c1l, cur = zk_hidden(rate, 0, cur)
    c2, c2l, cur = zk_hidden(rate, 1, cur)
    c3, c3l, cur = zk_hidden(rate, 2, cur)
    c4, c4l, cur = zk_hidden(rate, 3, cur)
    nsp, rk, cur = fs_grind_squeeze(sp, rate, 4, cur, tabs, ROUND5_GRIND_BITS)
    r = pt[GEN ** q]
    c0 = claim_c + r * (c1 + c2 + c3 + c4)
    c0l = claim_l + r * (c1l + c2l + c3l + c4l)
    npt[GEN ** q] = rk
    nc = c0 + rk * (c1 + rk * (c2 + rk * (c3 + rk * c4)))
    nl = c0l + rk * (c1l + rk * (c2l + rk * (c3l + rk * c4l)))
    return nsp, cur, nc, nl


@inline
def gkr_fold_y_zk(nxt, ev_c, ev_l, c0, c1):
    # Each tree's four children at y = (c0, c1), both coordinates, into the next layer's record.
    for t in unroll(0, N_GKR_TREES):
        lo = ev_c[4 * t] + c0 * (ev_c[4 * t] + ev_c[4 * t + 1])
        hi = ev_c[4 * t + 2] + c0 * (ev_c[4 * t + 2] + ev_c[4 * t + 3])
        nxt[GEN ** (ZKL_VALS + t)] = lo + c1 * (lo + hi)
        lo_l = ev_l[4 * t] + c0 * (ev_l[4 * t] + ev_l[4 * t + 1])
        hi_l = ev_l[4 * t + 2] + c0 * (ev_l[4 * t + 2] + ev_l[4 * t + 3])
        nxt[GEN ** (ZKL_VALS_L + t)] = lo_l + c1 * (lo_l + hi_l)
    return


def gkr_layers_zk(layers, rounds, gkr_pts, n_four, rem_g, start_g, g_bus_mu, tabs, rows, aux, odd: Const):
    # `gkr_layers`.
    for x_m in mul_range(1, n_four):
        x4 = x_m ** 4
        gkr_layer_zk(layers, rounds, gkr_pts, x_m, x4, start_g, g_bus_mu, tabs, rows, aux, 0, odd)
        gkr_layer_zk(layers, rounds, gkr_pts, x_m, x4 * GEN, start_g, g_bus_mu, tabs, rows, aux, 1, odd)
        gkr_layer_zk(layers, rounds, gkr_pts, x_m, x4 * GEN ** 2, start_g, g_bus_mu, tabs, rows, aux, 2, odd)
        gkr_layer_zk(layers, rounds, gkr_pts, x_m, x4 * GEN ** 3, start_g, g_bus_mu, tabs, rows, aux, 3, odd)
    m4 = n_four ** 4
    done = match(log(rem_g), range(0, 4), lambda r: gkr_last_layers_zk(layers, rounds, gkr_pts, n_four, m4, start_g, g_bus_mu, tabs, rows, aux, r, odd))  # a match needs a target
    return 0


def gkr_last_layers_zk(layers, rounds, gkr_pts, n_four, m4, start_g, g_bus_mu, tabs, rows, aux, r: Const, odd: Const):
    for p in unroll(0, r):
        gkr_layer_zk(layers, rounds, gkr_pts, n_four, m4 * GEN ** p, start_g, g_bus_mu, tabs, rows, aux, p, odd)
    return 0


def gkr_layer_zk(layers, rounds, gkr_pts, x_m, x_j, start_g, g_bus_mu, tabs, rows, aux, par: Const, odd: Const):
    # `gkr_layer` over pairs. Layer j past the root-most writes its rows and reads its auxiliary values at
    # ZK_GKR4_ROWS j and ZK_GKR4_AUX j past `rows` and `aux`.
    x_layer = x_j * x_j * start_g
    layer = layers * x_layer ** ZKL_SLOTS
    layer_cap = layer[GEN ** ZKL_FS]
    layer_rate = StackBuf(8)
    layer_sp, layer_lam, layer_cur = fs_grind_squeeze(layer_cap, layer_rate, 0, layer[GEN ** ZKL_CURSOR], tabs, GKR_COMBINER_GRIND_BITS)
    hclaim = layer[GEN ** (ZKL_VALS + N_GKR_TREES - 1)]
    hclaim_l = layer[GEN ** (ZKL_VALS_L + N_GKR_TREES - 1)]
    for i in unroll(1, N_GKR_TREES):
        hclaim = layer[GEN ** (ZKL_VALS + N_GKR_TREES - 1 - i)] + layer_lam * hclaim
        hclaim_l = layer[GEN ** (ZKL_VALS_L + N_GKR_TREES - 1 - i)] + layer_lam * hclaim_l
    round_pos = layer[GEN ** ZKL_POS]
    point_row = gkr_pts * (x_j * GEN) ** MU_CAP
    nextrow = point_row * GEN ** MU_CAP
    head = rounds * round_pos
    hsp = layer_sp
    hcur = layer_cur
    for q in unroll(0, 2 * par):
        hsp, hcur, hclaim, hclaim_l = gkr_round_zk(hsp, hcur, hclaim, hclaim_l, point_row, nextrow * GEN ** 2, q, tabs)
    fs_store(head, ZKR_FS, 1, hsp)
    head[GEN ** ZKR_CURSOR] = hcur
    head[GEN ** ZKR_CLAIM] = hclaim
    head[GEN ** ZKR_CLAIM_L] = hclaim_l
    qrow = point_row * GEN ** (2 * par)
    nqrow = nextrow * GEN ** (2 * par + 2)
    for y in mul_range(1, x_m):
        rd = head * y ** ZKR_SLOTS
        y2 = y * y
        y4 = y2 * y2
        y8 = y4 * y4
        pt = qrow * y8
        npt = nqrow * y8
        sp = rd[GEN ** ZKR_FS]
        cur = rd[GEN ** ZKR_CURSOR]
        claim = rd[GEN ** ZKR_CLAIM]
        claim_l = rd[GEN ** ZKR_CLAIM_L]
        for q in unroll(0, 8):
            sp, cur, claim, claim_l = gkr_round_zk(sp, cur, claim, claim_l, pt, npt, q, tabs)
        rd_next = rd * GEN ** ZKR_SLOTS
        fs_store(rd_next, ZKR_FS, 1, sp)
        rd_next[GEN ** ZKR_CURSOR] = cur
        rd_next[GEN ** ZKR_CLAIM] = claim
        rd_next[GEN ** ZKR_CLAIM_L] = claim_l
    rd_last = head * x_m ** ZKR_SLOTS
    m2 = x_m * x_m
    m4 = m2 * m2
    m8 = m4 * m4
    tpt = qrow * m8
    ntpt = nqrow * m8
    tail_sp = rd_last[GEN ** ZKR_FS]
    tcur = rd_last[GEN ** ZKR_CURSOR]
    tclaim = rd_last[GEN ** ZKR_CLAIM]
    tclaim_l = rd_last[GEN ** ZKR_CLAIM_L]
    for q in unroll(0, 2 - odd):
        tail_sp, tcur, tclaim, tclaim_l = gkr_round_zk(tail_sp, tcur, tclaim, tclaim_l, tpt, ntpt, q, tabs)
    if const(odd == 1):
        ntpt[GEN] = 0
    ev_c = StackBuf(4 * N_GKR_TREES)
    ev_l = StackBuf(4 * N_GKR_TREES)
    tail_sp, rate, tcur = gkr_children_zk(tail_sp, tcur, ev_c, ev_l, 4)
    gkr_product_check_zk(ev_c, ev_l, layer_lam, tclaim, tclaim_l, rows * x_j ** (ZK_ROW * ZK_GKR4_ROWS), aux * x_j ** ZK_GKR4_AUX, 4)
    if const(GKR_Y_GRIND_BITS == GKR_Y_LAST_GRIND_BITS):
        tail_sp, c0, tcur = fs_grind_squeeze(tail_sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1, tcur, tabs, GKR_Y_GRIND_BITS)
    else:
        last_layer = HeapBuf(COUNT_BITS)
        for depth in unroll(0, COUNT_BITS):
            if const(depth == 2):
                last_layer[GEN ** depth] = GEN
            else:
                last_layer[GEN ** depth] = GEN ** 0
        y_sp = StackBuf(KECCAK_STATE)
        y_cur = StackBuf(1)
        done = match(log(last_layer[g_bus_mu / x_layer]), range(0, 2), lambda last: gkr_y_grind(y_sp, y_cur, tail_sp, rate, tcur, tabs, last))  # a match needs a target
        tail_sp = y_sp
        c0 = y_sp[0]
        tcur = y_cur[0]
    no_rate = StackBuf(8)
    tail_sp, c1 = squeeze(tail_sp, no_rate, 0)
    nextrow[GEN ** 0] = c0
    nextrow[GEN ** 1] = c1
    nxt = layer * GEN ** (2 * ZKL_SLOTS)
    fs_store(nxt, ZKL_FS, 1, tail_sp)
    nxt[GEN ** ZKL_CURSOR] = tcur
    gkr_fold_y_zk(nxt, ev_c, ev_l, c0, c1)
    nxt[GEN ** ZKL_POS] = round_pos * (x_m * GEN) ** ZKR_SLOTS
    return


def verify_bus_gkr_zk(sp, cursor, g_bus_mu, zeta, tabs, rows, aux):
    # `verify_bus_gkr` over pairs, its rows from `rows` and its auxiliary values from `aux`. The count root's
    # nonzero check is the record's after the GKR, so the caller makes it. Returns the sponge, the cursor, the root
    # count's pair, the trees' leaf pairs (c's, then l's) and the row and aux pointers past the GKR's.
    layers = HeapBuf((g_bus_mu * GEN ** 2) ** ZKL_SLOTS)
    gkr_sizes = HeapBuf(2 * COUNT_BITS)
    for depth in unroll(0, COUNT_BITS):
        gkr_sizes[GEN ** depth] = GEN ** (ZKR_SLOTS * (1 + depth // 2 + 2 * (depth // 8) * (depth // 8) + (depth // 2 % 4) * (depth // 8) - 2 * (depth // 8)))
        gkr_sizes[GEN ** (COUNT_BITS + depth)] = GEN ** ((depth // 2 + 2) * MU_CAP)
    assert log(g_bus_mu) < COUNT_BITS
    rounds = HeapBuf(gkr_sizes[g_bus_mu])
    gkr_pts = HeapBuf(gkr_sizes[g_bus_mu * GEN ** COUNT_BITS])
    rate = StackBuf(8)
    root, root_l, cursor = zk_hidden(rate, 0, cursor)
    count, count_l, cursor = zk_hidden(rate, 1, cursor)
    sp, lam, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, GKR_COMBINER_GRIND_BITS)
    # [shared, shared, count] batched by lam: Horner from the count.
    claim = root + lam * (root + lam * count)
    claim_l = root_l + lam * (root_l + lam * count_l)
    depth_odd = HeapBuf(COUNT_BITS)
    depth_odd[GEN ** 0] = GEN ** 0
    four_bounds = HeapBuf(COUNT_BITS)
    four_rem = HeapBuf(COUNT_BITS)
    four_bounds[GEN ** 0] = GEN ** 0
    four_rem[GEN ** 0] = GEN ** 0
    for depth in unroll(1, COUNT_BITS):
        depth_odd[GEN ** depth] = GEN ** (depth % 2)
        four_bounds[GEN ** depth] = GEN ** ((depth - 1) // 8)
        four_rem[GEN ** depth] = GEN ** (((depth - 1) // 2) % 4)
    odd_g = depth_odd[g_bus_mu]
    nextrow = gkr_pts * GEN ** MU_CAP
    start_g = GEN ** 2 / odd_g
    nxt = layers * start_g ** ZKL_SLOTS
    if odd_g != 1:
        ev_c = StackBuf(2 * N_GKR_TREES)
        ev_l = StackBuf(2 * N_GKR_TREES)
        sp, rate, cursor = gkr_children_zk(sp, cursor, ev_c, ev_l, 2)
        gkr_product_check_zk(ev_c, ev_l, lam, claim, claim_l, rows, aux, 2)
        sp, c0, cursor = fs_grind_squeeze(sp, rate, (2 * N_GKR_TREES + 3) % 4 + 1, cursor, tabs, GKR_Y1_GRIND_BITS)
        nextrow[GEN ** 0] = c0
        nextrow[GEN ** 1] = 0
        fs_store(nxt, ZKL_FS, 1, sp)
        nxt[GEN ** ZKL_CURSOR] = cursor
        for t in unroll(0, N_GKR_TREES):
            nxt[GEN ** (ZKL_VALS + t)] = ev_c[2 * t] + c0 * (ev_c[2 * t] + ev_c[2 * t + 1])
            nxt[GEN ** (ZKL_VALS_L + t)] = ev_l[2 * t] + c0 * (ev_l[2 * t] + ev_l[2 * t + 1])
        nxt[GEN ** ZKL_POS] = GEN ** ZKR_SLOTS
    else:
        ev_c = StackBuf(4 * N_GKR_TREES)
        ev_l = StackBuf(4 * N_GKR_TREES)
        sp, rate, cursor = gkr_children_zk(sp, cursor, ev_c, ev_l, 4)
        gkr_product_check_zk(ev_c, ev_l, lam, claim, claim_l, rows, aux, 4)
        sp, c0, cursor = fs_grind_squeeze(sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1, cursor, tabs, GKR_Y_GRIND_BITS)
        no_rate = StackBuf(8)
        sp, c1 = squeeze(sp, no_rate, 0)
        nextrow[GEN ** 0] = c0
        nextrow[GEN ** 1] = c1
        fs_store(nxt, ZKL_FS, 1, sp)
        nxt[GEN ** ZKL_CURSOR] = cursor
        gkr_fold_y_zk(nxt, ev_c, ev_l, c0, c1)
        nxt[GEN ** ZKL_POS] = GEN ** ZKR_SLOTS
    # The root-most layer took ZK_GKR4_ROWS rows, or ZK_GKR2_ROWS when the depth is odd.
    rows1 = rows * GEN ** (ZK_ROW * ZK_GKR4_ROWS) / odd_g ** (ZK_ROW * (ZK_GKR4_ROWS - ZK_GKR2_ROWS))
    aux1 = aux * GEN ** ZK_GKR4_AUX / odd_g ** (ZK_GKR4_AUX - ZK_GKR2_AUX)
    n_four = four_bounds[g_bus_mu]
    rem_g = four_rem[g_bus_mu]
    n_pairs = n_four ** 4 * rem_g
    done = match(log(odd_g), range(0, 2), lambda odd: gkr_layers_zk(layers, rounds, gkr_pts, n_four, rem_g, start_g, g_bus_mu, tabs, rows1, aux1, odd))  # a match needs a target
    last = layers * (n_pairs * n_pairs * start_g) ** ZKL_SLOTS
    cursor = last[GEN ** ZKL_CURSOR]
    final_point_row = gkr_pts * (n_pairs * GEN) ** MU_CAP
    for xt in mul_range(1, g_bus_mu):
        zeta[xt] = final_point_row[xt]
    leaves = HeapBuf(2 * N_GKR_TREES)
    for t in unroll(0, N_GKR_TREES):
        leaves[GEN ** t] = last[GEN ** (ZKL_VALS + t)]
        leaves[GEN ** (N_GKR_TREES + t)] = last[GEN ** (ZKL_VALS_L + t)]
    return last[GEN ** ZKL_FS], cursor, count, count_l, leaves, rows1 * n_pairs ** (ZK_ROW * ZK_GKR4_ROWS), aux1 * n_pairs ** ZK_GKR4_AUX


def opening_tail_round_zk(sp, cursor, claim_c, claim_l, tabs):
    # `opening_tail_round` on hidden c0 and c2.
    rate = StackBuf(8)
    c0, c0l, cursor = zk_hidden(rate, 0, cursor)
    c2, c2l, cursor = zk_hidden(rate, 1, cursor)
    sp, r, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, ROUND2_GRIND_BITS)
    return fs_ptr(sp), cursor, c0 + r * (claim_c + (1 + r) * c2), c0l + r * (claim_l + (1 + r) * c2l), r


def verify_bus_zk(sp, cursor, g_bus_mu, zeta, fp_w, tabs, rows, aux, framework, bc_point):
    # verifier::bus::verify_bus_balance's sent values over pairs, after the fingerprint's challenges: the GKR, the
    # count root's inverse, the framework blocks' N_BUS_CLAIMS values (into `framework`, c's then l's), the bytecode's
    # share (its pair after them) and its sumcheck (its point into `bc_point`), the value claimed there and the share's
    # check. Returns the sponge
    # (the claimed value read, not yet absorbed: the caller packs it first), the cursor, the leaves, the claimed
    # value's pair, and the row and aux pointers past the bus's.
    sp, cursor, count, count_l, leaves, rows, aux = verify_bus_gkr_zk(sp, cursor, g_bus_mu, zeta, tabs, rows, aux)
    zk_require_nonzero(rows, aux, count, count_l)
    rows = rows * GEN ** ZK_ROW
    aux = aux * GEN
    # memory's two limbs, its final count, the bytecode's final count; the share, the first round's c0 and c2.
    rate = StackBuf(8)
    for i in unroll(0, N_BUS_CLAIMS):
        c, l, cursor = zk_hidden(rate, i, cursor)
        framework[GEN ** i] = c
        framework[GEN ** (N_BUS_CLAIMS + i)] = l
    sp = fs_perm(sp, rate, 4)
    rate = StackBuf(8)
    share, share_l, cursor = zk_hidden(rate, 0, cursor)
    framework[GEN ** (2 * N_BUS_CLAIMS)] = share
    framework[GEN ** (2 * N_BUS_CLAIMS + 1)] = share_l
    c0, c0l, cursor = zk_hidden(rate, 1, cursor)
    c2, c2l, cursor = zk_hidden(rate, 2, cursor)
    sp, r, cursor = fs_grind_squeeze(sp, rate, 3, cursor, tabs, ROUND2_GRIND_BITS)
    bc_point[GEN ** 0] = r
    claim = c0 + r * (share + (1 + r) * c2)
    claim_l = c0l + r * (share_l + (1 + r) * c2l)
    bfs = fs_ptr(sp)
    for x in unroll(1, N_TUPLE_BITS):
        bfs, cursor, claim, claim_l, r = opening_tail_round_zk(bfs, cursor, claim, claim_l, tabs)
        bc_point[GEN ** x] = r
    rate = StackBuf(8)
    value, value_l, cursor = zk_hidden(rate, 0, cursor)
    # fp_w's multilinear at bc_point, as upstream folds it.
    w_fold = StackBuf(N_TUPLE_SLOTS - 1)
    r0 = bc_point[GEN ** 0]
    for i in unroll(0, N_TUPLE_SLOTS // 2):
        w_lo = fp_w[GEN ** (2 * i)]
        w_fold[i] = w_lo + r0 * (w_lo + fp_w[GEN ** (2 * i + 1)])
    for j in unroll(1, N_TUPLE_BITS):
        rj = bc_point[GEN ** j]
        for i in unroll(0, 2 ** (N_TUPLE_BITS - 1 - j)):
            w_lo = w_fold[N_TUPLE_SLOTS - 2 ** (N_TUPLE_BITS + 1 - j) + 2 * i]
            w_hi = w_fold[N_TUPLE_SLOTS - 2 ** (N_TUPLE_BITS + 1 - j) + 2 * i + 1]
            w_fold[N_TUPLE_SLOTS - 2 ** (N_TUPLE_BITS - j) + i] = w_lo + rj * (w_lo + w_hi)
    w = w_fold[N_TUPLE_SLOTS - 2]
    zk_require_eq(rows, claim + value * w, claim_l + value_l * w)
    return bfs, cursor, leaves, value, value_l, rows * GEN ** ZK_ROW, aux


@inline
def sumcheck_round4_zk(rd, cur, claim_c, claim_l, tabs):
    # `sumcheck_round4` on hidden coefficients, its record ZKR_*: h(y) is linear in them and in the claim.
    sp = rd[GEN ** ZKR_FS]
    rate = StackBuf(8)
    c0, c0l, cur = zk_hidden(rate, 0, cur)
    c2, c2l, cur = zk_hidden(rate, 1, cur)
    c3, c3l, cur = zk_hidden(rate, 2, cur)
    sp, y, cur = fs_grind_squeeze(sp, rate, 3, cur, tabs, ROUND3_GRIND_BITS)
    fs_store(rd * GEN ** ZKR_SLOTS, ZKR_FS, 1, sp)
    y1 = 1 + y
    return cur, c0 + y * (claim_c + y1 * (c2 + y1 * c3)), c0l + y * (claim_l + y1 * (c2l + y1 * c3l)), y


def verify_tables_zk(sp, cursor, bc_value, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, chi, idxc_tab, leaves, framework, tabs, rows, aux, col_l):
    # From the bus's end (`verify_bus_zk`: its sponge, the bytecode value read but waiting, its leaves and its
    # framework pairs, the share's at 8 and 9) to the public input's challenge. The column values' c's stay in the
    # stream (returned), their l's go to `col_l`, the point to `chi`. Rows and auxiliary values from `rows` and `aux`.
    # Returns the sponge, the cursor, g^n, the public input's challenge, the column values' words and the row and aux
    # pointers past the tables'.
    kb = StackBuf(N_TABLES + 2)  # kappa_base, in the frame
    kb[0] = 1
    for t in unroll(0, N_TABLES + 1):
        kb[1 + t] = dims_g[GEN ** t]
    # A block group, a run of a side's blocks sharing one kappa source, is consecutive
    # in its side's order, so a hinted order of the groups, certified strictly
    # descending in its rank key (descending κ, then ascending first index: a side's
    # blocks share one base, so the native ascending index), places every block.
    group_side_tab = g_squares * GEN ** SIDE_TAB_AT  # group -> its side (exponent_tables)
    rank_keys = g_squares * GEN ** RANK_KEYS_AT
    group_key = HeapBuf(N_BLOCK_GROUPS)
    group_size = HeapBuf(N_BLOCK_GROUPS)
    group_base = HeapBuf(N_BLOCK_GROUPS)
    group_order = HeapBuf(N_BLOCK_GROUPS)
    hint_witness(group_order[0:N_BLOCK_GROUPS], "block_group_order")
    block_off = StackBuf(N_BLOCKS)  # g^offset per push and count block
    for cert in unroll(0, 2):
        s = COUNT_SIDE * cert  # PUSH_SIDE (0), then COUNT_SIDE (2)
        for gi in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            b0 = BLOCK_GROUP_START[gi]
            kappa_g = kb[BLOCK_KAPPA_SRC[b0]] * GEN ** BLOCK_KAPPA_ADJ[b0]
            group_key[GEN ** gi] = rank_keys[kappa_g] * INV_GEN ** b0
            group_size[GEN ** gi] = g_squares[kappa_g] ** (BLOCK_GROUP_START[gi + 1] - b0)
        g_off = GEN ** 0
        for r in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            gi = group_order[GEN ** r]
            assert log(gi) < N_BLOCK_GROUPS  # a valid group...
            group_side_tab[gi] = s           # ...of THIS side
            key = group_key[gi]
            if r != SIDE_GROUP_START[s]:
                assert log(prev_key / key * INV_GEN) < RANK_KEY_BOUND
            # write-once: a repeat collides (g_off has grown since), so the side's
            # ranks name as many distinct groups of the side as it has, omitting none
            group_base[gi] = g_off
            g_off *= group_size[gi]
            prev_key = key
        for gi in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            b0 = BLOCK_GROUP_START[gi]
            step = g_squares[kb[BLOCK_KAPPA_SRC[b0]] * GEN ** BLOCK_KAPPA_ADJ[b0]]
            block_off[b0] = group_base[GEN ** gi]
            for b in unroll(b0 + 1, BLOCK_GROUP_START[gi + 1]):
                block_off[b] = block_off[b - 1] * step

    shared_len = StackBuf(N_TABLES)
    shared_eq = StackBuf(N_TABLES)
    shared_g = StackBuf(N_TABLES)
    for t in unroll(0, N_TABLES):
        shared_len[t] = g_bus_mu / kb[2 + t]
        assert log(shared_len[t]) < SIZE_BITS
        len1 = shared_len[t] * GEN
        shared_eq[t] = HeapBuf(len1 ** 8)
        shared_g[t] = HeapBuf(len1 ** 4)
    pad_weight = StackBuf(N_TABLES)
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        assert log(tau_g) < N_COLUMN_LOGS
        n_rows = table_rows[GEN ** t]
        pad_weight[t], lead, rest = match(log(tau_g), range(0, N_COLUMN_LOGS), lambda tau: padding_weight(n_rows, zeta, tau))
        if FLOORS[t] == 0:
            assert lead == 1
            assert rest != 0
        else:
            assert log(tau_g / GEN ** FLOORS[t]) < N_COLUMN_LOGS
            if tau_g != GEN ** FLOORS[t]:
                assert lead == 1
                assert rest != 0
    zeta1 = HeapBuf(g_bus_mu)  # 1 + zeta, so an eq factor 1 + b + z is one XOR
    zeta1_done = match(log(g_bus_mu), range(0, SIZE_BITS), lambda n: plus_one_run(zeta1, zeta, n))  # a match needs a target
    # A block sized by table t's tau (kappa source 2 + t, unadjusted) has
    # block_kappa = kappa_base[2 + t] = dims_g[t + 1] (verify_sub), so all of one
    # table's blocks walk the same selector run and read the same tables.
    # A run of n = 4q + r coordinates fills 32q eq cells and 16q g cells, then at
    # most 2^(r+1) - 2 and 2^r: 8(n + 1) and 4(n + 1) bound them.
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        shared_selector_tables(shared_eq[t], shared_g[t], zeta * tau_g, zeta1 * tau_g, g_squares * tau_g, shared_len[t])
    block_eq_hi = StackBuf(N_BLOCKS)         # every block's eq_hi, reused below
    block_index_mle = HeapBuf(N_BLOCKS)      # per push block with an Index coord
    # A framework coordinate's value at zeta, and a table coordinate's at the table
    # sumcheck's point (a pull one's less its push twin's), by coordinate index.
    coord_c = StackBuf(N_COORDS)
    coord_l = StackBuf(N_COORDS)
    selector_sums = StackBuf(N_GKR_SIDES)    # per side, its blocks' eq_hi summed
    public_eqs = StackBuf(N_GKR_SIDES)       # per side, the eq_hi of its blocks with public slots
    for s in unroll(0, N_GKR_SIDES):
        selector_sum = 0
        public_eq = 0
        for b in unroll(SIDE_BLOCK_START[s], SIDE_BLOCK_START[s + 1]):
            block_has_public = 0
            kappa_g = kb[BLOCK_KAPPA_SRC[b]] * GEN ** BLOCK_KAPPA_ADJ[b]
            # Every certified log is under SIZE_BITS (log_mem below COUNT_BITS, a tau
            # below N_COLUMN_LOGS), so only an adjusted one needs bounding.
            if const(BLOCK_KAPPA_SRC[b] != 0):
                if const(BLOCK_KAPPA_ADJ[b] != 0):
                    assert log(kappa_g) < SIZE_BITS
            if s == PULL_SIDE:
                eq_hi = block_eq_hi[b - SIDE_BLOCK_START[PULL_SIDE]]
            else:
                # eq_hi over the ζ coords above κ against the selector bits, whose
                # run is mu_s − κ = g^mu_s / g^κ long. Selector bits = offset >> κ:
                # advice-decompose the offset and read it shifted by κ. Rebuilding
                # g^offset from those high bits alone (weights g^(2^(κ+k))) and
                # asserting it equals block_off_g pins the bits AND the κ-alignment
                # in one shot; the low κ bit cells are written but never read.
                shared = 0
                if const(BLOCK_KAPPA_SRC[b] // 2 != 0):
                    if const(BLOCK_KAPPA_ADJ[b] == 0):
                        shared = 1
                if const(shared == 1):
                    t = BLOCK_KAPPA_SRC[b] - 2
                    digits = HeapBuf(SEL_TAB_NIBBLES)
                    hint_decompose_digits_exponent(digits, block_off[b], SIZE_BITS, SEL_TAB_NIBBLES, 4, kb[2 + t])
                    len_g = shared_len[t]
                    tab_eq = shared_eq[t]
                    tab_g = shared_g[t]
                    eq_hi, goff = match(log(len_g), range(0, SIZE_BITS), lambda n: block_selector_tab(digits, tab_eq, tab_g, n))
                else:
                    sel_len_g = g_bus_mu / kappa_g  # g^(mu - κ)
                    assert log(sel_len_g) < SIZE_BITS
                    offset_bits = HeapBuf(GEN ** SIZE_BITS)
                    hint_decompose_bits_exponent(offset_bits, block_off[b], SIZE_BITS)
                    sel_bits = offset_bits * kappa_g
                    zeta1_hi = zeta1 * kappa_g
                    idxc_hi = idxc_tab * kappa_g
                    eq_hi, goff = match(log(sel_len_g), range(0, SIZE_BITS), lambda n: block_selector(sel_bits, zeta1_hi, idxc_hi, n))
                assert goff == block_off[b]  # bits == offset >> κ, κ-aligned
            selector_sum += eq_hi
            block_eq_hi[b] = eq_hi
            # A TABLE's block streams no value here: the table sumcheck settles its
            # fingerprint from that table's column evaluations. Only the framework
            # blocks (boundary, memory, bytecode) still decompose.
            # A framework block's coordinates as pairs: its columns' values are the bus's framework pairs (pool slot k
            # is framework value k), the rest public.
            if BLOCK_TABLE[b] == NO_TABLE:
                for i in unroll(0, BLOCK_COORD_COUNT[b]):
                    ci = BLOCK_COORD_OFF[b] + i
                    if COORD_TYPE[ci] == COORD_KIND_CONST:
                        coord_c[ci] = COORD_CONST[ci]
                        coord_l[ci] = 0
                    if COORD_TYPE[ci] == COORD_KIND_COL:
                        coord_c[ci] = framework[GEN ** COORD_CLAIM_SLOT[ci]]
                        coord_l[ci] = framework[GEN ** (N_BUS_CLAIMS + COORD_CLAIM_SLOT[ci])]
                    if COORD_TYPE[ci] == COORD_KIND_GCOL:
                        coord_c[ci] = COORD_CONST[ci] * framework[GEN ** COORD_CLAIM_SLOT[ci]]
                        coord_l[ci] = COORD_CONST[ci] * framework[GEN ** (N_BUS_CLAIMS + COORD_CLAIM_SLOT[ci])]
                    if COORD_TYPE[ci] == COORD_KIND_INDEX:
                        if s == PULL_SIDE:
                            coord_c[ci] = block_index_mle[GEN ** (b - SIDE_BLOCK_START[PULL_SIDE])]
                        else:
                            coord_val = match(log(kappa_g), range(0, SIZE_BITS), lambda n: index_mle(zeta, n))
                            coord_c[ci] = coord_val
                            if s == PUSH_SIDE:
                                block_index_mle[GEN ** b] = coord_val
                        coord_l[ci] = 0
                    if COORD_TYPE[ci] == COORD_KIND_PUBLIC:
                        coord_c[ci] = 0
                        coord_l[ci] = 0
                        block_has_public = 1
                if const(block_has_public == 1):
                    public_eq += eq_hi
        selector_sums[s] = selector_sum
        public_eqs[s] = public_eq

    # ---- the totals (verify_bus_balance), pairs: what each tree's tables owe ----
    share_c = framework[GEN ** (2 * N_BUS_CLAIMS)]
    share_l = framework[GEN ** (2 * N_BUS_CLAIMS + 1)]
    tot_c = StackBuf(N_GKR_SIDES)
    tot_l = StackBuf(N_GKR_SIDES)
    beta_1 = beta + 1
    for s in unroll(0, N_GKR_SIDES):
        acc = 0
        acc_l = 0
        for b in unroll(SIDE_BLOCK_START[s], SIDE_BLOCK_START[s + 1]):
            if BLOCK_TABLE[b] == NO_TABLE:
                inner = 0
                inner_l = 0
                for i in unroll(0, BLOCK_COORD_COUNT[b]):
                    ci = BLOCK_COORD_OFF[b] + i
                    if const(COORD_TYPE[ci] != COORD_KIND_PUBLIC):
                        if s == COUNT_SIDE:
                            inner += coord_c[ci]
                            inner_l += coord_l[ci]
                        else:
                            inner += fp_w[GEN ** i] * coord_c[ci]
                            inner_l += fp_w[GEN ** i] * coord_l[ci]
                if s == COUNT_SIDE:
                    acc += block_eq_hi[b] * inner
                else:
                    acc += block_eq_hi[b] * (beta + inner)
                acc_l += block_eq_hi[b] * inner_l
        if const(s != COUNT_SIDE):
            acc += public_eqs[s] * share_c
            acc_l += public_eqs[s] * share_l
        if s == PULL_SIDE:
            acc += push_padding
        else:
            padding_sum = 0
            for t in unroll(0, N_TABLES):
                table_sum = 0
                for b in unroll(SIDE_BLOCK_START[s], SIDE_BLOCK_START[s + 1]):
                    if BLOCK_TABLE[b] == t:
                        if s == COUNT_SIDE:
                            coeff = 1
                        else:
                            coeff = beta_1
                        for i in unroll(0, BLOCK_COORD_COUNT[b]):
                            ci = BLOCK_COORD_OFF[b] + i
                            if const(COORD_PADDING[ci] != 0):
                                if s == COUNT_SIDE:
                                    coeff += COORD_PADDING[ci]
                                else:
                                    coeff += fp_w[GEN ** i] * COORD_PADDING[ci]
                        table_sum += block_eq_hi[b] * coeff
                padding_sum += pad_weight[t] * table_sum
            acc += padding_sum
            if s == PUSH_SIDE:
                push_padding = padding_sum
        acc += 1 + selector_sums[s]
        tot_c[s] = acc + leaves[GEN ** s]
        tot_l[s] = acc_l + leaves[GEN ** (N_GKR_TREES + s)]

    # ---- the table sumcheck ----
    # g^n hinted and pinned to the largest tau, as upstream's.
    g_zc_n = hint_witness("zc_tau_max")
    zc_is_a_tau = 1
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        assert log(g_zc_n / tau_g) < COUNT_BITS
        zc_is_a_tau *= g_zc_n + tau_g
    assert zc_is_a_tau == 0
    assert log(g_bus_mu / g_zc_n) < COUNT_BITS
    rate = StackBuf(8)
    fs_pack(rate, 0, bc_value, DS_OBSERVE)
    sp, zc_xi, cursor = fs_grind_squeeze(sp, rate, 1, cursor, tabs, XI_GRIND_BITS)
    zc_xi_pows = StackBuf(N_ETA_POWS)
    zc_xi_pows[0] = 1
    for k in unroll(1, N_ETA_POWS):
        zc_xi_pows[k] = zc_xi_pows[k - 1] * zc_xi
    target = 0
    target_l = 0
    for sd in unroll(0, N_GKR_SIDES):
        target += zc_xi_pows[ETA_FORM_BASE + sd] * tot_c[sd]
        target_l += zc_xi_pows[ETA_FORM_BASE + sd] * tot_l[sd]
    zc_rounds = HeapBuf((SIZE_BITS + 1) * ZKR_SLOTS)
    zc_cprod = HeapBuf(SIZE_BITS + 1)
    fs_store(zc_rounds, ZKR_FS, 1, sp)
    zc_rounds[GEN ** ZKR_CURSOR] = cursor
    zc_rounds[GEN ** ZKR_CLAIM] = target
    zc_rounds[GEN ** ZKR_CLAIM_L] = target_l
    zc_cprod[GEN ** 0] = 1
    zc_rk = HeapBuf(SIZE_BITS)
    for xk in mul_range(1, g_zc_n):
        rd = zc_rounds * xk ** ZKR_SLOTS
        ncur, nclaim, nclaim_l, rk = sumcheck_round4_zk(rd, rd[GEN ** ZKR_CURSOR], rd[GEN ** ZKR_CLAIM], rd[GEN ** ZKR_CLAIM_L], tabs)
        zc_rk[xk] = rk
        nxt = rd * GEN ** ZKR_SLOTS
        nxt[GEN ** ZKR_CURSOR] = ncur
        nxt[GEN ** ZKR_CLAIM] = nclaim
        nxt[GEN ** ZKR_CLAIM_L] = nclaim_l
        zc_cprod[xk * GEN] = zc_cprod[xk] * rk
    zc_last = zc_rounds * g_zc_n ** ZKR_SLOTS
    sp = zc_last[GEN ** ZKR_FS]
    rate = StackBuf(8)
    cursor = zc_last[GEN ** ZKR_CURSOR]
    claim = zc_last[GEN ** ZKR_CLAIM]
    claim_l = zc_last[GEN ** ZKR_CLAIM_L]
    zc_peq = HeapBuf(SIZE_BITS + 1)
    eq_prefix_chain_rev(zc_peq, chi, zc_rk, zeta1, g_zc_n)

    # ---- the column values, the rows, the terminal ----
    col_eval_words = cursor
    prod_c = StackBuf(ZK_TROWS)
    prod_l = StackBuf(ZK_TROWS)
    air_acc = 0
    air_l = 0
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        cc = StackBuf(TABLE_COLS_CAP)
        cl = StackBuf(TABLE_COLS_CAP)
        for pos in unroll(TABLE_COL_BASE[t], TABLE_COL_BASE[t] + TABLE_WIDTHS[t]):
            if pos % 4 == 0:
                if pos != 0:
                    sp = fs_perm(sp, rate, 4)
                    rate = StackBuf(8)
            e, el, cursor = zk_hidden(rate, pos % 4, cursor)
            cc[pos - TABLE_COL_BASE[t]] = e
            cl[pos - TABLE_COL_BASE[t]] = el
            col_l[GEN ** pos] = el
        ce = 0
        ce_l = 0
        if t == ZK_JUMP_TABLE:
            # jump_constraints: flag + cond * inv, then cond * (flag + 1), each product a row.
            r0 = ZK_TROW_OFF[t]
            z1, z1l = zk_mul(rows * GEN ** (ZK_ROW * r0), aux * GEN ** r0, cc[ZK_JUMP_COND], cl[ZK_JUMP_COND], cc[ZK_JUMP_INV], cl[ZK_JUMP_INV])
            z2, z2l = zk_mul(rows * GEN ** (ZK_ROW * (r0 + 1)), aux * GEN ** (r0 + 1), cc[ZK_JUMP_COND], cl[ZK_JUMP_COND], cc[ZK_JUMP_FLAG] + 1, cl[ZK_JUMP_FLAG])
            ce = zc_xi_pows[ETA_OFFSET[t]] * (cc[ZK_JUMP_FLAG] + z1) + zc_xi_pows[ETA_OFFSET[t] + 1] * z2
            ce_l = zc_xi_pows[ETA_OFFSET[t]] * (cl[ZK_JUMP_FLAG] + z1l) + zc_xi_pows[ETA_OFFSET[t] + 1] * z2l
        # The forms' products, push's then pull's, each a row.
        for r in unroll(ZK_FORM_OFF[t], ZK_FORM_END[t]):
            pc, pl = zk_mul(rows * GEN ** (ZK_ROW * r), aux * GEN ** r, cc[ZK_FORM_A[r]], cl[ZK_FORM_A[r]], cc[ZK_FORM_B[r]], cl[ZK_FORM_B[r]])
            prod_c[r] = pc
            prod_l[r] = pl
        # Each tree's form: sum_b eq_hi(b) (beta + sum_i w(i) coord_i), coord_i by its own terms (the count tree
        # unweighted, at beta = 0).
        for sd in unroll(0, N_GKR_SIDES):
            form = 0
            form_l = 0
            for b in unroll(SIDE_BLOCK_START[sd], SIDE_BLOCK_START[sd + 1]):
                if BLOCK_TABLE[b] == t:
                    inner = 0
                    inner_l = 0
                    for i in unroll(0, BLOCK_COORD_COUNT[b]):
                        ci = BLOCK_COORD_OFF[b] + i
                        cv = 0
                        cvl = 0
                        for j in unroll(0, COORD_TERM_COUNT[ci]):
                            tj = COORD_TERM_OFF[ci] + j
                            if TERM_TYPE[tj] == COORD_KIND_CONST:
                                cv += TERM_CONST[tj]
                            if TERM_TYPE[tj] == COORD_KIND_COL:
                                cv += cc[TERM_COL_A[tj]]
                                cvl += cl[TERM_COL_A[tj]]
                            if TERM_TYPE[tj] == COORD_KIND_GCOL:
                                cv += TERM_CONST[tj] * cc[TERM_COL_A[tj]]
                                cvl += TERM_CONST[tj] * cl[TERM_COL_A[tj]]
                            if TERM_TYPE[tj] == COORD_KIND_PROD:
                                cv += TERM_CONST[tj] * prod_c[ZK_TERM_ROW[tj]]
                                cvl += TERM_CONST[tj] * prod_l[ZK_TERM_ROW[tj]]
                        if sd == COUNT_SIDE:
                            inner += cv
                            inner_l += cvl
                        else:
                            inner += fp_w[GEN ** i] * cv
                            inner_l += fp_w[GEN ** i] * cvl
                    if sd == COUNT_SIDE:
                        form += block_eq_hi[b] * inner
                    else:
                        form += block_eq_hi[b] * (beta + inner)
                    form_l += block_eq_hi[b] * inner_l
            ce += zc_xi_pows[ETA_FORM_BASE + sd] * form
            ce_l += zc_xi_pows[ETA_FORM_BASE + sd] * form_l
        weight = zc_cprod[g_zc_n / tau_g] * zc_peq[tau_g]
        air_acc += weight * ce
        air_l += weight * ce_l
    # The terminal, a row: terminal == claim.
    zk_require_eq(rows * GEN ** (ZK_ROW * ZK_TROWS), air_acc + claim, air_l + claim_l)

    # ---- the public input's challenge (walk_core's step 5), the last column values waiting ----
    sp, rm = squeeze(sp, rate, (N_COL_EVALS + 3) % 4 + 1)
    return fs_ptr(sp), cursor, g_zc_n, rm, col_eval_words, rows * GEN ** (ZK_ROW * (ZK_TROWS + 1)), aux * GEN ** ZK_TROWS


def keccak_claims_zk(sp, words_c, words_l, weights):
    # `keccak_claims` over pairs: the table's output and input words' column values, c's and l's. Returns the sponge
    # and the input words' and the output words' pairs.
    no_rate = StackBuf(8)
    r_w = HeapBuf(KECCAK_WORD_BITS)
    for i in unroll(0, KECCAK_WORD_BITS):
        sp, r = squeeze(sp, no_rate, 0)
        r_w[GEN ** i] = r
    lows = StackBuf(2 ** (WORD_LOW_BITS + 1) - 2)
    eqtree_frame(r_w, lows, WORD_LOW_BITS, 2 ** WORD_LOW_BITS)
    r_a = r_w[GEN ** WORD_LOW_BITS]
    r_b = r_w[GEN ** (WORD_LOW_BITS + 1)]
    quarters = StackBuf(4)
    quarters[0] = (1 + r_a) * (1 + r_b)
    quarters[1] = r_a * (1 + r_b)
    quarters[2] = (1 + r_a) * r_b
    quarters[3] = r_a * r_b
    out_c = 0
    out_l = 0
    in_c = 0
    in_l = 0
    for q in unroll(0, 4):
        part = 0
        part_l = 0
        used = 0
        for w in unroll(0, KECCAK_OUT_WORDS):
            if const(w // WORD_QUARTER == q):
                used = 1
                low = lows[WORD_LOW_OFF + w % WORD_QUARTER]
                weights[GEN ** w] = quarters[q] * low
                part += low * words_c[GEN ** w]
                part_l += low * words_l[GEN ** w]
        if const(used == 1):
            out_c += quarters[q] * part
            out_l += quarters[q] * part_l
        part = 0
        part_l = 0
        used = 0
        for v in unroll(0, KECCAK_IN_WORDS):
            if const((KECCAK_INPUT_BASE + v) // WORD_QUARTER == q):
                used = 1
                low = lows[WORD_LOW_OFF + (KECCAK_INPUT_BASE + v) % WORD_QUARTER]
                weights[GEN ** (KECCAK_OUT_WORDS + v)] = quarters[q] * low
                part += low * words_c[GEN ** (KECCAK_OUT_WORDS + v)]
                part_l += low * words_l[GEN ** (KECCAK_OUT_WORDS + v)]
        if const(used == 1):
            in_c += quarters[q] * part
            in_l += quarters[q] * part_l
    return fs_ptr(sp), in_c, in_l, out_c, out_l


def keccak_layer_zk(sp, p0, p1, cursor, y_g, step_g, rem_g, claim, out, val_c, val_l, iota, tabs, rows, aux, nonce_at, first: Const):
    # `keccak_layer` over pairs (verifier::keccak::verify_layer over GuestValue): the product polynomial, the rounds
    # and t hidden, the claim's value the pair (val_c, val_l). Its rows from `rows`: the product check, then
    # (t1 + kappa) t2 and the terminal. Returns the sponge, the cursor and the next claim's value.
    rate = StackBuf(8)
    if first == 1:
        rate[0] = p0
        rate[1] = p1
    readers = StackBuf(KECCAK_PROJ_CELLS)
    for i in unroll(0, KECCAK_PACK):
        readers[i] = claim[GEN ** (KC_MU + i)]
    for t in unroll(0, len(KECCAK_PROJ_A)):
        readers[KECCAK_PACK + t] = readers[KECCAK_PROJ_A[t]] + readers[KECCAK_PROJ_B[t]]
    product = StackBuf(KECCAK_PROD_BITS)
    product_l = StackBuf(KECCAK_PROD_BITS)
    projected = 0
    projected_l = 0
    for pos in unroll(first, first + KECCAK_PROD_BITS):
        product[pos - first] = cursor[GEN ** (pos - first)]
        coefficient = product[pos - first]
        coefficient_l = cursor[GEN ** (ZK_STREAM_CAP + pos - first)]
        product_l[pos - first] = coefficient_l
        if pos % 4 == 0:
            if pos != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        fs_pack(rate, pos % 4, coefficient, DS_OBSERVE)
        projected += readers[KECCAK_PROJ_OUT[pos - first]] * coefficient
        projected_l += readers[KECCAK_PROJ_OUT[pos - first]] * coefficient_l
    cursor = cursor * GEN ** KECCAK_PROD_BITS
    zk_require_eq(rows, projected + iota * claim[GEN ** KC_KAPPA] + val_c, projected_l + val_l)
    # The grind's nonce, the one word of the hidden section that is not hidden: where it lies, for `zk_check_phis`.
    nonce_at[GEN ** 0] = cursor
    sp, s, cursor = fs_grind_squeeze(sp, rate, (first + KECCAK_PROD_BITS + 3) % 4 + 1, cursor, tabs, KECCAK_S_GRIND_BITS)
    s_powers = StackBuf(KECCAK_FAC_DEG)
    s_powers[0] = 1
    s_powers[1] = s
    for b in unroll(2, KECCAK_FAC_DEG):
        s_powers[b] = s_powers[b - 1] * s
    factors = StackBuf(KECCAK_EMB_CELLS)
    for f in unroll(0, KECCAK_FAC_N):
        acc = 0
        for t in unroll(KECCAK_FAC_START[f], KECCAK_FAC_START[f + 1]):
            acc += s_powers[KECCAK_FAC_IDX[t]]
        factors[f] = acc
    for t in unroll(0, len(KECCAK_EMB_A)):
        factors[KECCAK_FAC_N + t] = factors[KECCAK_EMB_A[t]] * factors[KECCAK_EMB_B[t]]
    kappa = 0
    for i in unroll(0, KECCAK_PACK):
        out[GEN ** (KC_MU + i)] = factors[KECCAK_EMB_OUT[i]]
        kappa += factors[KECCAK_EMB_OUT[i]]
    out[GEN ** KC_KAPPA] = kappa
    value = product[KECCAK_PROD_BITS - 1]
    value_l = product_l[KECCAK_PROD_BITS - 1]
    for k in unroll(1, KECCAK_PROD_BITS):
        value = value * s + product[KECCAK_PROD_BITS - 1 - k]
        value_l = value_l * s + product_l[KECCAK_PROD_BITS - 1 - k]
    # The pack and the segment: upstream's rounds, KR_STEP a loop step then the rest, the claim a pair.
    prev_point = claim[GEN ** KC_POINT]
    point = HeapBuf(y_g)
    rounds = HeapBuf((KR_SLOTS + 1) * KR_CAP)
    fs_store(rounds, KR_FS, KR_CAP, sp)
    rounds[GEN ** (KR_CURSOR * KR_CAP)] = cursor
    rounds[GEN ** (KR_CLAIM * KR_CAP)] = value
    rounds[GEN ** (KR_SLOTS * KR_CAP)] = value_l
    for xs in mul_range(1, step_g):
        rd = rounds * xs
        pp = prev_point * xs ** KR_STEP
        pt = point * xs ** KR_STEP
        round_sp = rd[GEN ** (KR_FS * KR_CAP)]
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        run = rd[GEN ** (KR_CLAIM * KR_CAP)]
        run_l = rd[GEN ** (KR_SLOTS * KR_CAP)]
        for q in unroll(0, KR_STEP):
            r_eq = pp[GEN ** q]
            rate = StackBuf(8)
            g_1, g_1l, cur_i = zk_hidden(rate, 0, cur_i)
            g_2, g_2l, cur_i = zk_hidden(rate, 1, cur_i)
            round_sp, challenge, cur_i = fs_grind_squeeze(round_sp, rate, 2, cur_i, tabs, ROUND3_GRIND_BITS)
            pt[GEN ** q] = challenge
            gap = r_eq + challenge
            sq = r_eq + challenge * challenge
            run = run + gap * g_1 + sq * g_2
            run_l = run_l + gap * g_1l + sq * g_2l
        nxt = rd * GEN
        fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = run
        nxt[GEN ** (KR_SLOTS * KR_CAP)] = run_l
    rem_rounds = rounds * step_g
    rem_prev = prev_point * step_g ** KR_STEP
    rem_point = point * step_g ** KR_STEP
    for x1 in mul_range(1, rem_g):
        rd = rem_rounds * x1
        r_eq = rem_prev[x1]
        round_sp = rd[GEN ** (KR_FS * KR_CAP)]
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        rate = StackBuf(8)
        g_1, g_1l, cur_i = zk_hidden(rate, 0, cur_i)
        g_2, g_2l, cur_i = zk_hidden(rate, 1, cur_i)
        round_sp, challenge, cur_i = fs_grind_squeeze(round_sp, rate, 2, cur_i, tabs, ROUND3_GRIND_BITS)
        rem_point[x1] = challenge
        gap = r_eq + challenge
        sq = r_eq + challenge * challenge
        nxt = rd * GEN
        fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = rd[GEN ** (KR_CLAIM * KR_CAP)] + gap * g_1 + sq * g_2
        nxt[GEN ** (KR_SLOTS * KR_CAP)] = rd[GEN ** (KR_SLOTS * KR_CAP)] + gap * g_1l + sq * g_2l
    last = rem_rounds * rem_g
    sp = last[GEN ** (KR_FS * KR_CAP)]
    cursor = last[GEN ** (KR_CURSOR * KR_CAP)]
    value = last[GEN ** (KR_CLAIM * KR_CAP)]
    value_l = last[GEN ** (KR_SLOTS * KR_CAP)]
    local = HeapBuf(KECCAK_LOCAL_BITS)
    for i in unroll(0, KECCAK_LOCAL_BITS):
        rate = StackBuf(8)
        c0, c0l, cursor = zk_hidden(rate, 0, cursor)
        c2, c2l, cursor = zk_hidden(rate, 1, cursor)
        c3, c3l, cursor = zk_hidden(rate, 2, cursor)
        sp, challenge, cursor = fs_grind_squeeze(sp, rate, 3, cursor, tabs, ROUND3_GRIND_BITS)
        local[GEN ** i] = challenge
        challenge1 = 1 + challenge
        value = c0 + challenge * (value + challenge1 * (c2 + challenge1 * c3))
        value_l = c0l + challenge * (value_l + challenge1 * (c2l + challenge1 * c3l))
    rate = StackBuf(8)
    t0, t0l, cursor = zk_hidden(rate, 0, cursor)
    t1, t1l, cursor = zk_hidden(rate, 1, cursor)
    t2, t2l, cursor = zk_hidden(rate, 2, cursor)
    f_lanes = StackBuf(2 ** (KECCAK_LANE_BITS + 1) - 2)
    eqtree_frame(local * GEN ** KECCAK_Z_BITS, f_lanes, KECCAK_LANE_BITS, KECCAK_LANES)
    prev_lanes = claim[GEN ** KC_LANES]
    weight_at_local = StackBuf(1)
    if first == 1:
        low = 1
        for t in unroll(0, 4):
            low *= 1 + local[GEN ** t] * (1 + GEN ** (2 ** t))
        z4 = local[GEN ** 4]
        z5 = local[GEN ** 5]
        z41 = 1 + z4
        z51 = 1 + z5
        blocks = StackBuf(5)
        blocks[0] = 0
        blocks[1] = z41 * z51
        blocks[2] = blocks[1] + GEN ** 16 * (z4 * z51)
        blocks[3] = blocks[2] + GEN ** 32 * (z41 * z5)
        blocks[4] = blocks[3] + GEN ** 48 * (z4 * z5)
        lanes_eq = 0
        for lane in unroll(0, KECCAK_LANES):
            lanes_eq += f_lanes[LANE_OFF + lane] * prev_lanes[GEN ** lane]
        weight_at_local[0] = low * owin_total(lanes_eq * blocks[4], prev_lanes, f_lanes, LANE_OFF, blocks, 16)
    else:
        shifts = StackBuf(64)
        keccak_shifts_eq(claim[GEN ** KC_LOCAL], local, shifts)
        weight_at_local[0] = keccak_form(prev_lanes, shifts, f_lanes, LANE_OFF)
    # (t0 kappa + (t1 + kappa) t2) w == value: the product, then the terminal, each a row.
    z, zl = zk_mul(rows * GEN ** ZK_ROW, aux, t1 + kappa, t1l, t2, t2l)
    w = weight_at_local[0]
    zk_require_eq(rows * GEN ** (2 * ZK_ROW), (t0 * kappa + z) * w + value, (t0l * kappa + zl) * w + value_l)
    sp, beta, cursor = fs_grind_squeeze(sp, rate, 3, cursor, tabs, KECCAK_BETA_GRIND_BITS)
    out[GEN ** KC_POINT] = point
    out[GEN ** KC_LOCAL] = local
    lanes = HeapBuf(KECCAK_LANES)
    for y in unroll(0, 5):
        for x in unroll(0, 5):
            lanes[GEN ** (x + 5 * y)] = f_lanes[LANE_OFF + x + 5 * y] + beta * (f_lanes[LANE_OFF + (x + 4) % 5 + 5 * y] + beta * f_lanes[LANE_OFF + (x + 3) % 5 + 5 * y])
    out[GEN ** KC_LANES] = lanes
    slices = StackBuf(2 ** KECCAK_Z_BITS - 2)
    eqtree_frame(local, slices, KECCAK_Z_BITS - 1, 2 ** (KECCAK_Z_BITS - 1))
    top = local[GEN ** (KECCAK_Z_BITS - 1)]
    top1 = 1 + top
    flips = HeapBuf(KECCAK_IOTA_BITS)
    for i in unroll(0, KECCAK_IOTA_BITS):
        flipped = lanes[GEN ** KECCAK_PI[0]] * slice_weight(slices, top, top1, (2 ** i - 1 + KECCAK_RHO[0]) % 64)
        for y in unroll(0, 5):
            flipped += lanes[GEN ** KECCAK_PI[1 + 5 * y]] * slice_weight(slices, top, top1, (2 ** i - 1 + KECCAK_RHO[1 + 5 * y]) % 64)
            flipped += lanes[GEN ** KECCAK_PI[4 + 5 * y]] * slice_weight(slices, top, top1, (2 ** i + KECCAK_RHO[4 + 5 * y]) % 64)
        flips[GEN ** i] = flipped
    out[GEN ** KC_FLIPS] = flips
    return fs_ptr(sp), cursor, t0 + beta * (t1 + beta * t2), t0l + beta * (t1l + beta * t2l)


def keccak_plain_rounds_zk(sp, cursor, value, value_l, point, tabs, n: Const):
    # `keccak_plain_rounds` on hidden coefficients.
    for i in unroll(0, n):
        rate = StackBuf(8)
        c0, c0l, cursor = zk_hidden(rate, 0, cursor)
        c2, c2l, cursor = zk_hidden(rate, 1, cursor)
        sp, challenge, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, ROUND2_GRIND_BITS)
        point[GEN ** i] = challenge
        value = c0 + challenge * (value + c2 + challenge * c2)
        value_l = c0l + challenge * (value_l + c2l + challenge * c2l)
    return fs_ptr(sp), cursor, value, value_l


def slice_weights_zk(slices, last, last_point, opened, first_words, segment, weights, slot, pack_g, gamma, z_vals):
    # The opening check's left side on one coordinate of the slices (upstream's `verify_keccak`, its end): linear in
    # the slices with public weights, so run once on the c's and once on the l's.
    seg_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(segment, seg_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    slot_tree = StackBuf(2 ** (QKECCAK_SLOT_LOG + 1) - 2)
    eqtree_frame(slot, slot_tree, QKECCAK_SLOT_LOG, KECCAK_SLOTS_USED)
    last_seg = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(last_point * pack_g, last_seg, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    in_lanes = StackBuf(KECCAK_LANES)
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS):
            lane_acc += last_seg[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * m + lane]
        in_lanes[lane] = lane_acc
    last_local = last[GEN ** KC_LOCAL]
    level = StackBuf(64)
    for z in unroll(0, BASE_FIELD_BITS):
        level[z] = slices[GEN ** z]
    for t in unroll(0, KECCAK_Z_BITS):
        folded = StackBuf(64)
        fold_shifts(level, folded, last_local[GEN ** t], t)
        level = folded
    shifts = level
    low_tree = StackBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree_frame(z_vals, low_tree, KECCAK_PACK_LOG, KECCAK_PACK)
    mu_at_low = 0
    for i in unroll(0, KECCAK_PACK):
        mu_at_low += low_tree[2 ** KECCAK_PACK_LOG - 2 + i] * last[GEN ** (KC_MU + i)]
    on_inputs = mu_at_low * opened[GEN ** OPEN_EQ_PACK] * keccak_form(last[GEN ** KC_LANES], shifts, in_lanes, 0)
    prefix = StackBuf(9)
    prefix[0] = 0
    for j in unroll(0, 8):
        byte = slices[GEN ** (8 * j + 7)]
        for u in unroll(1, 8):
            byte = byte * GEN + slices[GEN ** (8 * j + 7 - u)]
        if j == 0:
            prefix[1] = byte
        else:
            prefix[j + 1] = prefix[j] + GEN ** (8 * j) * byte
    out_lanes = StackBuf(KECCAK_LANES)
    lane_words = 0
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS - 1):
            lane_acc += seg_tree[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * (1 + m) + lane]
        out_lanes[lane] = lane_acc
        lane_words += lane_acc * first_words[GEN ** lane]
    total = owin_total(lane_words * prefix[8], first_words, out_lanes, 0, prefix, 8)
    in_weights = weights * GEN ** KECCAK_OUT_WORDS
    flags = 0
    for v in unroll(0, KECCAK_N_FLAGS):
        flags += in_weights[GEN ** v] * slices[GEN ** v]
    inputs = slot_tree[SLOT_OFF + KECCAK_FLAG_SLOT] * flags
    for g in unroll(0, len(KECCAK_IWIN_FROM)):
        coef = 0
        for e in unroll(KECCAK_IWIN_START[g], KECCAK_IWIN_START[g + 1]):
            coef += in_weights[GEN ** KECCAK_IWIN_WORD[e]] * slot_tree[SLOT_OFF + KECCAK_IWIN_SLOT[e]]
        inputs += (coef * KECCAK_IWIN_SCALE[g]) * (prefix[KECCAK_IWIN_END[g] // 8] + prefix[KECCAK_IWIN_FROM[g] // 8])
    return on_inputs + opened[GEN ** OPEN_EQ_INST] * gamma * (total + gamma * inputs)


def verify_keccak_zk(sp, cursor, tau_g, rho, weights, in_c, in_l, out_c, out_l, z_vals, slices, slices_l, tabs, rows, aux, nonce_at):
    # `verify_keccak` over pairs (verifier::keccak::verify_keccak over GuestValue): the committed outputs' value, the
    # layers' messages, the opening's rounds and the 64 slices hidden. Its rows from `rows`: ZK_KLAYER_ROWS a layer,
    # then the opening's check; an auxiliary value a layer. The slices' c's into `slices`, their l's into `slices_l`;
    # each layer's grind nonce's word into `nonce_at`.
    no_rate = StackBuf(8)
    pack_g = tau_g * INV_GEN ** KECCAK_PACK_LOG
    y_g = pack_g * GEN ** KECCAK_SEG_LOG
    y_bits = StackBuf(5)
    hint_decompose_bits_exponent(y_bits, y_g, 5)
    for j in unroll(0, 5):
        bit = y_bits[j]
        y_bits[j] = bit * bit
    step_g = GEN ** 0
    for j in unroll(KR_STEP_LOG, 5):
        step_g *= 1 + y_bits[j] * (1 + GEN ** (2 ** (j - KR_STEP_LOG)))
    rem_g = GEN ** 0
    for j in unroll(0, KR_STEP_LOG):
        rem_g *= 1 + y_bits[j] * (1 + GEN ** (2 ** j))
    assert step_g ** KR_STEP * rem_g == y_g
    rounds = HeapBuf((pack_g * GEN) ** ZK_OPEN_SLOTS)
    point = rho * GEN ** KECCAK_PACK_LOG
    nonce_rate = StackBuf(8)
    segment = point * pack_g
    sp, r, cursor = fs_grind_squeeze(sp, nonce_rate, 0, cursor, tabs, KECCAK_SEG_GRIND_BITS)
    segment[GEN ** 0] = r
    for i in unroll(1, KECCAK_SEG_LOG):
        sp, r = squeeze(sp, no_rate, 0)
        segment[GEN ** i] = r
    value_rate = StackBuf(8)
    committed, committed_l, cursor = zk_hidden(value_rate, 0, cursor)
    fs0 = fs_ptr(sp)
    claims = HeapBuf((KECCAK_DEPTH + 1) * KC_SIZE)
    claims[GEN ** KC_KAPPA] = 1
    claims[GEN ** KC_POINT] = point
    mu_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree(rho, mu_tree, KECCAK_PACK_LOG)
    for i in unroll(0, KECCAK_PACK):
        claims[GEN ** (KC_MU + i)] = mu_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)]
    first_words = weights
    claims[GEN ** KC_LANES] = first_words
    seg_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(segment, seg_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    out_seg = seg_tree[2 ** KECCAK_SEG_LOG - 2 + KECCAK_SEGMENTS - 1]
    val_c = committed + out_seg * out_c
    val_l = committed_l + out_seg * out_l
    for step in unroll(0, KECCAK_DEPTH):
        claim = claims * GEN ** (step * KC_SIZE)
        if step == 0:
            segment_tree = seg_tree
        else:
            claim_point = claim[GEN ** KC_POINT]
            segment_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
            eqtree_frame(claim_point * pack_g, segment_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
        flips = StackBuf(KECCAK_IOTA_BITS)
        for i in unroll(0, KECCAK_IOTA_BITS):
            used = 0
            for t in unroll(KECCAK_IOTA_START[KECCAK_SEGMENTS * step], KECCAK_IOTA_START[KECCAK_SEGMENTS * step + KECCAK_SEGMENTS]):
                if const(KECCAK_IOTA_IDX[t] == i):
                    used = 1
            if const(used == 1):
                if step == 0:
                    bit_weight = first_words[GEN ** 0]
                    for k in unroll(0, len(KECCAK_OWIN_WORD)):
                        if const(KECCAK_OWIN_LANE[k] == 0):
                            if const(KECCAK_OWIN_FROM[k] // 2 ** i == 0):
                                if const((2 ** i - 1) // KECCAK_OWIN_END[k] == 0):
                                    bit_weight += first_words[GEN ** KECCAK_OWIN_WORD[k]] * KECCAK_OWIN_SCALE[k]
                    flips[i] = bit_weight * GEN ** (2 ** i - 1)
                else:
                    claim_flips = claim[GEN ** KC_FLIPS]
                    flips[i] = claim_flips[GEN ** i]
        iota = 0
        for m in unroll(0, KECCAK_SEGMENTS):
            flipped = 0
            for t in unroll(KECCAK_IOTA_START[KECCAK_SEGMENTS * step + m], KECCAK_IOTA_START[KECCAK_SEGMENTS * step + m + 1]):
                flipped += flips[KECCAK_IOTA_IDX[t]]
            iota += segment_tree[2 ** KECCAK_SEG_LOG - 2 + m] * flipped
        lrows = rows * GEN ** (ZK_ROW * ZK_KLAYER_ROWS * step)
        if step == 0:
            fs0, cursor, val_c, val_l = keccak_layer_zk(fs0, value_rate[0], value_rate[1], cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, val_c, val_l, iota, tabs, lrows, aux * GEN ** step, nonce_at * GEN ** step, 1)
        else:
            fs0, cursor, val_c, val_l = keccak_layer_zk(fs0, 0, 0, cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, val_c, val_l, iota, tabs, lrows, aux * GEN ** step, nonce_at * GEN ** step, 0)
    # ---- the opening ----
    last = claims * GEN ** (KECCAK_DEPTH * KC_SIZE)
    sp, gamma, cursor = fs_grind_squeeze(fs0, no_rate, 0, cursor, tabs, KECCAK_BETA_GRIND_BITS)
    value = val_c + gamma * (committed + gamma * in_c)
    value_l = val_l + gamma * (committed_l + gamma * in_l)
    fs0, cursor, value, value_l = keccak_plain_rounds_zk(fs_ptr(sp), cursor, value, value_l, z_vals, tabs, KECCAK_PACK_LOG)
    eq_low = 1 + rho[GEN ** 0] + z_vals[GEN ** 0]
    for i in unroll(1, KECCAK_PACK_LOG):
        eq_low *= 1 + rho[GEN ** i] + z_vals[GEN ** i]
    last_point = last[GEN ** KC_POINT]
    z_pack = z_vals * GEN ** KECCAK_PACK_LOG
    rounds[GEN ** ROUND_FS] = fs0
    rounds[GEN ** ROUND_CURSOR] = cursor
    rounds[GEN ** ROUND_CLAIM] = value
    rounds[GEN ** ZK_OPEN_CLAIM_L] = value_l
    rounds[GEN ** OPEN_EQ_PACK] = 1
    rounds[GEN ** OPEN_EQ_INST] = eq_low
    for xt in mul_range(1, pack_g):
        rd = rounds * xt ** ZK_OPEN_SLOTS
        round_sp = rd[GEN ** ROUND_FS]
        cur = rd[GEN ** ROUND_CURSOR]
        rate = StackBuf(8)
        c0, c0l, cur = zk_hidden(rate, 0, cur)
        c2, c2l, cur = zk_hidden(rate, 1, cur)
        round_sp, challenge, cur = fs_grind_squeeze(round_sp, rate, 2, cur, tabs, ROUND2_GRIND_BITS)
        z_pack[xt] = challenge
        challenge1 = 1 + challenge
        rd_next = rd * GEN ** ZK_OPEN_SLOTS
        fs_store(rd_next, ROUND_FS, 1, round_sp)
        rd_next[GEN ** ROUND_CURSOR] = cur
        rd_next[GEN ** ROUND_CLAIM] = c0 + challenge * (rd[GEN ** ROUND_CLAIM] + challenge1 * c2)
        rd_next[GEN ** ZK_OPEN_CLAIM_L] = c0l + challenge * (rd[GEN ** ZK_OPEN_CLAIM_L] + challenge1 * c2l)
        rd_next[GEN ** OPEN_EQ_PACK] = rd[GEN ** OPEN_EQ_PACK] * (challenge1 + last_point[xt])
        rd_next[GEN ** OPEN_EQ_INST] = rd[GEN ** OPEN_EQ_INST] * (challenge1 + point[xt])
    opened = rounds * pack_g ** ZK_OPEN_SLOTS
    slot = z_vals * tau_g
    sp, cursor, value, value_l = keccak_plain_rounds_zk(opened[GEN ** ROUND_FS], opened[GEN ** ROUND_CURSOR], opened[GEN ** ROUND_CLAIM], opened[GEN ** ZK_OPEN_CLAIM_L], slot, tabs, QKECCAK_SLOT_LOG)
    rate = StackBuf(8)
    for z in unroll(0, BASE_FIELD_BITS):
        if z % 4 == 0:
            if z != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        w, wl, cursor = zk_hidden(rate, z % 4, cursor)
        slices[GEN ** z] = w
        slices_l[GEN ** z] = wl
    sp = fs_perm(sp, rate, 4)
    lhs = slice_weights_zk(slices, last, last_point, opened, first_words, segment, weights, slot, pack_g, gamma, z_vals)
    lhs_l = slice_weights_zk(slices_l, last, last_point, opened, first_words, segment, weights, slot, pack_g, gamma, z_vals)
    zk_require_eq(rows * GEN ** (ZK_ROW * ZK_KLAYER_ROWS * KECCAK_DEPTH), lhs + value, lhs_l + value_l)
    return fs_ptr(sp), cursor


def ring_rows_zk(slices, slices_l, map_challenges, coefs, rows, aux):
    # verifier::ring_switch::ring_target over pairs: B_k = c_k^(2^-k) S(x^(2^-k)), S(y) = sum_i y^i s_i, then
    # T = sum_k B_k^(2^k) by Horner in squarings from k = 63, each square a row: row j squares t_j = sq_(j-1) +
    # B_(63-j) (t_0 = B_63). The B_k enter the rows only linearly, so a row stores t_j's auxiliary part sq_(j-1)
    # alone and the row fold (`zk_row_fold`) adds the B_k's share, sum_i s_i Omega_i, in one public pass
    # (doc/zk-aggregation.md, section 4.3). c_k = f_p g_b^(2^(8p)), k = 8p + b, so c_k^(2^-k) =
    # f_p^(2^-k) g_b^(2^-b): the roots f_p^(2^-(8p + 7)) and g_b^(2^-b) are hinted (`zk_ring_roots`) and squared
    # forward to f_p and g_b, f_p's chain passing f_p^(2^-k) for its eight k; they land in `coefs`. Returns T's
    # pair, sq_62 + B_0.
    roots = StackBuf(2 * RING_MAP_WIDTH)
    hint_witness(roots, "zk_ring_roots")
    gi = StackBuf(RING_MAP_WIDTH)
    for b in unroll(0, RING_MAP_WIDTH):
        v = roots[RING_MAP_WIDTH + b]
        gi[b] = v
        for j in unroll(0, b):
            v = v * v
        assert v == map_challenges[GEN ** (RING_MAP_WIDTH + b)]
    for p in unroll(0, RING_MAP_WIDTH):
        v = roots[p]
        for j in unroll(0, RING_MAP_WIDTH * p + RING_MAP_WIDTH - 1):
            if const(j // RING_MAP_WIDTH == 0):
                coefs[GEN ** (RING_MAP_WIDTH * p + RING_MAP_WIDTH - 1 - j)] = v * gi[RING_MAP_WIDTH - 1 - j]
            v = v * v
        if p == 0:
            coefs[GEN ** 0] = v * gi[0]
        assert v == map_challenges[GEN ** p]
    # B_0 = c_0 S(x), on both coordinates.
    acc = slices[GEN ** (BASE_FIELD_BITS - 1)]
    acc_l = slices_l[GEN ** (BASE_FIELD_BITS - 1)]
    for i in unroll(1, BASE_FIELD_BITS):
        acc = acc * ZK_RING_Y[0] + slices[GEN ** (BASE_FIELD_BITS - 1 - i)]
        acc_l = acc_l * ZK_RING_Y[0] + slices_l[GEN ** (BASE_FIELD_BITS - 1 - i)]
    p_c = 0
    p_l = 0
    for j in unroll(0, ZK_RING_ROWS):
        p_c, p_l = zk_mul(rows * GEN ** (ZK_ROW * j), aux * GEN ** j, p_c, p_l, p_c, p_l)
    c0 = coefs[GEN ** 0]
    return p_c + acc * c0, p_l + acc_l * c0


# ===================================== the auxiliary values =====================================
# The proof sends the auxiliary values' constants after the walk, one scalar each. The walk read them early, through
# the aux pointer (`stream * aux_at`); here the main cursor must reach that very section and absorb it, word for word,
# up to where the walk's aux pointer stopped. Then the outer Spartan's first challenge.


def zk_aux_section(fs0, cursor, aux_start, aux_end, tabs):
    # The aux section: the cursor at aux_start, then n = 4 q + k scalars (1 <= k <= 4, q and k hinted, pinned by
    # aux_end), absorbed four a permutation, the last k waiting; then tau's grind and first challenge. Returns the
    # sponge, that challenge and the cursor.
    assert cursor == aux_start
    counts = StackBuf(2)
    hint_witness(counts, "zk_aux_groups")
    q_g = counts[0]
    k_sel = counts[1]
    assert log(k_sel) < 4
    absorb = HeapBuf(q_g * GEN)
    absorb[GEN ** 0] = fs0
    for x in mul_range(1, q_g):
        rate = StackBuf(8)
        cur = cursor * x ** 4
        v0, c1 = fs_next(rate, 0, cur)
        v1, c2 = fs_next(rate, 1, c1)
        v2, c3 = fs_next(rate, 2, c2)
        v3, c4 = fs_next(rate, 3, c3)
        st = fs_perm(absorb[x], rate, 4)
        absorb[x * GEN] = fs_ptr(st)
    tail = cursor * q_g ** 4
    sp, first, after = match(log(k_sel), range(0, 4), lambda k: zk_aux_tail(absorb[q_g], tail, aux_end, tabs, k + 1))
    return sp, first, after


def zk_aux_tail(fs0, cursor, aux_end, tabs, k: Const):
    rate = StackBuf(8)
    for j in unroll(0, k):
        v, cursor = fs_next(rate, j, cursor)
    assert cursor == aux_end
    sp, first, cursor = fs_grind_squeeze(fs0, rate, k, cursor, tabs, ZK_TAU_GRIND)
    return fs_ptr(sp), first, cursor


# ====================================== the outer Spartan ======================================
# verifier::zk::spartan::verify, in the clear, for ZK_SPARTAN_L = log2 of the rows' padded count (the record's rows
# and the two dummy rows): tau, the mask's sum, alpha, the rounds (each sends c1, c2; c0 follows from the claim and
# tau's eq factor), the final sides (a, b, c) and gamma.


def spartan_zk(fs0, tau_first, cursor, tau, r):
    # Returns the sponge, the cursor, the row claim's value a + gamma (b + gamma c), the mask claim's value and gamma;
    # tau and the point r are written.
    sp = squeeze_point_from(fs0, tau_first, tau, ZK_SPARTAN_L)
    rate = StackBuf(8)
    mask_sum, cursor = fs_next(rate, 0, cursor)
    sp, alpha = squeeze(sp, rate, 1)
    claim = alpha * mask_sum
    for i in unroll(0, ZK_SPARTAN_L):
        rate = StackBuf(8)
        c1, cursor = fs_next(rate, 0, cursor)
        c2, cursor = fs_next(rate, 1, cursor)
        c0 = claim + tau[GEN ** i] * (c1 + c2)
        sp, ri = squeeze(sp, rate, 2)
        r[GEN ** i] = ri
        claim = c0 + ri * (c1 + ri * c2)
    rate = StackBuf(8)
    a, cursor = fs_next(rate, 0, cursor)
    b, cursor = fs_next(rate, 1, cursor)
    c, cursor = fs_next(rate, 2, cursor)
    sp, gamma = squeeze(sp, rate, 3)
    mask = (claim + a * b + c) / alpha
    return fs_ptr(sp), cursor, a + gamma * (b + gamma * c), mask, gamma


# ======================================== the row fold ========================================
# zk::guest's row fold: sum_rho eq(r, rho) (A + gamma B + gamma^2 C) over the record's rows, on both coordinates:
# the constants into the row claim's value, the linear parts into its weight. A block of ZK_FOLD_BLOCK rows shares
# eq's high factor; a row costs four products for its sides and two for eq. The ring switch's rows hold their
# squares' auxiliary parts only (`ring_rows_zk`), so the fold adds the B_k's share: row j's t_j carries B_(63 - j)
# into A and B, weight w_k = eq(r, ring + 63 - k) (1 + gamma) c_k, and sum_k w_k B_k = sum_i s_i Omega_i with
# Omega_i = sum_k w_k y_k^i (`ZK_RING_YPOW`, public): one pass of 63 x 64 products by constants, then two dot
# products, instead of 64 evaluations on both coordinates.


def zk_row_fold(rows, n_rows_g, r, gamma, ring_at, coefs, slices, slices_l):
    # Returns (constant, linear). rows: the rows run, n_rows_g = g^(its rows); ring_at: g^(the first ring row).
    # Zero rows to the block's end; the count of blocks is pinned by n_rows.
    counts = StackBuf(2)
    hint_witness(counts, "zk_fold_blocks")
    blocks_g = counts[0]
    pad_g = counts[1]
    e_tab = HeapBuf(blocks_g ** ZK_FOLD_BLOCK)
    acc = HeapBuf((blocks_g * GEN) ** 2)
    eq_lo = HeapBuf(GEN ** ZK_FOLD_BLOCK)
    eq_hi = HeapBuf(GEN ** (2 ** (ZK_SPARTAN_L - ZK_FOLD_LO)))
    zk_eq_table(eq_lo, r, ZK_FOLD_LO, 0)
    zk_eq_table(eq_hi, r, ZK_SPARTAN_L - ZK_FOLD_LO, ZK_FOLD_LO)
    assert log(pad_g) < ZK_FOLD_BLOCK
    assert n_rows_g * pad_g == blocks_g ** ZK_FOLD_BLOCK
    assert log(blocks_g) < 2 ** (ZK_SPARTAN_L - ZK_FOLD_LO) + 1
    tail = rows * n_rows_g ** ZK_ROW
    for x in mul_range(1, pad_g):
        cell = tail * x ** ZK_ROW
        for c in unroll(0, ZK_ROW):
            cell[GEN ** c] = 0
    acc[GEN ** 0] = 0
    acc[GEN ** 1] = 0
    gamma2 = gamma * gamma
    for xb in mul_range(1, blocks_g):
        block = rows * xb ** (ZK_ROW * ZK_FOLD_BLOCK)
        hi = eq_hi[xb]
        sum_c = 0
        sum_l = 0
        for j in unroll(0, ZK_FOLD_BLOCK):
            row = block * GEN ** (ZK_ROW * j)
            u_c = row[GEN ** 0] + gamma * row[GEN ** 2] + gamma2 * row[GEN ** 4]
            u_l = row[GEN ** 1] + gamma * row[GEN ** 3] + gamma2 * row[GEN ** 5]
            e = eq_lo[GEN ** j]
            sum_c = sum_c + e * u_c
            sum_l = sum_l + e * u_l
            e_tab[xb ** ZK_FOLD_BLOCK * GEN ** j] = e * hi
        rec = acc * xb ** 2
        nxt = rec * GEN ** 2
        nxt[GEN ** 0] = rec[GEN ** 0] + hi * sum_c
        nxt[GEN ** 1] = rec[GEN ** 1] + hi * sum_l
    end = acc * blocks_g ** 2
    # The ring rows' B_k: w_k for k = 1 .. 63, then Omega_i against the slices.
    w = StackBuf(BASE_FIELD_BITS)
    one_g = 1 + gamma
    ring = e_tab * ring_at
    for k in unroll(1, BASE_FIELD_BITS):
        w[k] = ring[GEN ** (BASE_FIELD_BITS - 1 - k)] * one_g * coefs[GEN ** k]
    corr_c = 0
    corr_l = 0
    for i in unroll(0, BASE_FIELD_BITS):
        om = w[1] * ZK_RING_YPOW[BASE_FIELD_BITS + i]
        for k in unroll(2, BASE_FIELD_BITS):
            om = om + w[k] * ZK_RING_YPOW[BASE_FIELD_BITS * k + i]
        corr_c = corr_c + slices[GEN ** i] * om
        corr_l = corr_l + slices_l[GEN ** i] * om
    return end[GEN ** 0] + corr_c, end[GEN ** 1] + corr_l


def zk_eq_table(out, r, n: Const, off: Const):
    # eq(r[off:off + n], x) for x < 2^n (n <= ZK_PHI_BITS), at out[GEN ** x], bit t of x against r[off + t]. Level k of the
    # doubling sits at t[2^k:2^(k + 1)].
    t = StackBuf(2 * ZK_PHI_BLOCK)
    t[1] = 1
    for k in unroll(0, n):
        rk = r[GEN ** (off + k)]
        for x in unroll(0, 2 ** k):
            hi = t[2 ** k + x] * rk
            t[2 ** (k + 1) + 2 ** k + x] = hi
            t[2 ** (k + 1) + x] = t[2 ** k + x] + hi
    for x in unroll(0, 2 ** n):
        out[GEN ** x] = t[2 ** n + x]
    return


# ======================================= the whole child =======================================
# verifier::verify_execution_zk_deferred, the guest's way (crates/verifier/src/zk/guest.rs, `walk`): the steps above
# glued in walk_core's order, the counts checked against a baked shape, the bus's bytecode row, the outer Spartan and
# the row fold, the group claim, the one clear opening of every claim batched, and its terminal: upstream's
# `check_opening_terminal` at the lane-mapped offsets, its weights grown by the pairs' linear parts, the row claim's
# dummy entries, the mask's and the group claim's weights; then every linear part's seed checked, once, against its
# key's weight at the opening's point.


def zk_entry(ann, out, e: Const):
    # Entry e of the baked shapes: the announcement must be its key, word for word; its layout goes to `out` (ZKO_*).
    for i in unroll(0, ZKE_KL):
        assert ann[GEN ** i] == ZKE_KEY[ZKE_KL * e + i]
    out[GEN ** ZKO_SIZE_SEL] = GEN ** ZKE_MIDX[e]
    out[GEN ** ZKO_GMV] = GEN ** ZKE_GMV[e]
    out[GEN ** ZKO_HIDDEN] = GEN ** ZKE_HIDDEN[e]
    out[GEN ** ZKO_AUX] = GEN ** ZKE_AUX[e]
    out[GEN ** ZKO_ROWS] = GEN ** ZKE_ROWS[e]
    out[GEN ** ZKO_NHI] = GEN ** ZKE_NHI[e]
    out[GEN ** ZKO_LOG_MEM] = GEN ** ZKE_LOG_MEM[e]
    out[GEN ** ZKO_RATE_SEL] = GEN ** ZKE_RATE_SEL[e]
    for k in unroll(0, ZK_MAX_STACK_LOG):
        out[GEN ** (ZKO_KBITS + k)] = const((ZKE_KOFF[e] // 2 ** k) % 2)
    for k in unroll(0, ZK_SPARTAN_L):
        out[GEN ** (ZKO_RBITS + k)] = const((ZKE_ROWS[e] // 2 ** k) % 2)
        out[GEN ** (ZKO_RBITS + ZK_SPARTAN_L + k)] = const(((ZKE_ROWS[e] + 1) // 2 ** k) % 2)
    for c in unroll(0, N_COMMITTED_COLS):
        out[GEN ** (ZKO_COLS + c)] = GEN ** ZKE_COLS[N_COMMITTED_COLS * e + c]
    return 0


def zk_key_table(point, kbits, n_hi_g):
    # phi_e at the opening's point for every entry e < 64 n_hi: eq(point, keys_offset + 2e) + y eq(point, ... + 1).
    # The key block is an aligned run from keys_offset and 2e is below its size, so the word's bits are keys_offset's
    # XOR 2e's: with q = point + keys_offset's bits, phi_e = C B[e >> 6] A[e & 63], A and B the eq tables of q[1:7]
    # and q[7:13], C = ((1 + q_0) + y q_0) prod_(k >= 13) (1 + q_k).
    t = HeapBuf(n_hi_g ** ZK_PHI_BLOCK)
    q = HeapBuf(ZK_MAX_STACK_LOG)
    for k in unroll(0, ZK_MAX_STACK_LOG):
        q[GEN ** k] = point[GEN ** k] + kbits[GEN ** k]
    a = HeapBuf(ZK_PHI_BLOCK)
    b = HeapBuf(ZK_PHI_BLOCK)
    zk_eq_table(a, q, ZK_PHI_BITS, 1)
    zk_eq_table(b, q, ZK_PHI_BITS, 1 + ZK_PHI_BITS)
    q0 = q[GEN ** 0]
    c = 1 + q0 + Y_TOWER * q0
    for k in unroll(1 + 2 * ZK_PHI_BITS, ZK_MAX_STACK_LOG):
        c = c * (1 + q[GEN ** k])
    for xh in mul_range(1, n_hi_g):
        cb = c * b[xh]
        blk = t * xh ** ZK_PHI_BLOCK
        for lo in unroll(0, ZK_PHI_BLOCK):
            blk[GEN ** lo] = cb * a[GEN ** lo]
    return t


def zk_phi_run(t, par, len_g):
    # t[i] == par[i] for i < len, len_g = g^len: chunks of ZK_PHI_CHUNK (their count hinted, pinned by len), then
    # the rest.
    qr = StackBuf(2)
    hint_witness(qr, "zk_phi_chunks")
    q_g = qr[0]
    r_g = qr[1]
    assert log(r_g) < ZK_PHI_CHUNK
    assert log(q_g) < ZK_STREAM_CAP // ZK_PHI_CHUNK + 1
    qc = q_g ** ZK_PHI_CHUNK
    assert qc * r_g == len_g
    for x in mul_range(1, q_g):
        xc = x ** ZK_PHI_CHUNK
        tp = t * xc
        pp = par * xc
        for j in unroll(0, ZK_PHI_CHUNK):
            tp[GEN ** j] = pp[GEN ** j]
    tail_t = t * qc
    tail_p = par * qc
    done = match(log(r_g), range(0, ZK_PHI_CHUNK), lambda r: zk_phi_tail(tail_t, tail_p, r))
    return


def zk_phi_tail(t, par, r: Const):
    for j in unroll(0, r):
        t[GEN ** j] = par[GEN ** j]
    return 0


def zk_check_phis(t, h0, h_end, nonce_at, aux_start, hidden_g, aux_g):
    # Every linear part's seed against its key's weight `t` (`zk_key_table`): hidden scalar i, the i-th hidden word
    # from h0, its seed in the stream-parallel cell, against entry ZK_KEYS_AT + i; the hidden words run from h0 to
    # h_end but for the Keccak layers' grind nonces, at nonce_at. Then the auxiliary values', a run from aux_start,
    # against the entries after the hidden ones.
    keys = t * GEN ** ZK_KEYS_AT
    start = h0
    for s in unroll(0, KECCAK_DEPTH + 1):
        if const(s == KECCAK_DEPTH):
            end = h_end
        else:
            end = nonce_at[GEN ** s]
        len_g = end / start
        zk_phi_run(keys, start * GEN ** ZK_STREAM_CAP, len_g)
        keys = keys * len_g
        start = end * GEN
    assert keys == t * GEN ** ZK_KEYS_AT * hidden_g
    zk_phi_run(keys, aux_start * GEN ** ZK_STREAM_CAP, aux_g)
    return


def verify_sub_zk(pi_0, pi_1, iv_0, iv_1, g_squares, defer_out):
    # One zk-mode child, `verify_sub`'s twin: the statement (pi_0, pi_1) under the zk IV (iv_0, iv_1), its bytecode
    # claim deferred to `defer_out` as upstream's, its value v* hinted. Each call pops the next child's entry of every
    # stream.
    tabs = g_squares * GEN ** WIN_TAB_AT
    sp = StackBuf(KECCAK_STATE)
    keccak_cells([iv_0, iv_1, pi_0, pi_1], sp, final=0)
    stream = HeapBuf(2 * ZK_STREAM_CAP)
    hint_witness(stream[0:ZK_STREAM_CAP], "stream")
    hint_witness(stream[ZK_STREAM_CAP:2 * ZK_STREAM_CAP], "zk_phi")
    cursor = stream
    meta = StackBuf(3)
    hint_witness(meta, "zk_child_meta")  # the baked entry, g^aux_at, v*
    entry_sel = meta[0]
    aux_at = meta[1]
    bc_star = meta[2]
    assert log(entry_sel) < ZKE_N

    # ---- the announcement, the record's counts, the root: matched against the baked entry ----
    ann = HeapBuf(ZKE_KL)
    rate = StackBuf(8)
    for i in unroll(0, N_TABLES + 7):
        if i % 4 == 0:
            if i != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        x, cursor = fs_next(rate, i % 4, cursor)
        if const(i // ZKE_KL == 0):
            ann[GEN ** i] = x
        if const(i == ZKE_KL):
            root_0 = x
        if const(i == ZKE_KL + 1):
            root_1 = x
    entry = HeapBuf(ZKO_SIZE)
    done = match(log(entry_sel), range(0, ZKE_N), lambda e: zk_entry(ann, entry, e))
    size_sel = entry[GEN ** ZKO_SIZE_SEL]
    gmv = entry[GEN ** ZKO_GMV]
    hidden_g = entry[GEN ** ZKO_HIDDEN]
    aux_g = entry[GEN ** ZKO_AUX]
    n_rows_g = entry[GEN ** ZKO_ROWS]
    g_log_mem = entry[GEN ** ZKO_LOG_MEM]
    rate_sel = entry[GEN ** ZKO_RATE_SEL]
    table_rows = HeapBuf(N_TABLES)
    for t in unroll(0, N_TABLES):
        table_rows[GEN ** t] = ann[GEN ** (1 + t)]
    dims_g = HeapBuf(N_TABLES + 1)
    dims_g[GEN ** 0] = g_log_mem
    hint_witness(dims_g[1:1 + N_TABLES], "table_logs")  # certified in verify_tables_zk
    kappa_base = HeapBuf(N_TABLES + 2)
    kb = StackBuf(N_TABLES + 2)
    kb[0] = 1
    kb[1] = g_log_mem
    for t in unroll(0, N_TABLES):
        kb[2 + t] = dims_g[GEN ** (t + 1)]
    for i in unroll(0, N_TABLES + 2):
        kappa_base[GEN ** i] = kb[i]
    push_total = GEN ** 0
    for b in unroll(SIDE_BLOCK_START[PUSH_SIDE], SIDE_BLOCK_START[PUSH_SIDE + 1]):
        push_total *= g_squares[kb[BLOCK_KAPPA_SRC[b]] * GEN ** BLOCK_KAPPA_ADJ[b]]
    g_bus_mu = log2_ceil_in_the_exponent(push_total, g_squares, 0, SIZE_BITS)

    # ---- the stack's OOD sample, then the bus's grind and fingerprint ----
    sp, z_first, cursor = fs_grind_squeeze(sp, rate, (N_TABLES + 6) % 4 + 1, cursor, tabs, OOD_GRIND_BITS)
    ood_z = HeapBuf(ZK_MAX_STACK_LOG)
    fs_out = fs_ptr(sp)
    fs0 = match(log(size_sel), range(0, ZLIG_N_LOG_SIZES), lambda s: squeeze_point_from(fs_out, z_first, ood_z, ZLIG_MIN_LOG_SIZE + s))
    ood_value = HeapBuf(1)
    word0, pow_word, fs3, cursor = opening_message(fs0, cursor, ood_value, 1, 1)
    bus_grind = g_bus_mu * INV_GEN ** BUS_MIN_MU
    assert log(bus_grind) < BUS_GRIND_ARMS
    done = match(log(bus_grind), range(0, BUS_GRIND_ARMS), lambda d: bus_grind_check(pow_word, tabs, d))
    no_rate = StackBuf(8)
    fp_w = HeapBuf(N_TUPLE_SLOTS)
    fp_w[GEN ** 0] = word0
    sp = fs3
    for x in unroll(1, N_TUPLE_SLOTS):
        sp, wx = squeeze(sp, no_rate, 0)
        fp_w[GEN ** x] = wx
    sp, beta = squeeze(sp, no_rate, 0)

    # ---- the hidden section: the bus, the table sumcheck, the Keccak reduction ----
    h0 = cursor
    zeta = HeapBuf(SIZE_BITS)
    rows = HeapBuf(ZK_ROW * 2 ** ZK_SPARTAN_L)
    framework = HeapBuf(ZK_FRAMEWORK)
    bc_point = HeapBuf(N_TUPLE_BITS)
    fs4, cursor, leaves, value, value_l, rows_bus, aux_bus = verify_bus_zk(fs_ptr(sp), cursor, g_bus_mu, zeta, fp_w, tabs, rows, stream * aux_at, framework, bc_point)
    chi = HeapBuf(SIZE_BITS)
    idx_tab = HeapBuf(SIZE_BITS)
    for t in unroll(0, SIZE_BITS):
        idx_tab[GEN ** t] = INDEX_MLE_FACTORS[t]
    col_l = HeapBuf(N_COL_EVALS)
    fs5, cursor, g_zc_n, rm, col_words, rows_end, aux_end = verify_tables_zk(fs4, cursor, value, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, chi, idx_tab, leaves, framework, tabs, rows_bus, aux_bus, col_l)
    tau_keccak_g = dims_g[GEN ** (TABLE_KECCAK + 1)]
    z_vals = HeapBuf(QKECCAK_VARS_CAP)
    slices = HeapBuf(BASE_FIELD_BITS)
    slices_l = HeapBuf(BASE_FIELD_BITS)
    rho = HeapBuf(SIZE_BITS + KECCAK_SEG_LOG)
    for xk in mul_range(1, tau_keccak_g):
        rho[xk] = chi[xk]
    word_weights = HeapBuf(KECCAK_OUT_WORDS + KECCAK_IN_WORDS)
    pool_at = GEN ** (KECCAK_OUT_POOL - N_BUS_CLAIMS)
    fs6, in_c, in_l, out_c, out_l = keccak_claims_zk(fs5, col_words * pool_at, col_l * pool_at, word_weights)
    nonce_at = HeapBuf(KECCAK_DEPTH)
    sp, cursor = verify_keccak_zk(fs6, cursor, tau_keccak_g, rho, word_weights, in_c, in_l, out_c, out_l, z_vals, slices, slices_l, tabs, rows_end, aux_end, nonce_at)
    # The hidden count: the hidden words, from h0 to here but for the layers' nonces, are the entry's.
    h_end = cursor
    assert h_end == h0 * hidden_g * GEN ** KECCAK_DEPTH

    # ---- the ring switch's map and target (its rows' auxiliary parts), then the bus's bytecode row, last ----
    rate = StackBuf(8)
    sp, map_first, cursor = fs_grind_squeeze(sp, rate, 0, cursor, tabs, BATCH_GRIND_BITS)
    map_challenges = HeapBuf(2 * RING_MAP_WIDTH)
    map_challenges[GEN ** 0] = map_first
    for i in unroll(1, 2 * RING_MAP_WIDTH):
        sp, map_challenge = squeeze(sp, rate, 0)
        map_challenges[GEN ** i] = map_challenge
    coefs = HeapBuf(BASE_FIELD_BITS)
    t_c, t_l = ring_rows_zk(slices, slices_l, map_challenges, coefs, rows_end * GEN ** (ZK_ROW * ZK_KECCAK_ROWS), aux_end * GEN ** ZK_KECCAK_AUX)
    bc_row = rows_end * GEN ** (ZK_ROW * (ZK_KECCAK_ROWS + ZK_RING_ROWS))
    assert bc_row * GEN ** ZK_ROW == rows * n_rows_g ** ZK_ROW
    zk_require_eq(bc_row, bc_star + value, value_l)
    # The map as a Frobenius sum, for the ring switch's weight: c_(8p+b) = f_p g_b^(2^(8p)) (upstream's).
    c_table = HeapBuf(BASE_FIELD_BITS)
    for b in unroll(0, RING_MAP_WIDTH):
        power = map_challenges[GEN ** (RING_MAP_WIDTH + b)]
        for f in unroll(0, RING_MAP_WIDTH):
            c_table[GEN ** (RING_MAP_WIDTH * f + b)] = map_challenges[GEN ** f] * power
            if const(f + 1 != RING_MAP_WIDTH):
                for t in unroll(0, RING_MAP_WIDTH):
                    power = power * power

    # ---- the auxiliary values, the outer Spartan, the row fold ----
    aux_start = stream * aux_at
    aux_stop = aux_end * GEN ** (ZK_KECCAK_AUX + ZK_RING_ROWS)
    assert aux_stop == aux_start * aux_g
    fs7, tau_first, cursor = zk_aux_section(fs_ptr(sp), cursor, aux_start, aux_stop, tabs)
    tau = HeapBuf(GEN ** ZK_SPARTAN_L)
    r = HeapBuf(GEN ** ZK_SPARTAN_L)
    fs8, cursor, row_value, mask_value, gamma = spartan_zk(fs7, tau_first, cursor, tau, r)
    ring_at = n_rows_g * INV_GEN ** (ZK_RING_ROWS + 1)
    f_c, f_l = zk_row_fold(rows, n_rows_g, r, gamma, ring_at, coefs, slices, slices_l)

    # ---- the group claim, the batch, the clear opening ----
    sp, p_first = squeeze(fs8, no_rate, 0)
    fs_g = fs_ptr(sp)
    gp = HeapBuf(ZK_MAX_STACK_LOG)
    cs = HeapBuf(ZK_N_UNIFORM)
    fs9, cursor, mu, lam = match(log(size_sel), range(0, ZLIG_N_LOG_SIZES), lambda s: zk_group_claim_from(fs_g, p_first, cursor, gp, cs, tabs, ZLIG_MIN_LOG_SIZE + s - INITIAL_FOLDS))
    lo_0, hi_0 = split_limbs(pi_0)
    lo_1, hi_1 = split_limbs(pi_1)
    # walk_core's claims: the ring switch's at lam^0, the pool's (the bus's framework values, the column values, the
    # public input's lines; the Keccak words' left out), the OOD claim; then the row, mask and group claims. A pair's
    # c is its value, its l goes to the weight (`extra`).
    target = t_c
    extra = t_l
    lam_pow = lam
    for j in unroll(0, N_CLAIMS):
        if CLAIM_POINT_BUF[j] != POINT_BUF_KECCAK_OUT:
            if const(j // N_BUS_CLAIMS == 0):
                target += lam_pow * framework[GEN ** j]
                extra += lam_pow * framework[GEN ** (N_BUS_CLAIMS + j)]
            else:
                if const((j - N_BUS_CLAIMS) // N_COL_EVALS == 0):
                    target += lam_pow * col_words[GEN ** (j - N_BUS_CLAIMS)]
                    extra += lam_pow * col_l[GEN ** (j - N_BUS_CLAIMS)]
                else:
                    if const(j + 2 == N_CLAIMS):
                        target += lam_pow * (lo_0 + rm * (lo_0 + lo_1))
                    else:
                        target += lam_pow * (hi_0 + rm * (hi_0 + hi_1))
            lam_pow *= lam
    target += lam_pow * ood_value[GEN ** 0]
    lam_row = lam_pow * lam
    lam_mask = lam_row * lam
    lam_group = lam_mask * lam
    target += lam_row * (row_value + f_c) + lam_mask * mask_value + lam_group * mu
    fs_o = fs9
    sumcheck_target, point, point1, inner_total, yr_at_tail = match(log(size_sel), range(0, ZLIG_N_LOG_SIZES), lambda m: open_stacked_zk(m, rate_sel, fs_o, target, root_0, root_1, cursor, tabs, g_squares))

    # ---- the terminal: every seed checked, the key claims' weights, then upstream's terminal ----
    keyed = zk_key_table(point, entry * GEN ** ZKO_KBITS, entry[GEN ** ZKO_NHI])
    zk_check_phis(keyed, h0, h_end, nonce_at, aux_start, hidden_g, aux_g)
    rb = entry * GEN ** ZKO_RBITS
    e0 = 1 + r[GEN ** 0] + rb[GEN ** 0]
    e1 = 1 + r[GEN ** 0] + rb[GEN ** ZK_SPARTAN_L]
    for k in unroll(1, ZK_SPARTAN_L):
        e0 = e0 * (1 + r[GEN ** k] + rb[GEN ** k])
        e1 = e1 * (1 + r[GEN ** k] + rb[GEN ** (ZK_SPARTAN_L + k)])
    gamma2 = gamma * gamma
    dummies = e0 * (keyed[GEN ** 0] + gamma * keyed[GEN ** 1] + gamma2 * keyed[GEN ** 2])
    dummies += e1 * (keyed[GEN ** 3] + gamma * keyed[GEN ** 4] + gamma2 * keyed[GEN ** 5])
    mask_w = keyed[GEN ** 6]
    for k in unroll(0, ZK_SPARTAN_L):
        rk = r[GEN ** k]
        mask_w += rk * (keyed[GEN ** (7 + 2 * k)] + rk * keyed[GEN ** (8 + 2 * k)])
    group_w = match(log(size_sel), range(0, ZLIG_N_LOG_SIZES), lambda m: zk_group_weight(gp, cs, point, ZLIG_MIN_LOG_SIZE + m - INITIAL_FOLDS))
    extra += lam_row * (f_l + dummies) + lam_mask * mask_w + lam_group * group_w
    check_opening_terminal(g_squares, zeta, chi, rm, g_bus_mu, g_zc_n, g_log_mem, tau_keccak_g, kappa_base, lam, entry * GEN ** ZKO_COLS, z_vals, c_table, point, point1, inner_total + extra, yr_at_tail, sumcheck_target, ood_z, gmv)

    # ---- the deferred bytecode claim, as verify_sub exports its own ----
    for k in unroll(0, BYTECODE_LOG):
        defer_out[GEN ** k] = zeta[GEN ** k]
    for k in unroll(0, LOG2_BYTECODE_COLS):
        defer_out[GEN ** (BYTECODE_LOG + k)] = bc_point[GEN ** k]
    defer_out[GEN ** FRESH_BC_VALUE] = bc_star
    return
