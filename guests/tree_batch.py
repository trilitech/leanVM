# Batching claims on one fixed polynomial: zkDSL, appended by the host (`aggregation::tree`)
# to guests/lean_ethereum.py with that file's `main` left out, before a tree node's own
# `main` (guests/tree_leaf.py, guests/tree_node.py). Nothing here is upstream's; it is
# upstream's `aggregate_claims` made generic in the claim list and in the polynomial's
# size, and it reuses upstream's sponge, sumcheck and packing helpers unchanged.
#
# The host fills TREE_LABEL_0 and TREE_LABEL_1, the halves of the batch transcript's label,
# and TREE_DCELLS, the cells a claim of DEFER_SIZE words fills in a statement's preimage
# (`tree_pack_claim`).


def tree_batch(claims, m_g, out, n_vars: Const):
    # Reduce the m claims claims[g^0 .. g^(m-1)], each a pointer to n_vars point
    # coordinates then a value, all on one multilinear polynomial of n_vars variables,
    # to one claim on it: out gets the point, then the value. A fresh transcript binds
    # the count and every claim, padded to whole rates as the host pads them, then one
    # challenge lam, and claim i takes lam^i. The sumcheck over
    # sum_i lam^i eq(p_i, x) P(x) leaves P at one point r, its value hinted and pinned by
    # the final check: running == P(r) sum_i lam^i eq(p_i, r).
    # Every HeapBuf's size is computed before the first call.
    msgs = HeapBuf(GEN ** (BC_ROUND_WORDS * n_vars))  # a Const size goes in the exponent
    absorb = HeapBuf((m_g * GEN) ** PEND_SLOTS)
    chain = HeapBuf((m_g * GEN) ** PAIR_SLOTS)
    point1 = HeapBuf(GEN ** n_vars)
    wsum = HeapBuf(m_g * GEN)
    hint_witness(msgs[0:BC_ROUND_WORDS * n_vars], "tree_bc_msgs")
    star = hint_witness("tree_bc_star")

    # ---- one transcript over the count and every claim ----
    # The count and the padding are words whose top limb is zero (`fs_pack_cell`), a
    # claim's words full ones.
    seed = StackBuf(KECCAK_STATE)
    keccak_cells([TREE_LABEL_0, TREE_LABEL_1, 0, 0], seed, final=0)
    rate = StackBuf(8)
    fs_pack_cell(rate, 0, m_g, DS_OBSERVE)
    for j in unroll(1, 4):
        fs_pack_cell(rate, j, 0, DS_OBSERVE)
    fs_store(absorb, 0, 1, seed)
    for j in unroll(0, 8):
        absorb[GEN ** (1 + j)] = rate[j]
    for xc in mul_range(1, m_g):
        row = absorb * xc ** PEND_SLOTS
        st = fs_perm_pending(row)
        rate = StackBuf(8)
        claim = claims[xc]
        for pos in unroll(0, (n_vars + 4) // 4 * 4):  # the claim, padded to whole rates
            if pos % 4 == 0:
                if pos != 0:
                    st = fs_perm(st, rate, 4)
                    rate = StackBuf(8)
            if const(pos // (n_vars + 1) == 0):
                fs_pack(rate, pos % 4, claim[GEN ** pos], DS_OBSERVE)
            if const(pos // (n_vars + 1) != 0):
                fs_pack_cell(rate, pos % 4, 0, DS_OBSERVE)
        nxt = row * GEN ** PEND_SLOTS
        fs_store(nxt, 0, 1, st)
        for j in unroll(0, 8):
            nxt[GEN ** (1 + j)] = rate[j]
    absorbed = absorb * m_g ** PEND_SLOTS

    # ---- lam, then the running claim sum_i lam^i v_i ----
    st = fs_perm_pending(absorbed)
    lam = challenge_from_state(st)
    chain[GEN ** 0] = 1
    chain[GEN ** 1] = 0
    for xc in mul_range(1, m_g):
        row = chain * xc ** PAIR_SLOTS
        lam_pow = row[GEN ** 0]
        claim = claims[xc]
        nxt = row * GEN ** PAIR_SLOTS
        nxt[GEN ** 0] = lam_pow * lam
        nxt[GEN ** 1] = row[GEN ** 1] + lam_pow * claim[GEN ** n_vars]
    end = chain * m_g ** PAIR_SLOTS
    fs0, running = batch_sumcheck(fs_ptr(st), msgs, end[GEN ** 1], out, n_vars)

    # ---- the final check, eq(p, r) = prod_k (1 + p_k + r_k) ----
    for k in unroll(0, n_vars):
        point1[GEN ** k] = 1 + out[GEN ** k]
    wsum[GEN ** 0] = 0
    for xc in mul_range(1, m_g):
        claim = claims[xc]
        for k in unroll(0, n_vars):
            if const(k == 0):
                w = claim[GEN ** k] + point1[GEN ** k]
            else:
                w *= claim[GEN ** k] + point1[GEN ** k]
        row = chain * xc ** PAIR_SLOTS
        wsum[xc * GEN] = wsum[xc] + row[GEN ** 0] * w
    assert running == star * wsum[m_g]
    out[GEN ** n_vars] = star
    return


@inline
def tree_pack_claim(cells, at: Const, claim, n: Const):
    # The n words of a claim (a pointer to its point, then its value) as the cells their
    # 24 bytes each fill from cells[at], as upstream's statement packs its deferred words
    # (`pack_pair`, `pack_last`); the host's `word_bytes`.
    for p in unroll(0, n // 2):
        pack_pair(cells, at + 3 * p, claim[GEN ** (2 * p)], claim[GEN ** (2 * p + 1)])
    if const(n % 2 == 1):
        pack_last(cells, at + 3 * (n // 2), claim[GEN ** (n - 1)])
    return


@inline
def tree_link(h, pi_0, pi_1, out):
    # One link of the chain over the transactions: out = H(h | pi), each a digest half, a
    # cell hashed as its two lanes.
    link = StackBuf(4)
    link[0] = h[GEN ** 0]
    link[1] = h[GEN ** 1]
    link[2] = pi_0
    link[3] = pi_1
    digest = StackBuf(2)
    keccak_cells(link, digest)
    out[GEN ** 0] = digest[0]
    out[GEN ** 1] = digest[1]
    return
