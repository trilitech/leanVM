# An INTERNAL node of an aggregation tree over proofs of a foreign program: zkDSL, appended
# by the host (`aggregation::tree`) after guests/lean_ethereum.py without its `main` and
# after guests/tree_batch.py. It is compiled at the node bytecode's own log size, a fixed
# point, and the leaf bytecode is padded to the same size, so upstream's `verify_sub`,
# compiled once, verifies both a leaf's proof and another internal node's
# (doc/zk-aggregation.md, section 2).
#
# A node verifies n_children proofs of one kind, all leaves or all internal nodes, and
# publishes the hash of its statement:
#
#   iv_F | iv_L | iv_I | h_in | h_out | F | L | I
#
# iv_F, iv_L and iv_I are the Fiat-Shamir IVs of the foreign program, of the leaf bytecode
# and of this one. They ride the statement rather than the code, and every child statement
# rebuilt here copies them, which keeps a whole tree on one program and two bytecodes: the
# root's verifier pins them. h_in and h_out are the ends of the chain over the
# transactions below (guests/tree_leaf.py): the children's chains join end to end. F, L and
# I are one claim each on the foreign program's, the leaf's and this bytecode's stacked
# bytecode, each batching the claims of that bytecode the node's children carry and
# the ones its verifications raise (tree_batch). Only the root's three are evaluated, by
# its verifier.
#
# Each digest is a cell's two lanes, each claim's words 24 bytes each (`tree_pack_claim`).
#
# The host fills TREE_FVARS and TREE_FDEFER, the foreign claim's point length and that
# plus its value, and TREE_FCELLS, the cells the foreign claim fills in a statement's
# preimage.


def main():
    meta = StackBuf(10)
    hint_witness(meta, "tree_node_meta")  # n_children, leaves, iv_F, iv_L, iv_I, h_in
    n_g = meta[0]
    leaves = meta[1]  # 1: the children are leaves; 0: internal nodes
    # 2 to MAX_RECURSIONS children, as the host builds a node: n - 2 below MAX_RECURSIONS - 1.
    assert log(n_g * INV_GEN ** 2) < MAX_RECURSIONS - 1
    assert leaves * leaves == leaves
    # Every HeapBuf's size is computed before the first call.
    chain = HeapBuf((n_g * GEN) ** 2)
    fresh_all = HeapBuf(n_g ** DEFER_SIZE)
    f_all = HeapBuf(n_g ** TREE_FDEFER)
    l_all = HeapBuf(n_g ** DEFER_SIZE)
    i_all = HeapBuf(n_g ** DEFER_SIZE)
    f_ptrs = HeapBuf(n_g)
    l_ptrs = HeapBuf(n_g)
    i_ptrs = HeapBuf(n_g * n_g)  # fresh claims, then carried ones
    f_claim = HeapBuf(TREE_FDEFER)
    l_claim = HeapBuf(DEFER_SIZE)
    i_claim = HeapBuf(DEFER_SIZE)
    chain[GEN ** 0] = meta[8]
    chain[GEN ** 1] = meta[9]
    g_squares = exponent_tables()
    for xc in mul_range(1, n_g):
        h = chain * xc ** 2
        nxt = h * GEN ** 2
        hint_witness(nxt[0:2], "tree_child_out")  # the child's h_out, the next one's h_in
        fc = f_all * xc ** TREE_FDEFER
        hint_witness(fc[0:TREE_FDEFER], "tree_child_f")
        f_ptrs[xc] = fc
        fresh = fresh_all * xc ** DEFER_SIZE
        # The child's statement digest, then the IV its proof is verified under.
        sub = StackBuf(4)
        if leaves == 1:
            stmt = StackBuf(6 + TREE_FCELLS)
            stmt[0] = meta[2]
            stmt[1] = meta[3]
            stmt[2] = h[GEN ** 0]
            stmt[3] = h[GEN ** 1]
            stmt[4] = nxt[GEN ** 0]
            stmt[5] = nxt[GEN ** 1]
            tree_pack_claim(stmt, 6, fc, TREE_FDEFER)
            keccak_cells(stmt, sub[0:2])
            sub[2] = meta[4]
            sub[3] = meta[5]
            l_ptrs[xc] = fresh
        else:
            lc = l_all * xc ** DEFER_SIZE
            ic = i_all * xc ** DEFER_SIZE
            hint_witness(lc[0:DEFER_SIZE], "tree_child_l")
            hint_witness(ic[0:DEFER_SIZE], "tree_child_i")
            stmt = StackBuf(10 + TREE_FCELLS + 2 * TREE_DCELLS)
            for i in unroll(0, 6):
                stmt[i] = meta[2 + i]
            stmt[6] = h[GEN ** 0]
            stmt[7] = h[GEN ** 1]
            stmt[8] = nxt[GEN ** 0]
            stmt[9] = nxt[GEN ** 1]
            tree_pack_claim(stmt, 10, fc, TREE_FDEFER)
            tree_pack_claim(stmt, 10 + TREE_FCELLS, lc, DEFER_SIZE)
            tree_pack_claim(stmt, 10 + TREE_FCELLS + TREE_DCELLS, ic, DEFER_SIZE)
            keccak_cells(stmt, sub[0:2])
            sub[2] = meta[6]
            sub[3] = meta[7]
            l_ptrs[xc] = lc
            i_ptrs[xc] = fresh
            i_ptrs[xc * n_g] = ic
        verify_sub(sub[0], sub[1], sub[2], sub[3], g_squares, fresh)
    end = chain * n_g ** 2

    tree_batch(f_ptrs, n_g, f_claim, TREE_FVARS)
    tree_batch(l_ptrs, n_g, l_claim, BYTECODE_VARS)
    if leaves == 1:
        # No claim on this bytecode below: defer it at the all-zeros point, the value
        # hinted and checked by whoever evaluates it (upstream's leaf does the same).
        for k in unroll(0, BYTECODE_VARS):
            i_claim[GEN ** k] = 0
        i_zero = hint_witness("tree_i_zero")
        i_claim[GEN ** BYTECODE_VARS] = i_zero
    else:
        tree_batch(i_ptrs, n_g * n_g, i_claim, BYTECODE_VARS)

    stmt = StackBuf(10 + TREE_FCELLS + 2 * TREE_DCELLS)
    for i in unroll(0, 8):
        stmt[i] = meta[2 + i]
    stmt[8] = end[GEN ** 0]
    stmt[9] = end[GEN ** 1]
    tree_pack_claim(stmt, 10, f_claim, TREE_FDEFER)
    tree_pack_claim(stmt, 10 + TREE_FCELLS, l_claim, DEFER_SIZE)
    tree_pack_claim(stmt, 10 + TREE_FCELLS + TREE_DCELLS, i_claim, DEFER_SIZE)
    digest = StackBuf(2)
    keccak_cells(stmt, digest)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == digest[0]
    assert GEN[1] == digest[1]
    return
