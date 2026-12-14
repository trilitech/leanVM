# A LEAF of an aggregation tree over proofs of a foreign program: zkDSL, appended by the
# host (`aggregation::tree`) after guests/lean_ethereum.py without its `main` and after
# guests/tree_batch.py, and compiled with the placeholders of the foreign program's bytecode
# size, so that upstream's `verify_sub` verifies a proof of that program
# (doc/zk-aggregation.md, section 2).
#
# A leaf verifies n_children plain proofs of one program, whose Fiat-Shamir IV iv_F it
# hints, and publishes one digest, the hash of its statement:
#
#   iv_F | h_in | h_out | F
#
# each digest a cell's two lanes, the claim's words 24 bytes each (`tree_pack_claim`).
# h_out is the chain h_in -> H(h | pi_0) -> H(. | pi_1) ... over its children's public
# inputs, and F the one claim on the foreign program's stacked bytecode that batches the
# claims its verifications defer (tree_batch). The chain starts where the leaf's left
# neighbour's ends, so a whole tree's root publishes the chain over every transaction from
# zero, whatever the tree's shape.


def main():
    meta = StackBuf(5)
    hint_witness(meta, "tree_leaf_meta")  # n_children, iv_F, h_in
    n_g = meta[0]
    iv_0 = meta[1]
    iv_1 = meta[2]
    assert log(n_g) < MAX_RECURSIONS + 1
    assert n_g != 1
    # Every HeapBuf's size is computed before the first call.
    chain = HeapBuf((n_g * GEN) ** 2)
    fresh_all = HeapBuf(n_g ** DEFER_SIZE)
    fresh_ptrs = HeapBuf(n_g)
    f_claim = HeapBuf(DEFER_SIZE)
    chain[GEN ** 0] = meta[3]
    chain[GEN ** 1] = meta[4]
    g_squares = exponent_tables()
    for xc in mul_range(1, n_g):
        pi = StackBuf(2)
        hint_witness(pi, "tree_child_pi")
        fresh = fresh_all * xc ** DEFER_SIZE
        fresh_ptrs[xc] = fresh
        verify_sub(pi[0], pi[1], iv_0, iv_1, g_squares, fresh)
        h = chain * xc ** 2
        nxt = h * GEN ** 2
        tree_link(h, pi[0], pi[1], nxt)
    end = chain * n_g ** 2
    tree_batch(fresh_ptrs, n_g, f_claim, BYTECODE_VARS)

    stmt = StackBuf(6 + TREE_DCELLS)
    stmt[0] = iv_0
    stmt[1] = iv_1
    stmt[2] = meta[3]
    stmt[3] = meta[4]
    stmt[4] = end[GEN ** 0]
    stmt[5] = end[GEN ** 1]
    tree_pack_claim(stmt, 6, f_claim, DEFER_SIZE)
    digest = StackBuf(2)
    keccak_cells(stmt, digest)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == digest[0]
    assert GEN[1] == digest[1]
    return
