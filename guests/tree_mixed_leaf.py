# A LEAF of a MIXED aggregation tree: zk-mode proofs of several foreign programs, all of one
# bytecode size, in one leaf. zkDSL, appended by the host (`aggregation::tree::mixed`) after
# the zk guest's library (upstream's guests/lean_ethereum.py without its `main`, and
# guests/zk_child.py) and guests/tree_batch.py, and compiled with the placeholders of the
# programs' bytecode size, so that `verify_sub_zk` verifies a zk proof of any of them
# (doc/zk-aggregation.md, section 2.1).
#
# The programs are a TABLE of TREE_NPROGS slots, each the zk IV of a program (two cells),
# the unused slots zero. A leaf hints the table and publishes the hash of its statement:
#
#   T | h_in | h_out | F
#
# where T = H(slot 0 | ... | slot TREE_NPROGS-1) is the table's digest, which rides the
# statement where a one-program leaf's carries its program's IV, so that the internal
# nodes (guests/tree_node.py, unchanged) copy it into every child statement and keep the
# whole tree on one table. Each child names its slot j by TREE_PROG_BITS hinted bits; its
# proof is verified under slot j's IV, and its chain link binds that IV:
#
#   h_out = the chain h_in -> H(h | iv_0 | pi_0) -> H(. | iv_1 | pi_1) ...
#
# so the chain runs over all the leaf's children in order, whatever their programs, and
# says which program each was proved by. F is one claim on the TABLE POLYNOMIAL
#
#   P(b, x) = sum_j eq(b, j) B_j(x)
#
# over TREE_PROG_BITS low variables b (the slot) and BYTECODE_VARS high ones x, B_j the
# stacked bytecode of slot j's program (zero for an unused slot): a child of slot j defers
# the claim B_j(x) = v*, which is the claim P(bits(j), x) = v*. Claims on P from children of
# any programs batch into one (tree_batch), and the root's verifier evaluates P once, at
# one point: every program's bytecode at the same x.


def main():
    meta = StackBuf(3)
    hint_witness(meta, "tree_mixed_leaf_meta")  # n_children, h_in
    n_g = meta[0]
    assert log(n_g) < MAX_RECURSIONS + 1
    assert n_g != 1
    # Every HeapBuf's size is computed before the first call.
    chain = HeapBuf((n_g * GEN) ** 2)
    claims_all = HeapBuf(n_g ** TREE_FDEFER)
    claim_ptrs = HeapBuf(n_g)
    f_claim = HeapBuf(TREE_FDEFER)
    programs = HeapBuf(TREE_PROG_CELLS)
    chain[GEN ** 0] = meta[1]
    chain[GEN ** 1] = meta[2]
    hint_witness(programs[0:TREE_PROG_CELLS], "tree_programs")
    table = StackBuf(2)
    keccak_cells(programs[0:TREE_PROG_CELLS], table)
    g_squares = exponent_tables()
    for xc in mul_range(1, n_g):
        child = StackBuf(2 + TREE_PROG_BITS)
        hint_witness(child, "tree_mixed_child")  # pi, then the slot's bits, lowest first
        # The slot s = g^j from its bits: each bit boolean, so j < TREE_NPROGS and the table
        # read below stays inside it.
        s = 1
        for k in unroll(0, TREE_PROG_BITS):
            b = child[2 + k]
            assert b * b == b
            s = s * (b * GEN ** (2 ** k) + 1 + b)
        iv = programs * s ** 2
        iv_0 = iv[GEN ** 0]
        iv_1 = iv[GEN ** 1]
        # An unused slot is zero: no child is verified under it.
        assert iv_0 != 0
        # The claim on P: the slot's bits, then the deferred claim's point and value, which
        # verify_sub_zk writes right after them.
        claim = claims_all * xc ** TREE_FDEFER
        for k in unroll(0, TREE_PROG_BITS):
            claim[GEN ** k] = child[2 + k]
        claim_ptrs[xc] = claim
        verify_sub_zk(child[0], child[1], iv_0, iv_1, g_squares, claim * GEN ** TREE_PROG_BITS)
        h = chain * xc ** 2
        nxt = h * GEN ** 2
        tree_link_program(h, iv_0, iv_1, child[0], child[1], nxt)
    end = chain * n_g ** 2
    tree_batch(claim_ptrs, n_g, f_claim, TREE_FVARS)

    stmt = StackBuf(6 + TREE_FCELLS)
    stmt[0] = table[0]
    stmt[1] = table[1]
    stmt[2] = meta[1]
    stmt[3] = meta[2]
    stmt[4] = end[GEN ** 0]
    stmt[5] = end[GEN ** 1]
    tree_pack_claim(stmt, 6, f_claim, TREE_FDEFER)
    digest = StackBuf(2)
    keccak_cells(stmt, digest)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == digest[0]
    assert GEN[1] == digest[1]
    return


@inline
def tree_link_program(h, iv_0, iv_1, pi_0, pi_1, out):
    # One link of a mixed chain: out = H(h | iv | pi), each a digest half, a cell hashed as
    # its two lanes; iv is the zk IV of the program the transaction was proved by.
    link = StackBuf(6)
    link[0] = h[GEN ** 0]
    link[1] = h[GEN ** 1]
    link[2] = iv_0
    link[3] = iv_1
    link[4] = pi_0
    link[5] = pi_1
    digest = StackBuf(2)
    keccak_cells(link, digest)
    out[GEN ** 0] = digest[0]
    out[GEN ** 1] = digest[1]
    return
