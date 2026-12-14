//! The record's rows the table sumcheck makes, baked from the native layout's forms (`doc/zk-aggregation.md`,
//! section 4.2), and the constants of the ring switch's rows, the outer Spartan and the row fold.
//!
//! `table_sumcheck::<GuestValue>` makes, per table in order: its constraints' products (JUMP's two, `cond * inv` and
//! `cond * (flag + 1)`), then per bus tree its form's degree-2 monomials (`Form::evaluate`), one product each, in the
//! form's `BTreeMap` order, a monomial two trees share made once per tree; then the terminal's `require_eq`. The forms'
//! monomials are fixed by the tables' flushes, so the rows are too: row `r` multiplies columns `ZK_FORM_A[r]` and
//! `ZK_FORM_B[r]` of its table. The guest evaluates each form through upstream's coordinate terms (`COORD_TERM_*`),
//! where a product term reads the pair of its tree's row for that monomial (`ZK_TERM_ROW`): the same linear
//! combination of the same pairs as the native form's, so the same pair.

use super::{ints, list};
use std::collections::{BTreeMap, BTreeSet};
use verifier::layout::{N_TABLES, tables};

/// Upstream's `COORD_KIND_PROD`.
const KIND_PROD: usize = 5;
/// The outer Spartan's variables the guest admits: the record's rows and the two dummy rows in `(512, 1024]`, as every
/// TzEL program's (518 to 524 rows) and the test program's are.
pub(crate) const ZK_SPARTAN_L: usize = 10;
/// The ring switch's terms, one per bit of `K`.
const RING_K: usize = verifier::layout::K_BITS;
/// The row fold's blocks of `2^FOLD_LO` rows, each sharing `eq`'s high factor (`ZK_FOLD_LO`).
pub(crate) const FOLD_LO: usize = 5;
const _: () = assert!(FOLD_LO <= ZK_SPARTAN_L);
// A Spartan round's grind is `grinding_bits(3)`, which the guest takes to be zero.
const _: () = assert!(verifier::grinding_bits(3) == 0);
/// The trees whose forms make rows: push and pull (the count tree's forms are linear).
const PRODUCT_TREES: usize = 2;

/// The rows the tables make, by table.
#[derive(Debug)]
pub(crate) struct TableRows {
    /// Per table, its constraints' product rows (JUMP's two, none elsewhere).
    pub constraints: Vec<usize>,
    /// Per table and product tree, its form's degree-2 monomials in `BTreeMap` order, `(a, b)` with `a <= b`.
    pub forms: Vec<[Vec<(usize, usize)>; PRODUCT_TREES]>,
    /// The JUMP table and its constraint's columns: the condition, its inverse, the flag.
    pub jump: (usize, [usize; 3]),
}

impl TableRows {
    pub fn new() -> Self {
        let tables = tables();
        let mut constraints = vec![0; N_TABLES];
        let mut jump = None;
        let mut forms = Vec::new();
        for (t, table) in tables.iter().enumerate() {
            let n = table.n_constraints();
            if n != 0 {
                // Only JUMP has constraints, both products of two columns (`layout.rs`, `jump_constraints`).
                assert!(jump.is_none() && n == 2, "the guest knows JUMP's two constraints only");
                let at = |name: &str| table.columns.iter().position(|c| c == name).expect("a JUMP column");
                jump = Some((t, [at("v_cond"), at("w"), at("b")]));
                constraints[t] = n;
            }
            let monomials = |tuples: &[Vec<verifier::layout::Form>]| {
                let mut set = BTreeSet::new();
                for coordinate in tuples.iter().flatten() {
                    for (monomial, _) in coordinate.terms() {
                        assert!(monomial.len() <= 2, "a form is of degree 2 at most");
                        if let [a, b] = *monomial {
                            assert!(a <= b, "a monomial's columns are sorted");
                            set.insert((a, b));
                        }
                    }
                }
                set.into_iter().collect::<Vec<_>>()
            };
            forms.push([monomials(table.flushes.push()), monomials(table.flushes.pull())]);
        }
        Self {
            constraints,
            forms,
            jump: jump.expect("a JUMP table"),
        }
    }

    /// Where table `t`'s rows start among the tables', and where tree `s`'s form's start.
    pub fn table_start(&self, t: usize) -> usize {
        (0..t).map(|u| self.table_rows(u)).sum()
    }

    pub fn form_start(&self, t: usize, s: usize) -> usize {
        self.table_start(t) + self.constraints[t] + self.forms[t][..s].iter().map(Vec::len).sum::<usize>()
    }

    fn table_rows(&self, t: usize) -> usize {
        self.constraints[t] + self.forms[t].iter().map(Vec::len).sum::<usize>()
    }

    /// The tables' product rows, the terminal's not counted.
    pub fn total(&self) -> usize {
        self.table_start(N_TABLES)
    }
}

/// The ring switch's hinted roots (`ring_target_zk`), from its map's challenges `f` then `g`: `f_p^(2^-(8p + 7))`, then
/// `g_b^(2^-b)`.
pub(crate) fn zk_ring_roots(map: &[verifier::E]) -> crate::hints::SubHints {
    let width = map.len() / 2;
    let root = |v: verifier::E, k: usize| (0..(128 - k) % 128).fold(v, |v, _| v * v);
    let roots = (0..width)
        .map(|p| root(map[p], width * p + width - 1))
        .chain((0..width).map(|b| root(map[width + b], b)))
        .map(lean_vm_core::cpu::from_scalar)
        .collect();
    vec![("zk_ring_roots", roots)]
}

/// Add the tables' rows and the ring switch's, outer Spartan's and row fold's constants to `map`, upstream's
/// placeholder map (whose coordinate terms it reads).
pub(crate) fn add_zk_table_placeholders(map: &mut BTreeMap<String, String>) {
    let rows = TableRows::new();
    let total = rows.total();
    let (mut a, mut b) = (vec![0; total], vec![0; total]);
    for t in 0..N_TABLES {
        for s in 0..PRODUCT_TREES {
            for (i, &(x, y)) in rows.forms[t][s].iter().enumerate() {
                (a[rows.form_start(t, s) + i], b[rows.form_start(t, s) + i]) = (x, y);
            }
        }
    }
    // Each product term of a table block's own coordinate terms: its tree's row for its monomial.
    let block_table = ints(map, "BLOCK_TABLE");
    let block_side = ints(map, "BLOCK_SIDE");
    let coord_off = ints(map, "BLOCK_COORD_OFF");
    let coord_count = ints(map, "BLOCK_COORD_COUNT");
    let term_off = ints(map, "COORD_TERM_OFF");
    let term_count = ints(map, "COORD_TERM_COUNT");
    let kind = ints(map, "TERM_TYPE");
    let (col_a, col_b) = (ints(map, "TERM_COL_A"), ints(map, "TERM_COL_B"));
    let mut term_row = vec![0; kind.len()];
    for block in 0..block_table.len() {
        let (t, s) = (block_table[block], block_side[block]);
        if t == N_TABLES {
            continue;
        }
        for c in coord_off[block]..coord_off[block] + coord_count[block] {
            for j in term_off[c]..term_off[c] + term_count[c] {
                if kind[j] != KIND_PROD {
                    continue;
                }
                assert!(s < PRODUCT_TREES, "the count tree has no product term");
                let key = (col_a[j].min(col_b[j]), col_a[j].max(col_b[j]));
                let at = rows.forms[t][s]
                    .iter()
                    .position(|&m| m == key)
                    .unwrap_or_else(|| panic!("table {t} tree {s}: the product {key:?} is in its form"));
                term_row[j] = rows.form_start(t, s) + at;
            }
        }
    }
    let mut set = |name: &str, value: String| {
        let previous = map.insert(format!("{name}_PLACEHOLDER"), value);
        assert!(previous.is_none(), "{name} is set twice");
    };
    set("ZK_TROWS", total.to_string());
    set("ZK_TROW_OFF", list((0..=N_TABLES).map(|t| rows.table_start(t))));
    // Per table, its push form's first row and its pull form's end: the forms' rows run between.
    set("ZK_FORM_OFF", list((0..N_TABLES).map(|t| rows.form_start(t, 0))));
    set("ZK_FORM_END", list((0..N_TABLES).map(|t| rows.table_start(t + 1))));
    set("ZK_FORM_A", list(&a));
    set("ZK_FORM_B", list(&b));
    set("ZK_TERM_ROW", list(&term_row));
    // The ring switch's points x^(2^-k) = x^(2^(128 - k)), k < 64.
    let ys: Vec<String> = (0..RING_K)
        .map(|k| {
            let y = (k..128).fold(verifier::E::GEN, |v, _| v * v);
            zkdsl_compiler::f128_literal(y)
        })
        .collect();
    set("ZK_RING_Y", format!("[{}]", ys.join(", ")));
    // y_k^i, for the row fold's Omega pass.
    let ypow: Vec<String> = (0..RING_K)
        .flat_map(|k| {
            let y = (k..128).fold(verifier::E::GEN, |v, _| v * v);
            std::iter::successors(Some(verifier::E::ONE), move |&p| Some(p * y)).take(RING_K)
        })
        .map(zkdsl_compiler::f128_literal)
        .collect();
    set("ZK_RING_YPOW", format!("[{}]", ypow.join(", ")));
    set("ZK_SPARTAN_L", ZK_SPARTAN_L.to_string());
    set("ZK_FOLD_LO", FOLD_LO.to_string());
    set(
        "ZK_TAU_GRIND",
        verifier::grinding_bits(ZK_SPARTAN_L as u128).to_string(),
    );
    let (jump, [cond, inv, flag]) = rows.jump;
    set("ZK_JUMP_TABLE", jump.to_string());
    set("ZK_JUMP_COND", cond.to_string());
    set("ZK_JUMP_INV", inv.to_string());
    set("ZK_JUMP_FLAG", flag.to_string());
}
