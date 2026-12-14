//! The verification of a zk-mode child inside an aggregation guest (`doc/zk-aggregation.md`): the host side of
//! `guests/zk_child.py`, whose `verify_sub_zk` verifies a zk-mode proof of a foreign program as upstream's
//! `verify_sub` verifies a plain one.
//!
//! The guest's constants are baked here: the zk-mode opening's shapes (`ZLIG_*`, below, read by `open_stacked_zk` as
//! upstream's `open_stacked` reads its `LIG_*`), the rows the record's tables make ([`tables`]) and the child shapes a
//! guest admits with their zk stacks ([`entries`]). The child's witness is [`entries::zk_child_hints`], a function of
//! its proof.
//!
//! A zk-mode opening (`doc/zk-mode.md`, sections 3.4 to 3.6) has a plain opening's levels, folds and trees; it differs
//! in its query counts (`WHIR_QUERIES_ZK`), so in every table a query count sets, and at level 0, whose leaves are
//! salted and whose rows are padded by `padding` coefficients per lane. The tables go in the map beside upstream's,
//! under the prefix `ZLIG_`; the caps the two share (a query's cells' stride, a squeezed word's windows, the buffers'
//! sizes) are raised to cover both.

use crate::child::{QUERY_WINDOW_BITS, merkle_cap_depth, merkle_hints};
use crate::hints::SubHints;
use crate::placeholders::placeholder_map;
use primitives::field::F128;
use std::collections::BTreeMap;
use std::ops::RangeInclusive;
use verifier::{INITIAL_FOLDING_FACTOR, MIN_LOG_INV_RATE};
use zkdsl_compiler::parse_with_replacements;

#[doc(hidden)]
pub mod check;
pub mod entries;
mod tables;
#[cfg(test)]
pub(crate) mod tests;
pub(crate) use entries::zk_child_hints;
pub use entries::{TZEL_CHILDREN, ZkChild};

const ZK_CHILD: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../guests/zk_child.py"));

// The guest reads the padding multiplier's factors past `What_kappa` as `W_1` and `W_2`.
const _: () = assert!(verifier::ZK_PADDING_FACTORS[0] == 1 && verifier::ZK_PADDING_FACTORS[1] == 2);

/// A zkDSL source split at its first function: its constants, then its functions.
fn split_at_functions(source: &str) -> (&str, &str) {
    let at = ["\ndef ", "\n@"]
        .iter()
        .filter_map(|next| source.find(next))
        .min()
        .map_or(source.len(), |at| at + 1);
    source.split_at(at)
}

/// Upstream's guest without its `main` ([`crate::tree::library`]) and `zk_child.py` joined, `zk_child.py`'s constants
/// after upstream's and its functions after upstream's (a program's constants precede its functions), then `main`.
fn zk_guest_source(main: &str) -> String {
    let library = crate::tree::library();
    let (constants, functions) = split_at_functions(&library);
    let (zk_constants, zk_functions) = split_at_functions(ZK_CHILD);
    [
        constants,
        "\n",
        zk_constants,
        "\n",
        functions,
        "\n\n",
        zk_functions,
        "\n\n",
        main,
    ]
    .concat()
}

/// The zk-mode children a guest admits, each a shape baked with its zk stack ([`ZkChild`]): the guest compiles an
/// opening arm for every stack size and rate they span, and refuses a child whose announcement is none of theirs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ZkShapes {
    pub children: &'static [ZkChild],
}

impl ZkShapes {
    /// TzEL's 11 programs at the protocol's rate 1/16 ([`TZEL_CHILDREN`]), the only shapes a TzEL leaf admits.
    pub const TZEL: Self = Self {
        children: &TZEL_CHILDREN,
    };

    /// The children's rates, `log_inv_rate`.
    fn rates(&self) -> RangeInclusive<usize> {
        let rates = || self.children.iter().map(|c| c.log_inv_rate);
        rates().min().expect("a child")..=rates().max().expect("a child")
    }

    /// The children's zk stack sizes, `log_2` of their words.
    fn sizes(&self) -> RangeInclusive<usize> {
        let sizes: Vec<usize> = self
            .children
            .iter()
            .map(|c| c.zk_stack().expect("an admitted shape has a zk stack").0.stack_log)
            .collect();
        *sizes.iter().min().expect("a child")..=*sizes.iter().max().expect("a child")
    }
}

/// The placeholders of a guest that verifies zk-mode children of `shapes` of a `2^kbc`-instruction program:
/// upstream's, the zk opening's, the record's tables' and the admitted entries'.
pub(crate) fn zk_placeholder_map(kbc: usize, shapes: &ZkShapes) -> BTreeMap<String, String> {
    let mut map = placeholder_map(kbc);
    add_zk_opening_placeholders(&mut map, shapes);
    tables::add_zk_table_placeholders(&mut map);
    entries::add_zk_child_placeholders(&mut map, kbc, shapes);
    map
}

/// The zk guest under `main`, its placeholders `extra`'s too, at least `2^min_log_size` instructions.
pub(crate) fn compile_zk_guest(
    main: &str,
    kbc: usize,
    shapes: &ZkShapes,
    extra: BTreeMap<String, String>,
    min_log_size: usize,
) -> isa::CompiledProgram {
    let mut map = zk_placeholder_map(kbc, shapes);
    map.extend(extra);
    let ast = parse_with_replacements(&zk_guest_source(main), &map).expect("the zk guest parses");
    zkdsl_compiler::compile_padded(&ast, min_log_size)
}

/// The words of a zk-mode level-0 leaf: its salt, then a plain leaf's `2^INITIAL_FOLDING_FACTOR` lanes.
pub(crate) const ZK_LEAF0_WORDS: usize = verifier::zk::SALT_WORDS + (1 << INITIAL_FOLDING_FACTOR);

/// A zk-mode opening's shape at one size and rate: [`verifier::derive_zk_config`] and the trees it implies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ZkShape {
    pub folds: Vec<usize>,
    pub queries: Vec<usize>,
    /// Coefficients each level-0 lane carries past its power of two; `padfold` has `padding + folds[0]`.
    pub padding: usize,
    pub log_message_columns: Vec<usize>,
    pub tree_depths: Vec<usize>,
}

impl ZkShape {
    /// The shape at `2^log_n` and rate `1/2^log_inv_rate`, `None` where the zk table has no entry.
    pub(crate) fn new(log_n: usize, log_inv_rate: usize) -> Option<Self> {
        Self::of(verifier::derive_zk_config(log_n, log_inv_rate).ok()?, log_n)
    }

    /// A stand-in for a candidate the zk table has no entry for: the plain shape, padded as a zk one would be. The
    /// guest compiles its arm from it and refuses the candidate (`ZLIG_VALID`).
    fn stand_in(log_n: usize, log_inv_rate: usize) -> Self {
        let config = verifier::derive_config(log_n, log_inv_rate).expect("every plain candidate has a shape");
        let padding = config.queries[0] + verifier::ZK_PADDING_EXTRA;
        Self::of(verifier::WhirConfig { padding, ..config }, log_n).unwrap()
    }

    fn of(config: verifier::WhirConfig, log_n: usize) -> Option<Self> {
        let log_message_columns: Vec<usize> = config
            .folds
            .iter()
            .scan(log_n, |cols, &fold| {
                *cols -= fold;
                Some(*cols)
            })
            .collect();
        let tree_depths = log_message_columns
            .iter()
            .zip(&config.log_inv_rates)
            .map(|(c, r)| c + r)
            .collect();
        Some(Self {
            folds: config.folds,
            queries: config.queries.to_vec(),
            padding: config.padding,
            log_message_columns,
            tree_depths,
        })
    }

    fn levels(&self) -> usize {
        self.folds.len()
    }

    /// `padfold`'s coefficients: the padding's, one more per level-0 fold.
    fn padfold_len(&self) -> usize {
        self.padding + self.folds[0]
    }

    fn yr_log_len(&self) -> usize {
        self.log_message_columns[self.levels() - 1]
    }

    /// A leaf's words: level 0's salt and lanes, a deeper level's E words two lanes each.
    fn leaf_words(&self, lv: usize) -> usize {
        if lv == 0 { ZK_LEAF0_WORDS } else { 1 << self.folds[lv] }
    }

    fn cap_depth(&self, lv: usize) -> usize {
        merkle_cap_depth(self.queries[lv], self.tree_depths[lv])
    }

    fn positions(&self, lv: usize) -> usize {
        128 / self.tree_depths[lv]
    }

    fn squeezes(&self, lv: usize) -> usize {
        self.queries[lv].div_ceil(self.positions(lv))
    }

    fn folds_before(&self, lv: usize) -> usize {
        self.folds[..lv].iter().sum()
    }

    fn positions_before(&self, lv: usize) -> usize {
        (0..lv).map(|l| self.squeezes(l) * self.positions(l)).sum()
    }

    fn positions_total(&self) -> usize {
        self.positions_before(self.levels())
    }

    /// The cells a query's walk dispatches on in one squeezed word: its positions, each its path's windows and its
    /// cap leaf's index (upstream's `decode_query_windows`).
    fn windows(&self, lv: usize) -> usize {
        let path = self.tree_depths[lv] - self.cap_depth(lv);
        self.positions(lv) * (path / QUERY_WINDOW_BITS + 1)
    }

    /// The guest's shape assumptions, as upstream's `opening_placeholders` asserts them of a plain shape.
    fn check(&self) {
        assert_eq!(
            self.folds[0], INITIAL_FOLDING_FACTOR,
            "level 0 folds by INITIAL_FOLDING_FACTOR"
        );
        assert!(self.levels() > 1, "a zk-mode level 0 is never the final level");
        assert!(self.yr_log_len() <= self.folds[0], "the residual fits the lane fold");
        assert!(
            self.folds.iter().all(|&k| k <= 8),
            "a high part's index has at most 3 bits"
        );
        for lv in 0..self.levels() {
            let (bytes, words) = if lv == 0 {
                (8 * self.leaf_words(lv), self.leaf_words(lv))
            } else {
                (16 * self.leaf_words(lv), self.leaf_words(lv))
            };
            assert!(
                bytes <= 1024 && words % 4 == 0,
                "a Merkle row the guest packs four words to two cells"
            );
            let (cap, path) = (self.cap_depth(lv), self.tree_depths[lv] - self.cap_depth(lv));
            assert!((2..=8).contains(&cap), "a cap of {cap} levels");
            assert!(
                path % QUERY_WINDOW_BITS == 0 && (1..=4).contains(&(path / QUERY_WINDOW_BITS)),
                "a walked path of {path} levels"
            );
        }
    }
}

/// A list placeholder's value: `[a, b, ...]`.
pub(crate) fn list<T: ToString>(values: impl IntoIterator<Item = T>) -> String {
    let values: Vec<String> = values.into_iter().map(|v| v.to_string()).collect();
    format!("[{}]", values.join(", "))
}

/// An integer-list placeholder of `map`.
pub(crate) fn ints(map: &BTreeMap<String, String>, name: &str) -> Vec<usize> {
    let value = &map[&format!("{name}_PLACEHOLDER")];
    let inner = value.trim().trim_start_matches('[').trim_end_matches(']');
    inner
        .split(',')
        .map(str::trim)
        .filter(|v| !v.is_empty())
        .map(|v| v.parse().unwrap_or_else(|_| panic!("{name}: an integer list")))
        .collect()
}

/// Raise the integer placeholder `name` to at least `value`.
fn raise(map: &mut BTreeMap<String, String>, name: &str, value: usize) {
    let key = format!("{name}_PLACEHOLDER");
    let current: usize = map[&key].parse().expect("an integer placeholder");
    map.insert(key, current.max(value).to_string());
}

/// Every candidate's row, rates outer: its shape, or a stand-in where the zk table has none ([`ZkShape::stand_in`]),
/// and whether it is admitted.
fn rows(shapes: &ZkShapes) -> Vec<(ZkShape, bool)> {
    let sizes = shapes.sizes();
    shapes
        .rates()
        .flat_map(|r| {
            sizes.clone().map(move |m| match ZkShape::new(m, r) {
                Some(shape) => (shape, true),
                None => (ZkShape::stand_in(m, r), false),
            })
        })
        .collect()
}

/// The padding multiplier's shifts at a candidate (`verifier::zk_padding_factor`): `W_i(s)` for `i` in `kappa, 1, 2`,
/// unnormalized, `s = 2^(kappa + r)` the first point past level 0's domain. The guest keeps `W_i(x)` unnormalized and
/// folds the normalizers into `padfold`'s coefficients.
fn what_shifts(log_n: usize, log_inv_rate: usize) -> [u64; 3] {
    let kappa = log_n - INITIAL_FOLDING_FACTOR;
    let what = verifier::Subspace::new(kappa).at(verifier::K(1 << (kappa + log_inv_rate)));
    let roots = verifier::subspace_roots(kappa);
    let unnormalized = |i: usize| (what[i] * roots[i]).0;
    let [a, b] = verifier::ZK_PADDING_FACTORS;
    [unnormalized(kappa), unnormalized(a), unnormalized(b)]
}

/// Add the zk-mode opening's tables to `map`, upstream's placeholder map for the node's guest, and raise the caps the
/// zk openings share with upstream's functions.
///
/// The tables are rate-major, as upstream's `LIG_*`: a candidate's scalars at `m_idx + r ZLIG_N_LOG_SIZES`, its
/// levels' at `(m_idx + r ZLIG_N_LOG_SIZES) ZLIG_MAX_LEVELS + lvl`. The geometry (folds, columns, the residual) does not
/// depend on the rate, so the guest reads it at rate 0's row.
pub(crate) fn add_zk_opening_placeholders(map: &mut BTreeMap<String, String>, shapes: &ZkShapes) {
    let (rates, sizes) = (shapes.rates(), shapes.sizes());
    let n_sizes = sizes.clone().count();
    let rows = rows(shapes);
    rows.iter().for_each(|(shape, _)| shape.check());
    for (i, (shape, _)) in rows.iter().enumerate() {
        let geometry = &rows[i % n_sizes].0;
        assert_eq!(
            (&shape.folds, &shape.log_message_columns),
            (&geometry.folds, &geometry.log_message_columns),
            "a candidate's geometry depends on its rate"
        );
    }
    let max_levels = rows.iter().map(|(c, _)| c.levels()).max().unwrap();
    let mut set = |name: &str, value: String| {
        let previous = map.insert(format!("{name}_PLACEHOLDER"), value);
        assert!(previous.is_none(), "{name} is set twice");
    };
    set("ZK_INITIAL_FOLDS", INITIAL_FOLDING_FACTOR.to_string());
    set("ZLIG_MIN_LOG_SIZE", sizes.start().to_string());
    set("ZLIG_N_LOG_SIZES", n_sizes.to_string());
    set("ZLIG_RATE0", (rates.start() - MIN_LOG_INV_RATE).to_string());
    set("ZLIG_N_RATES", rates.clone().count().to_string());
    set("ZLIG_MAX_LEVELS", max_levels.to_string());
    set("ZLIG_LEAF0_CELLS", (ZK_LEAF0_WORDS / 2).to_string());
    set("ZLIG_SALT_CELLS", (verifier::zk::SALT_WORDS / 2).to_string());
    set("ZK_UNIFORM_LANES", list(verifier::zk::UNIFORM_LANES));
    set("ZK_N_UNIFORM", verifier::zk::UNIFORM_LANES.len().to_string());
    // The `W_i(x)` a level-0 query keeps, `i < ZK_WS_CAP`: the bits of every high-part and `padfold` index, and M's
    // `W_1` and `W_2`. The query's chain makes `W_i` for `i` up to level 0's columns only.
    let bits = |n: usize| (usize::BITS - n.leading_zeros()) as usize;
    let ws_cap = rows
        .iter()
        .map(|(c, _)| bits(c.padfold_len() - 1))
        .max()
        .unwrap()
        .max(3);
    for (c, _) in &rows {
        assert!(
            bits(c.padfold_len() - 1).max(3) <= c.log_message_columns[0] + 1,
            "a level-0 query's W_i past its columns"
        );
    }
    set("ZK_WS_CAP", ws_cap.to_string());
    set(
        "ZLIG_PF_CAP",
        rows.iter().map(|(c, _)| c.padfold_len()).max().unwrap().to_string(),
    );
    set(
        "ZLIG_WHAT_S",
        list(rates.flat_map(|r| sizes.clone().flat_map(move |m| what_shifts(m, r).map(|w| w as usize)))),
    );
    type Scalar = fn(&ZkShape) -> usize;
    type Level = fn(&ZkShape, usize) -> usize;
    set("ZLIG_VALID", list(rows.iter().map(|&(_, valid)| usize::from(valid))));
    let per_candidate: [(&str, Scalar); 7] = [
        ("ZLIG_N_LEVELS", ZkShape::levels),
        ("ZLIG_YR_LEVEL", |c| c.levels() - 1),
        ("ZLIG_YR_LOG_LEN", ZkShape::yr_log_len),
        ("ZLIG_YR_LEN", |c| 1 << c.yr_log_len()),
        ("ZLIG_TOTAL_FOLDS", |c| c.folds.iter().sum()),
        ("ZLIG_POS_TOTAL", ZkShape::positions_total),
        ("ZLIG_PADDING", |c| c.padding),
    ];
    for (name, f) in per_candidate {
        set(name, list(rows.iter().map(|(c, _)| f(c))));
    }
    let per_level: [(&str, Level); 12] = [
        ("ZLIG_QUERIES", |c, lv| c.queries[lv]),
        ("ZLIG_FOLDS", |c, lv| c.folds[lv]),
        // Level 0's leaf is K words, two a cell; a deeper one E words, one a cell.
        ("ZLIG_LEAF_CELLS", |c, lv| {
            if lv == 0 { c.leaf_words(0) / 2 } else { c.leaf_words(lv) }
        }),
        ("ZLIG_TREE_DEPTH", |c, lv| c.tree_depths[lv]),
        ("ZLIG_CAP_DEPTH", ZkShape::cap_depth),
        ("ZLIG_SQUEEZES", ZkShape::squeezes),
        ("ZLIG_LOG_MSG_COLS", |c, lv| c.log_message_columns[lv]),
        ("ZLIG_RESIDUAL_FOLD_OFF", |c, lv| c.folds_before(lv + 1)),
        ("ZLIG_RESIDUAL_PREFIX_LEN", |c, lv| {
            c.log_message_columns[lv] - c.yr_log_len()
        }),
        ("ZLIG_HIGH_BITS", |c, lv| {
            c.folds[lv].next_power_of_two().trailing_zeros() as usize
        }),
        ("ZLIG_FOLDS_OFF", ZkShape::folds_before),
        ("ZLIG_POS_OFF", ZkShape::positions_before),
    ];
    for (name, f) in per_level {
        let values = rows.iter().flat_map(|(c, _)| {
            let mut row: Vec<usize> = (0..c.levels()).map(|lv| f(c, lv)).collect();
            row.resize(max_levels, 0);
            row
        });
        set(name, list(values));
    }
    let most = |f: Level| {
        rows.iter()
            .flat_map(|(c, _)| (0..c.levels()).map(move |lv| f(c, lv)))
            .max()
            .unwrap()
    };
    raise(
        map,
        "LIG_POS_CAP",
        rows.iter().map(|(c, _)| c.positions_total()).max().unwrap(),
    );
    raise(map, "QUERY_WINDOWS_CAP", most(ZkShape::windows));
    raise(map, "LIG_LOG_MSG_COLS_CAP", most(|c, lv| c.log_message_columns[lv]));
    raise(map, "YR_LOG_CAP", most(|c, _| c.yr_log_len()));
    raise(
        map,
        "LIG_ROW_CAP",
        most(|c, lv| if lv == 0 { 0 } else { c.leaf_words(lv) }),
    );
}

/// A zk stack opening's Merkle witness, as the guest walks it (`level_queries_zk`, then upstream's `level_queries`):
/// upstream's [`merkle_hints`] at the zk shape, level 0's rows its `lanes` lanes alone, then each distinct level-0
/// position's salt, in increasing order (`zk_leaf_salts`). A function of the proof's openings.
pub(crate) fn zk_merkle_hints(shape: &ZkShape, lanes: usize, openings: &[Vec<verifier::MerklePath>]) -> SubHints {
    let lanes_0 = 1 << INITIAL_FOLDING_FACTOR;
    let salt = verifier::zk::SALT_WORDS;
    let mut hints = merkle_hints(&shape.queries, &shape.tree_depths, lanes_0 + salt - lanes, openings);
    let mut level0: Vec<&verifier::MerklePath> = openings[0].iter().collect();
    level0.sort_by_key(|path| path.leaf_index);
    level0.dedup_by_key(|path| path.leaf_index);
    for path in level0 {
        let words = &path.leaf[lanes_0 - lanes..][..salt];
        hints.push(("zk_leaf_salts", words.iter().map(|w| F128::new(w.0, 0)).collect()));
    }
    hints
}
