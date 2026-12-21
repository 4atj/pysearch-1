use super::*;
use crate::progress;

// -----------------------------------------------------------------------------
// PER-LEVEL BUCKET & HASH INDEX (Accelerates exact-goal CPU leaf matching)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub struct CpuOut0Slot {
    out0: Num,
    start: u32,
    len: u32,
}

pub struct CacheLevelIndex {
    pub buckets: Vec<(Num, u32, u32)>,
    hash_slots: Vec<CpuOut0Slot>,
    hash_mask: usize,
}

#[inline(always)]
fn hash_num(v: Num) -> u64 {
    hash_u64(v.to_u64())
}

impl CacheLevelIndex {
    fn new(level: &CacheLevel, need_hash: bool) -> Self {
        let mut buckets = Vec::with_capacity(level.out0_buckets.len());
        let mut start = 0u32;
        for &(out0, len) in &level.out0_buckets {
            buckets.push((out0, start, len));
            start += len;
        }

        if !need_hash || buckets.is_empty() {
            return Self {
                buckets,
                hash_slots: Vec::new(),
                hash_mask: 0,
            };
        }

        let mut runs: Vec<(Num, u32, u32)> = Vec::with_capacity(buckets.len());
        for &(out0, b_start, b_len) in &buckets {
            if let Some(last) = runs.last_mut() {
                if last.0 == out0 {
                    last.2 += b_len;
                    continue;
                }
            }
            runs.push((out0, b_start, b_len));
        }

        let cap = (runs.len() * 2).max(16).next_power_of_two();
        let hash_mask = cap - 1;
        let mut hash_slots = vec![
            CpuOut0Slot {
                out0: 0,
                start: 0,
                len: 0,
            };
            cap
        ];
        for (out0, r_start, r_len) in runs {
            let mut pos = (hash_num(out0) as usize) & hash_mask;
            while hash_slots[pos].len != 0 {
                pos = (pos + 1) & hash_mask;
            }
            hash_slots[pos] = CpuOut0Slot {
                out0,
                start: r_start,
                len: r_len,
            };
        }

        Self {
            buckets,
            hash_slots,
            hash_mask,
        }
    }

    #[inline(always)]
    fn lookup_out0<'a>(&self, exprs: &'a [Expr], target: Num) -> &'a [Expr] {
        if self.hash_slots.is_empty() {
            return &[];
        }
        let mut pos = (hash_num(target) as usize) & self.hash_mask;
        loop {
            let slot = self.hash_slots[pos];
            if slot.len == 0 {
                return &[];
            }
            if slot.out0 == target {
                let start = slot.start as usize;
                return &exprs[start..start + slot.len as usize];
            }
            pos = (pos + 1) & self.hash_mask;
        }
    }
}

pub fn build_cache_indices(cache: &Cache, need_hash: bool) -> Vec<CacheLevelIndex> {
    cache
        .par_iter()
        .map(|lvl| CacheLevelIndex::new(lvl, need_hash))
        .collect()
}

// -----------------------------------------------------------------------------
// BUCKETED EXPR LOGIC (Used when MatcherConfig::MAX_BUCKET_SIZE is Some(_))
// -----------------------------------------------------------------------------

fn save_bucket(
    cn: &mut Vec<Expr>,
    bucket: &mut Vec<Expr>,
    out0: Num,
    n: usize,
    cache: &Cache,
    cache_indices: &[CacheLevelIndex],
    hashset_cache: &HashSetCache,
) {
    if bucket.is_empty() {
        return;
    }
    let _rec = progress::recursion_guard();
    for expr in bucket.iter() {
        let uses_required_vars = expr
            .var_count
            .iter()
            .zip(INPUTS.iter())
            .all(|(&c, i)| c >= i.min_uses);

        if uses_required_vars && Matcher::match_all(expr) {
            progress::println_match(format_args!("{expr}"));
        }
    }

    if !MatcherConfig::MATCH_1BY1 && is_leaf_expr(bucket[0].op_idx, n) {
        bucket.clear();
        return;
    }

    let check_conflict =
        n <= MatcherConfig::MAX_CONFLICT_LENGTH && n <= MAX_CACHE_LENGTH && !HAS_UNLIMITED_VAR;
    let check_hash = n <= BUCKETED_HASH_DEDUPE_MAX_LVL;
    if check_conflict || check_hash {
        bucket.retain(|expr| {
            if check_conflict {
                let cant_use_more_vars = expr
                    .var_count
                    .iter()
                    .zip(INPUTS.iter())
                    .all(|(&c, inp)| c == inp.max_uses);
                if cant_use_more_vars && Matcher::output_has_conflict(&expr.output) {
                    return false;
                }
            }
            if check_hash
                && hashset_cache
                    .get::<NonNullExpr>(&expr.into())
                    .is_some_and(|e| e.as_ref().prec() >= expr.prec())
            {
                return false;
            }
            true
        });
        if bucket.is_empty() {
            return;
        }
    }

    if n > MAX_CACHE_LENGTH {
        for dfs_len in n + 1 + MIN_BINARY_OP_LEN..=MAX_LENGTH {
            find_binary_expressions_bucketed::<true>(
                cn,
                cache,
                cache_indices,
                hashset_cache,
                dfs_len,
                n,
                bucket,
                out0,
            );
        }
        if n + 1 <= MAX_LENGTH && bucket[0].prec() >= UnaryOp::PREC {
            find_unary_expressions_bucketed(
                cn,
                cache,
                cache_indices,
                hashset_cache,
                n + 1,
                bucket,
                out0,
                true,
            );
            progress::advance_work(
                (bucket.len() as u64).saturating_mul(UNARY_OPERATORS.len() as u64),
            );
        }
        if !is_leaf_expr(OP_INDEX_PARENS, n + 2) {
            find_parens_expressions_bucketed(
                cn,
                cache,
                cache_indices,
                hashset_cache,
                n + 2,
                bucket,
                out0,
            );
            progress::advance_work(bucket.len() as u64);
        }
        bucket.clear();
    } else {
        cn.append(bucket);
    }
}

#[inline(always)]
fn outer_all_dims_ok<Op: BinaryOpSpec, const IS_BWD: bool>(e_outer: &Expr) -> bool {
    for d in 1..GOAL.len() {
        let xo = e_outer.output[d];
        let g = GOAL[d];
        let skip_err = ERROR_VALUE.is_some() && (Some(xo) == ERROR_VALUE || Some(g) == ERROR_VALUE);
        if !skip_err && !Op::outer_dim_ok(IS_BWD, xo, g) {
            return false;
        }
    }
    true
}

#[inline]
fn find_binary_operators_bucketed_leaf<Op: BinaryOpSpec, const IS_BWD: bool>(
    outer_slice: &[Expr],
    inner_slice: &[Expr],
    n: usize,
    op_idx: OpIndex,
) {
    let op_def = const { BinaryOp::of::<Op>() };
    for e_outer in outer_slice {
        if const { Op::NEEDS_OUTER_ALL_DIMS } && !outer_all_dims_ok::<Op, IS_BWD>(e_outer) {
            continue;
        }
        for e_inner in inner_slice {
            if e_outer.is_literal() && e_inner.is_literal() {
                continue;
            }
            let Some(var_count) = add_var_counts(e_outer.var_count, e_inner.var_count, n) else {
                continue;
            };
            let (el, er) = if IS_BWD {
                (e_inner, e_outer)
            } else {
                (e_outer, e_inner)
            };
            if can_apply_bin::<Op>(el, er) {
                if const { MatcherConfig::MATCH_1BY1 } {
                    if Matcher::match_binary_1by1(el, er, op_idx, &op_def) {
                        progress::println_match(format_args!("{el}{op_idx}{er}"));
                    }
                } else if let Some(output) = vec_apply_bin::<Op>(el.output.clone(), &er.output) {
                    let uses_required_vars = var_count
                        .iter()
                        .zip(INPUTS.iter())
                        .all(|(&c, i)| c >= i.min_uses);
                    if uses_required_vars {
                        let expr = Expr::bin(el.into(), er.into(), op_idx, var_count, output);
                        if Matcher::match_all(&expr) {
                            progress::println_match(format_args!("{expr}"));
                        }
                    }
                }
            }
        }
    }
}

#[inline(always)]
fn run_bucketed_leaf_dir<Op: BinaryOpSpec, const IS_BWD: bool>(
    bucket: &[Expr],
    out0: Num,
    cache_level: &CacheLevel,
    level_idx: &CacheLevelIndex,
    n: usize,
    op_idx: OpIndex,
) {
    let goal0 = GOAL[0];
    let solve =
        if ERROR_VALUE.is_some() && (Some(out0) == ERROR_VALUE || Some(goal0) == ERROR_VALUE) {
            CpuOut0Solve::BucketScan
        } else {
            Op::solve_out0(IS_BWD, out0, goal0)
        };

    match solve {
        CpuOut0Solve::None => {}
        CpuOut0Solve::Targets(targets, n_targets) => {
            for ti in 0..n_targets {
                let inner_slice = level_idx.lookup_out0(&cache_level.exprs, targets[ti]);
                if !inner_slice.is_empty() {
                    find_binary_operators_bucketed_leaf::<Op, IS_BWD>(
                        bucket,
                        inner_slice,
                        n,
                        op_idx,
                    );
                }
            }
        }
        CpuOut0Solve::ShiftInline => {
            for shift in 0..Num::BITS {
                if Op::shift_matches(out0, shift, goal0) {
                    let inner_slice = level_idx.lookup_out0(&cache_level.exprs, shift as Num);
                    if !inner_slice.is_empty() {
                        find_binary_operators_bucketed_leaf::<Op, IS_BWD>(
                            bucket,
                            inner_slice,
                            n,
                            op_idx,
                        );
                    }
                }
            }
        }
        CpuOut0Solve::BucketScan => {
            let (b_start, b_end) = Op::bucket_slice_range(IS_BWD, out0, goal0, &level_idx.buckets);
            for &(out0_other, start, len) in &level_idx.buckets[b_start..b_end] {
                let (l0, r0) = if IS_BWD {
                    (out0_other, out0)
                } else {
                    (out0, out0_other)
                };
                if apply_bin_::<Op>(l0, r0) == Some(goal0) {
                    let inner_slice = &cache_level.exprs[start as usize..(start + len) as usize];
                    find_binary_operators_bucketed_leaf::<Op, IS_BWD>(
                        bucket,
                        inner_slice,
                        n,
                        op_idx,
                    );
                }
            }
        }
    }
}

const PROGRESS_WORK_CHUNK: u64 = 4096;

#[inline]
fn find_binary_operators_bucketed<Op: BinaryOpSpec>(
    cn: &mut Vec<Expr>,
    bucket_left: &[Expr],
    bucket_right: &[Expr],
    n: usize,
    out0: Num,
    cache: &Cache,
    cache_indices: &[CacheLevelIndex],
    hashset_cache: &HashSetCache,
    new_bucket: &mut Vec<Expr>,
    op_idx: OpIndex,
    check_match: bool,
) {
    let op_def = const { BinaryOp::of::<Op>() };
    let max_bucket_size = MatcherConfig::MAX_BUCKET_SIZE.unwrap();
    let mut pending = 0u64;
    for el in bucket_left {
        for er in bucket_right {
            pending += 1;
            if pending >= PROGRESS_WORK_CHUNK {
                progress::advance_work(pending);
                pending = 0;
            }
            if el.is_literal() && er.is_literal() {
                continue;
            }
            let Some(var_count) = add_var_counts(el.var_count, er.var_count, n) else {
                continue;
            };
            if can_apply_bin::<Op>(el, er) {
                if check_match {
                    if Matcher::match_binary_1by1(el, er, op_idx, &op_def) {
                        progress::println_match(format_args!("{el}{op_idx}{er}"));
                    }
                } else if let Some(output) = vec_apply_bin::<Op>(el.output.clone(), &er.output) {
                    new_bucket.push(Expr::bin(el.into(), er.into(), op_idx, var_count, output));

                    if new_bucket.len() == max_bucket_size {
                        if pending > 0 {
                            progress::advance_work(pending);
                            pending = 0;
                        }
                        save_bucket(cn, new_bucket, out0, n, cache, cache_indices, hashset_cache);
                    }
                }
            }
        }
    }
    if pending > 0 {
        progress::advance_work(pending);
    }
    if !new_bucket.is_empty() {
        save_bucket(cn, new_bucket, out0, n, cache, cache_indices, hashset_cache);
    }
}

#[inline(always)]
fn visit_bucketed_nonleaf_binary_op<const BI_DIRECTIONAL: bool, Op: BinaryOpSpec>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    cache_indices: &[CacheLevelIndex],
    hashset_cache: &HashSetCache,
    n: usize,
    bucket: &[Expr],
    other_slice: &[Expr],
    out0: Num,
    out0_other: Num,
    bucket_prec: Option<Prec>,
    new_bucket: &mut Vec<Expr>,
    op_idx: OpIndex,
) {
    let op_prec = Op::PREC;

    let can_apply_left = if let Some(bp) = bucket_prec {
        if Op::RIGHT_ASSOC {
            bp > op_prec
        } else {
            bp >= op_prec
        }
    } else {
        true
    };

    let can_apply_right = if BI_DIRECTIONAL {
        if let Some(bp) = bucket_prec {
            if Op::RIGHT_ASSOC {
                bp >= op_prec
            } else {
                bp > op_prec
            }
        } else {
            true
        }
    } else {
        false
    };

    let is_leaf = is_leaf_expr(op_idx, n);
    let check_match = MatcherConfig::MATCH_1BY1 && is_leaf;
    let pair_units = (bucket.len() as u64).saturating_mul(other_slice.len() as u64);

    if can_apply_left {
        let mut searched = false;
        if let Some(new_out0) = apply_bin_::<Op>(out0, out0_other) {
            if !is_leaf || Matcher::new().match_one(0, new_out0) {
                find_binary_operators_bucketed::<Op>(
                    cn,
                    bucket,
                    other_slice,
                    n,
                    new_out0,
                    cache,
                    cache_indices,
                    hashset_cache,
                    new_bucket,
                    op_idx,
                    check_match,
                );
                searched = true;
            }
        }
        if !searched {
            progress::advance_work(pair_units);
        }
    } else {
        progress::advance_work(pair_units);
    }

    if can_apply_right {
        let mut searched = false;
        if let Some(new_out0) = apply_bin_::<Op>(out0_other, out0) {
            if !is_leaf || Matcher::new().match_one(0, new_out0) {
                find_binary_operators_bucketed::<Op>(
                    cn,
                    other_slice,
                    bucket,
                    n,
                    new_out0,
                    cache,
                    cache_indices,
                    hashset_cache,
                    new_bucket,
                    op_idx,
                    check_match,
                );
                searched = true;
            }
        }
        if !searched {
            progress::advance_work(pair_units);
        }
    }
}

macro_rules! gen_bucketed_bin {
    ($([$idx:expr => $Op:ty]),* $(,)?) => {
        #[inline(always)]
        #[allow(unused_variables)]
        fn find_binary_expressions_bucketed_for_len<const BI_DIRECTIONAL: bool, const OP_LEN: usize>(
            cn: &mut Vec<Expr>,
            cache: &Cache,
            cache_indices: &[CacheLevelIndex],
            hashset_cache: &HashSetCache,
            n: usize,
            k: usize,
            bucket: &[Expr],
            out0: Num,
            bucket_prec: Option<Prec>,
            new_bucket: &mut Vec<Expr>,
        ) {
            if const { (BINARY_OP_LEN_MASK & (1u16 << OP_LEN)) == 0 } || n <= k + OP_LEN {
                return;
            }
            let other_lvl = n - k - OP_LEN;
            let cache_level = &cache[other_lvl];
            let level_idx = &cache_indices[other_lvl];
            if level_idx.buckets.is_empty() {
                return;
            }

            // 1. Exact-goal leaf pass: O(1) hash probe / sorted range slice
            if const { MatcherConfig::EXACT_GOAL } {
                $(
                    if const { <$Op as BinaryOpSpec>::NAME.len() == OP_LEN } {
                        let op_idx = OP_BINARY_INDEX_TABLE[$idx];
                        if is_leaf_expr(op_idx, n)
                            && !(const { !GOAL_IS_BINARY && <$Op as BinaryOpSpec>::IS_BINARY_ONLY })
                        {
                            let op_prec = <$Op as BinaryOpSpec>::PREC;
                            let can_apply_left = if let Some(bp) = bucket_prec {
                                if <$Op as BinaryOpSpec>::RIGHT_ASSOC { bp > op_prec } else { bp >= op_prec }
                            } else {
                                true
                            };
                            let can_apply_right = if BI_DIRECTIONAL {
                                if let Some(bp) = bucket_prec {
                                    if <$Op as BinaryOpSpec>::RIGHT_ASSOC { bp >= op_prec } else { bp > op_prec }
                                } else {
                                    true
                                }
                            } else {
                                false
                            };
                            if can_apply_left {
                                run_bucketed_leaf_dir::<$Op, false>(
                                    bucket, out0, cache_level, level_idx, n, op_idx,
                                );
                                progress::advance_work(bucket.len() as u64);
                            }
                            if can_apply_right {
                                run_bucketed_leaf_dir::<$Op, true>(
                                    bucket, out0, cache_level, level_idx, n, op_idx,
                                );
                                progress::advance_work(bucket.len() as u64);
                            }
                        }
                    }
                )*
            }

            // 2. Non-leaf (or non-exact matcher) pass
            let mut has_nonleaf = !MatcherConfig::EXACT_GOAL;
            if !has_nonleaf {
                $(
                    if const { <$Op as BinaryOpSpec>::NAME.len() == OP_LEN } {
                        if !is_leaf_expr(OP_BINARY_INDEX_TABLE[$idx], n) {
                            has_nonleaf = true;
                        }
                    }
                )*
            }
            if has_nonleaf {
                for &(out0_other, start, len) in &level_idx.buckets {
                    let other_slice = &cache_level.exprs[start as usize..(start + len) as usize];
                    $(
                        if const { <$Op as BinaryOpSpec>::NAME.len() == OP_LEN } {
                            let op_idx = OP_BINARY_INDEX_TABLE[$idx];
                            if !MatcherConfig::EXACT_GOAL || !is_leaf_expr(op_idx, n) {
                                visit_bucketed_nonleaf_binary_op::<BI_DIRECTIONAL, $Op>(
                                    cn,
                                    cache,
                                    cache_indices,
                                    hashset_cache,
                                    n,
                                    bucket,
                                    other_slice,
                                    out0,
                                    out0_other,
                                    bucket_prec,
                                    new_bucket,
                                    op_idx,
                                );
                            }
                        }
                    )*
                }
            }
        }
    };
}
crate::params::for_each_binary_op!(gen_bucketed_bin);

pub fn find_binary_expressions_bucketed<const BI_DIRECTIONAL: bool>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    cache_indices: &[CacheLevelIndex],
    hashset_cache: &HashSetCache,
    n: usize,
    k: usize,
    bucket: &[Expr],
    out0: Num,
) {
    let mut new_bucket = Vec::new();
    let bucket_prec = if BI_DIRECTIONAL {
        Some(bucket[0].prec())
    } else {
        None
    };

    find_binary_expressions_bucketed_for_len::<BI_DIRECTIONAL, 0>(
        cn,
        cache,
        cache_indices,
        hashset_cache,
        n,
        k,
        bucket,
        out0,
        bucket_prec,
        &mut new_bucket,
    );
    find_binary_expressions_bucketed_for_len::<BI_DIRECTIONAL, 1>(
        cn,
        cache,
        cache_indices,
        hashset_cache,
        n,
        k,
        bucket,
        out0,
        bucket_prec,
        &mut new_bucket,
    );
    find_binary_expressions_bucketed_for_len::<BI_DIRECTIONAL, 2>(
        cn,
        cache,
        cache_indices,
        hashset_cache,
        n,
        k,
        bucket,
        out0,
        bucket_prec,
        &mut new_bucket,
    );
    find_binary_expressions_bucketed_for_len::<BI_DIRECTIONAL, 3>(
        cn,
        cache,
        cache_indices,
        hashset_cache,
        n,
        k,
        bucket,
        out0,
        bucket_prec,
        &mut new_bucket,
    );
    find_binary_expressions_bucketed_for_len::<BI_DIRECTIONAL, 4>(
        cn,
        cache,
        cache_indices,
        hashset_cache,
        n,
        k,
        bucket,
        out0,
        bucket_prec,
        &mut new_bucket,
    );
    find_binary_expressions_bucketed_for_len::<BI_DIRECTIONAL, 5>(
        cn,
        cache,
        cache_indices,
        hashset_cache,
        n,
        k,
        bucket,
        out0,
        bucket_prec,
        &mut new_bucket,
    );
}

#[inline(always)]
fn visit_bucketed_unary_op<Op: UnaryOpSpec>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    cache_indices: &[CacheLevelIndex],
    hashset_cache: &HashSetCache,
    n: usize,
    bucket: &[Expr],
    out0: Num,
    same_op: bool,
    new_bucket: &mut Vec<Expr>,
    op_idx: OpIndex,
) {
    if const { MatcherConfig::EXACT_GOAL && !GOAL_IS_BINARY && Op::IS_BINARY_ONLY }
        && is_leaf_expr(op_idx, n)
    {
        return;
    }

    let new_out0 = apply_unary_::<Op>(out0);
    let is_leaf = is_leaf_expr(op_idx, n);
    let check_match = MatcherConfig::MATCH_1BY1 && is_leaf;

    if !is_leaf || Matcher::new().match_one(0, new_out0) {
        let op_def = const { UnaryOp::of::<Op>() };
        for er in bucket {
            if !can_use_required_vars(er.var_count, n) {
                continue;
            }
            let ok = if same_op {
                Op::can_apply(er)
            } else {
                can_apply_unary::<Op>(er)
            };
            if ok {
                if check_match {
                    if Matcher::match_unary_1by1(er, op_idx, &op_def) {
                        progress::println_match(format_args!("{op_idx}{er}"));
                    }
                } else {
                    new_bucket.push(Expr::unary(
                        er,
                        op_idx,
                        vec_apply_unary::<Op>(er.output.clone()),
                    ));
                }
            }
        }
        if !new_bucket.is_empty() {
            save_bucket(
                cn,
                new_bucket,
                new_out0,
                n,
                cache,
                cache_indices,
                hashset_cache,
            );
        }
    }
}

macro_rules! gen_bucketed_unary {
    ($([$idx:expr => $Op:ty]),* $(,)?) => {
        #[allow(unused_variables, unused_mut)]
        pub fn find_unary_expressions_bucketed(
            cn: &mut Vec<Expr>,
            cache: &Cache,
            cache_indices: &[CacheLevelIndex],
            hashset_cache: &HashSetCache,
            n: usize,
            bucket: &[Expr],
            out0: Num,
            same_op: bool,
        ) {
            let mut new_bucket = Vec::new();
            $(
                visit_bucketed_unary_op::<$Op>(
                    cn,
                    cache,
                    cache_indices,
                    hashset_cache,
                    n,
                    bucket,
                    out0,
                    same_op,
                    &mut new_bucket,
                    OP_UNARY_INDEX_TABLE[$idx],
                );
            )*
        }
    };
}
crate::params::for_each_unary_op!(gen_bucketed_unary);

pub fn find_parens_expressions_bucketed(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    cache_indices: &[CacheLevelIndex],
    hashset_cache: &HashSetCache,
    n: usize,
    bucket: &[Expr],
    out0: Num,
) {
    if n < 4 || is_leaf_expr(OP_INDEX_PARENS, n) {
        return;
    }

    let mut new_bucket = Vec::with_capacity(bucket.len());
    for er in bucket {
        if can_use_required_vars(er.var_count, n) && er.op_idx < OP_INDEX_PARENS {
            new_bucket.push(Expr::parens(er));
        }
    }
    if !new_bucket.is_empty() {
        save_bucket(
            cn,
            &mut new_bucket,
            out0,
            n,
            cache,
            cache_indices,
            hashset_cache,
        );
    }
}
