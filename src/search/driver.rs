use super::*;
use crate::progress;

// -----------------------------------------------------------------------------
// MAIN SEARCH LOGIC
// -----------------------------------------------------------------------------

pub fn find_variables_and_literals(cn: &mut Vec<Expr>, n: usize) {
    for (i, input) in INPUTS.iter().enumerate() {
        if n == input.name.len() {
            cn.push(Expr::variable(i, Vector::from_slice(input.vec)));
        }
    }
    for &lit in LITERALS {
        if positive_integer_length(lit) == n {
            cn.push(Expr::literal(lit));
        }
    }
    if MAX_LITERAL > 0 {
        if let Some(m) = (10 as Num).checked_pow(n as u32 - 1) {
            for lit in m..=m.saturating_mul(9).saturating_add(m - 1).min(MAX_LITERAL) {
                cn.push(Expr::literal(lit));
            }
        }
    }
}

const CACHE_PROGRESS_CHUNK: u64 = 4096;

/// Stable sort by `output[0]`. Stability matters: equal keys keep cache
/// traversal order, and the standard sort is faster than cloning every
/// expression through a radix scratch buffer.
fn radix_sort_exprs_by_out0(cn: &mut [Expr]) {
    if cn.is_empty() {
        return;
    }
    cn.sort_by_key(|e| e.output[0]);
    progress::advance_work((cn.len() as u64).saturating_mul(8));
}

pub fn add_to_cache(mut cn: Vec<Expr>, cache: &mut Cache, hashset_cache: &mut HashSetCache) {
    let initial_len = cn.len() as u64;
    let stage_n = cache.len();
    let cache_label = format!("Caching length {stage_n}");
    // Dedupe is the dominant cost at the large cached levels; the weighted
    // sort/bucket pass takes the remaining tail. Keeping both spans close to
    // their real duration avoids a large jump when the tail starts.
    let dedupe_span = if initial_len == 0 { 0.0 } else { 0.75 };
    progress::begin_substage(&cache_label, dedupe_span, initial_len);
    let mut progress_pending = 0u64;
    let mut idx = 0;
    let start_ptr = cn.as_ptr();
    while idx < cn.len() {
        progress_pending += 1;
        if progress_pending >= CACHE_PROGRESS_CHUNK {
            progress::advance_work(progress_pending);
            progress_pending = 0;
        }
        let expr = &cn[idx];
        match hashset_cache.entry(expr.into()) {
            Entry::Occupied(e) => {
                let oe = e.get();
                if expr.prec() > oe.as_ref().prec() {
                    if oe.as_ptr() >= start_ptr && oe.as_ptr() < unsafe { start_ptr.add(idx) } {
                        unsafe {
                            *oe.as_mut_ptr() = cn.swap_remove(idx);
                        }
                    } else {
                        hashset_cache.replace(expr.into());
                        idx += 1;
                    }
                } else {
                    cn.swap_remove(idx);
                }
            }
            Entry::Vacant(e) => {
                e.insert();
                idx += 1;
            }
        }
    }
    if progress_pending > 0 {
        progress::advance_work(progress_pending);
        progress_pending = 0;
    }

    let need_sort = MatcherConfig::MAX_BUCKET_SIZE.is_some();
    let need_shrink = cn.len() < cn.capacity();
    let final_len = cn.len() as u64;
    let sort_units = if need_sort {
        final_len.saturating_mul(8)
    } else {
        0
    };
    let bucket_units = final_len.saturating_sub(1);
    let finish_units = if need_sort || need_shrink {
        final_len
            .saturating_mul(2)
            .saturating_add(sort_units)
            .saturating_add(bucket_units)
    } else {
        0
    };
    if finish_units > 0 {
        progress::begin_tail_work(finish_units);
    }
    if need_sort || need_shrink {
        for expr in &cn {
            progress_pending += 1;
            if progress_pending >= CACHE_PROGRESS_CHUNK {
                progress::advance_work(progress_pending);
                progress_pending = 0;
            }
            let expr_key: NonNullExpr = expr.into();
            let expr_ptr = expr_key.as_ptr();
            if let Entry::Occupied(e) = hashset_cache.entry(expr_key) {
                if e.get().as_ptr() == expr_ptr {
                    e.remove();
                }
            }
        }
        if need_sort {
            radix_sort_exprs_by_out0(&mut cn);
        }
        cn.shrink_to_fit();
        for expr in &cn {
            progress_pending += 1;
            if progress_pending >= CACHE_PROGRESS_CHUNK {
                progress::advance_work(progress_pending);
                progress_pending = 0;
            }
            hashset_cache.insert(expr.into());
        }
    }

    hashset_cache.shrink_to_fit();

    let mut out0_buckets = Vec::new();
    if let Some(max_bucket_size) = MatcherConfig::MAX_BUCKET_SIZE {
        if !cn.is_empty() {
            let mut start = 0;
            let mut last_val = cn[0].output[0];

            for i in 1..cn.len() {
                progress_pending += 1;
                if progress_pending >= CACHE_PROGRESS_CHUNK {
                    progress::advance_work(progress_pending);
                    progress_pending = 0;
                }
                let val = cn[i].output[0];
                if val != last_val || i - start == max_bucket_size {
                    out0_buckets.push((last_val, (i - start) as u32));
                    start = i;
                    last_val = val;
                }
            }
            out0_buckets.push((last_val, (cn.len() - start) as u32));
        }
    }
    if progress_pending > 0 {
        progress::advance_work(progress_pending);
    }
    out0_buckets.shrink_to_fit();

    cache.push(CacheLevel {
        exprs: cn,
        out0_buckets,
    });
}

/// Work units for a CPU stage: binary pair/operator checks, plus one unit per
/// expression visited by the parens and unary passes.
fn cpu_work_total(cache: &Cache, n: usize) -> u64 {
    let mut total = 0u64;
    for k in 1..n.saturating_sub(MIN_BINARY_OP_LEN) {
        let left = cache[k].exprs.len() as u64;
        if left == 0 {
            continue;
        }
        for op_len in 0..=MAX_BINARY_OP_LEN {
            if (BINARY_OP_LEN_MASK & (1u16 << op_len)) == 0 || n <= k + op_len {
                continue;
            }
            let r_len = n - k - op_len;
            let Some(right_level) = cache.get(r_len) else {
                continue;
            };
            let right = right_level.exprs.len() as u64;
            if right == 0 {
                continue;
            }
            let (leaf_ops, nonleaf_ops) = binary_op_work_counts(n, op_len);
            let work = if MatcherConfig::MAX_BUCKET_SIZE.is_some() {
                left.saturating_mul(leaf_ops)
                    .saturating_add(left.saturating_mul(right).saturating_mul(nonleaf_ops))
            } else {
                left.saturating_mul(right)
                    .saturating_mul(leaf_ops.saturating_add(nonleaf_ops))
            };
            total = total.saturating_add(work);
        }
    }
    if n >= 4 && !is_leaf_expr(OP_INDEX_PARENS, n) {
        total = total.saturating_add(cache[n - 2].exprs.len() as u64);
    }
    if n >= 2 {
        total = total.saturating_add(
            (cache[n - 1].exprs.len() as u64).saturating_mul(UNARY_OPERATORS.len() as u64),
        );
    }
    total
}

fn begin_cpu_stage(cache: &Cache, n: usize) {
    // For n > MAX_CACHE_LENGTH, recursive descendants are counted separately
    // by recursion_guard so the denominator stays the exact top-level total;
    // every advance_work outside recursion is real completed top-level work.
    progress::begin_work(cpu_work_total(cache, n));
}

pub fn find_expressions_multithread(
    mut_cache: &mut Cache,
    mut_hashset_cache: &mut HashSetCache,
    n: usize,
) {
    let cache = &*mut_cache;
    let hashset_cache = &*mut_hashset_cache;
    begin_cpu_stage(cache, n);

    let mut cn: Vec<Expr>;

    if MatcherConfig::MAX_BUCKET_SIZE.is_some() {
        let cache_indices = build_cache_indices(cache, MatcherConfig::EXACT_GOAL);
        let cache_indices = &cache_indices;
        let unary_work = UNARY_OPERATORS.len() as u64;
        cn = (1..n.saturating_sub(MIN_BINARY_OP_LEN))
            .into_par_iter()
            .flat_map(|k| {
                iter_buckets(&cache[k])
                    .par_bridge()
                    .map(move |(bucket, out0)| {
                        let mut cn = Vec::new();
                        find_binary_expressions_bucketed::<false>(
                            &mut cn,
                            cache,
                            cache_indices,
                            hashset_cache,
                            n,
                            k,
                            bucket,
                            out0,
                        );
                        cn
                    })
            })
            .chain(
                iter_buckets(
                    &cache[if n >= 4 && !is_leaf_expr(OP_INDEX_PARENS, n) {
                        n - 2
                    } else {
                        0
                    }],
                )
                .par_bridge()
                .map(move |(bucket, out0)| {
                    let mut cn = Vec::new();
                    find_parens_expressions_bucketed(
                        &mut cn,
                        cache,
                        cache_indices,
                        hashset_cache,
                        n,
                        bucket,
                        out0,
                    );
                    progress::advance_work(bucket.len() as u64);
                    cn
                }),
            )
            .chain(
                iter_buckets(&cache[n - 1])
                    .par_bridge()
                    .map(move |(bucket, out0)| {
                        let mut cn = Vec::new();
                        find_unary_expressions_bucketed(
                            &mut cn,
                            cache,
                            cache_indices,
                            hashset_cache,
                            n,
                            bucket,
                            out0,
                            false,
                        );
                        progress::advance_work((bucket.len() as u64).saturating_mul(unary_work));
                        cn
                    }),
            )
            .flatten_iter()
            .collect();
    } else {
        let unary_work = UNARY_OPERATORS.len() as u64;
        cn = (1..n.saturating_sub(MIN_BINARY_OP_LEN))
            .into_par_iter()
            .flat_map(|k| {
                cache[k].exprs.par_iter().map(move |r| {
                    let mut cn = Vec::new();
                    find_binary_expressions_single::<false>(&mut cn, cache, hashset_cache, n, k, r);
                    cn
                })
            })
            .chain(
                std::iter::once_with(|| {
                    let mut cn = Vec::new();
                    find_parens_expressions_single(&mut cn, cache, hashset_cache, n);
                    if n >= 4 && !is_leaf_expr(OP_INDEX_PARENS, n) {
                        progress::advance_work(cache[n - 2].exprs.len() as u64);
                    }
                    cn
                })
                .par_bridge(),
            )
            .chain(
                std::iter::once_with(|| {
                    let mut cn = Vec::new();
                    find_unary_expressions_single(&mut cn, cache, hashset_cache, n);
                    if n >= 2 {
                        progress::advance_work(
                            (cache[n - 1].exprs.len() as u64).saturating_mul(unary_work),
                        );
                    }
                    cn
                })
                .par_bridge(),
            )
            .flatten_iter()
            .collect();
    }

    find_variables_and_literals(&mut cn, n);
    add_to_cache(cn, mut_cache, mut_hashset_cache);
    progress::complete_work();
}

pub fn find_expressions(cache: &mut Cache, hashset_cache: &mut HashSetCache, n: usize) {
    let mut cn = Vec::new();
    begin_cpu_stage(cache, n);

    find_variables_and_literals(&mut cn, n);

    if MatcherConfig::MAX_BUCKET_SIZE.is_some() {
        let cache_indices = build_cache_indices(
            cache,
            MatcherConfig::EXACT_GOAL && (n > MAX_CACHE_LENGTH || n + 1 >= MAX_LENGTH),
        );
        let unary_work = UNARY_OPERATORS.len() as u64;
        for k in 1..n.saturating_sub(MIN_BINARY_OP_LEN) {
            for (bucket, out0) in iter_buckets(&cache[k]) {
                find_binary_expressions_bucketed::<false>(
                    &mut cn,
                    cache,
                    &cache_indices,
                    hashset_cache,
                    n,
                    k,
                    bucket,
                    out0,
                );
            }
        }

        if n >= 4 && !is_leaf_expr(OP_INDEX_PARENS, n) {
            for (bucket, out0) in iter_buckets(&cache[n - 2]) {
                find_parens_expressions_bucketed(
                    &mut cn,
                    cache,
                    &cache_indices,
                    hashset_cache,
                    n,
                    bucket,
                    out0,
                );
                progress::advance_work(bucket.len() as u64);
            }
        }

        if n >= 2 {
            for (bucket, out0) in iter_buckets(&cache[n - 1]) {
                find_unary_expressions_bucketed(
                    &mut cn,
                    cache,
                    &cache_indices,
                    hashset_cache,
                    n,
                    bucket,
                    out0,
                    false,
                );
                progress::advance_work((bucket.len() as u64).saturating_mul(unary_work));
            }
        }
    } else {
        let unary_work = UNARY_OPERATORS.len() as u64;
        find_parens_expressions_single(&mut cn, cache, hashset_cache, n);
        if n >= 4 && !is_leaf_expr(OP_INDEX_PARENS, n) {
            progress::advance_work(cache[n - 2].exprs.len() as u64);
        }
        find_unary_expressions_single(&mut cn, cache, hashset_cache, n);
        if n >= 2 {
            progress::advance_work((cache[n - 1].exprs.len() as u64).saturating_mul(unary_work));
        }
        for k in 1..n.saturating_sub(MIN_BINARY_OP_LEN) {
            for r in &cache[k].exprs {
                find_binary_expressions_single::<false>(&mut cn, cache, hashset_cache, n, k, r);
            }
        }
    }

    add_to_cache(cn, cache, hashset_cache);
    progress::complete_work();
}

macro_rules! gen_inverse_search {
    ($([$idx:expr => $Op:ty]),* $(,)?) => {
        #[inline(always)]
        #[allow(unused_variables)]
        fn find_expressions_inverse_one(
            er: &Expr,
            goal_vec: &Vector,
            hashset_cache: &HashSetCache,
        ) {
            $(
                if const { <$Op as BinaryOpSpec>::HAS_INVERSE } {
                    if let Some(output) = vec_apply_inverse_bin::<$Op>(er.output.clone(), goal_vec) {
                        if let Some(el) = hashset_cache.get(&output) {
                            let el = el.as_ref();
                            if can_apply_bin::<$Op>(el, er)
                                && el
                                    .var_count
                                    .iter()
                                    .zip(er.var_count.iter())
                                    .zip(INPUTS.iter())
                                    .all(|((&l, &r), i)| {
                                        let sum = (l as u16) + (r as u16);
                                        sum >= i.min_uses as u16 && sum <= i.max_uses as u16
                                    })
                                && (ERROR_VALUE.is_none()
                                    || vec_apply_bin::<$Op>(el.output.clone(), &er.output).as_ref()
                                        == Some(goal_vec))
                            {
                                progress::println_match(format_args!(
                                    "{el}{}{er}",
                                    OP_BINARY_INDEX_TABLE[$idx]
                                ));
                            }
                        }
                    }
                }
            )*
        }
    };
}
crate::params::for_each_binary_op!(gen_inverse_search);

pub fn find_expressions_inverse(cache: &Cache, hashset_cache: &HashSetCache) {
    let total = cache
        .iter()
        .map(|level| level.exprs.len() as u64)
        .sum::<u64>();
    progress::begin_work(total);
    let goal_vec = Vector::from_slice(GOAL);
    cache.par_iter().for_each(|level| {
        level.exprs.par_iter().for_each(|er| {
            find_expressions_inverse_one(er, &goal_vec, hashset_cache);
            progress::advance_work(1);
        });
    });
    progress::complete_work();
}
