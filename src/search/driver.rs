use super::*;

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

pub fn add_to_cache(mut cn: Vec<Expr>, cache: &mut Cache, hashset_cache: &mut HashSetCache) {
    let mut idx = 0;
    let start_ptr = cn.as_ptr();
    while idx < cn.len() {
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

    let need_sort = MatcherConfig::MAX_BUCKET_SIZE.is_some();
    let need_shrink = cn.len() < cn.capacity();
    if need_sort || need_shrink {
        for expr in &cn {
            let expr_key: NonNullExpr = expr.into();
            let expr_ptr = expr_key.as_ptr();
            if let Entry::Occupied(e) = hashset_cache.entry(expr_key) {
                if e.get().as_ptr() == expr_ptr {
                    e.remove();
                }
            }
        }
        if need_sort {
            cn.sort_by_key(|e| e.output[0]);
        }
        cn.shrink_to_fit();
        for expr in &cn {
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
    out0_buckets.shrink_to_fit();

    cache.push(CacheLevel {
        exprs: cn,
        out0_buckets,
    });
}

pub fn find_expressions_multithread(
    mut_cache: &mut Cache,
    mut_hashset_cache: &mut HashSetCache,
    n: usize,
) {
    let cache = &*mut_cache;
    let hashset_cache = &*mut_hashset_cache;

    let mut cn: Vec<Expr>;

    if MatcherConfig::MAX_BUCKET_SIZE.is_some() {
        let cache_indices = build_cache_indices(cache, MatcherConfig::EXACT_GOAL);
        let cache_indices = &cache_indices;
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
                        cn
                    }),
            )
            .flatten_iter()
            .collect();
    } else {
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
                    cn
                })
                .par_bridge(),
            )
            .chain(
                std::iter::once_with(|| {
                    let mut cn = Vec::new();
                    find_unary_expressions_single(&mut cn, cache, hashset_cache, n);
                    cn
                })
                .par_bridge(),
            )
            .flatten_iter()
            .collect();
    }

    find_variables_and_literals(&mut cn, n);
    add_to_cache(cn, mut_cache, mut_hashset_cache);
}

pub fn find_expressions(cache: &mut Cache, hashset_cache: &mut HashSetCache, n: usize) {
    let mut cn = Vec::new();

    find_variables_and_literals(&mut cn, n);

    if MatcherConfig::MAX_BUCKET_SIZE.is_some() {
        let cache_indices = build_cache_indices(
            cache,
            MatcherConfig::EXACT_GOAL && (n > MAX_CACHE_LENGTH || n + 1 >= MAX_LENGTH),
        );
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
            }
        }
    } else {
        find_parens_expressions_single(&mut cn, cache, hashset_cache, n);
        find_unary_expressions_single(&mut cn, cache, hashset_cache, n);
        for k in 1..n.saturating_sub(MIN_BINARY_OP_LEN) {
            for r in &cache[k].exprs {
                find_binary_expressions_single::<false>(&mut cn, cache, hashset_cache, n, k, r);
            }
        }
    }

    add_to_cache(cn, cache, hashset_cache);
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
                                println!("{el}{}{er}", OP_BINARY_INDEX_TABLE[$idx]);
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
    let goal_vec = Vector::from_slice(GOAL);
    cache.par_iter().for_each(|level| {
        level.exprs.par_iter().for_each(|er| {
            find_expressions_inverse_one(er, &goal_vec, hashset_cache);
        });
    });
}
