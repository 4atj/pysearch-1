use super::*;
use crate::progress;

// -----------------------------------------------------------------------------
// SINGLE EXPR LOGIC (Used when MatcherConfig::MAX_BUCKET_SIZE is None)
// -----------------------------------------------------------------------------

fn save(cn: &mut Vec<Expr>, expr: Expr, n: usize, cache: &Cache, hashset_cache: &HashSetCache) {
    let uses_required_vars = expr
        .var_count
        .iter()
        .zip(INPUTS.iter())
        .all(|(&c, i)| c >= i.min_uses);

    if uses_required_vars && Matcher::match_all(&expr) {
        progress::println_match(format_args!("{expr}"));
        return;
    }

    if !MatcherConfig::MATCH_1BY1 && is_leaf_expr(expr.op_idx, n) {
        return;
    }

    let cant_use_more_vars = !HAS_UNLIMITED_VAR
        && expr
            .var_count
            .iter()
            .zip(INPUTS.iter())
            .all(|(&c, i)| c == i.max_uses);

    if n <= MatcherConfig::MAX_CONFLICT_LENGTH
        && cant_use_more_vars
        && Matcher::output_has_conflict(&expr.output)
    {
        return;
    }

    if n <= GLOBAL_HASH_DEDUPE_MAX_LVL {
        let expr_ptr: NonNullExpr = (&expr).into();
        if let Some(e) = hashset_cache.get(&expr_ptr) {
            if e.as_ref().prec() >= expr.prec() {
                return;
            }
        }
    }

    if n > MAX_CACHE_LENGTH {
        let _rec = progress::recursion_guard();
        for dfs_len in n + 1 + MIN_BINARY_OP_LEN..=MAX_LENGTH {
            find_binary_expressions_single::<true>(cn, cache, hashset_cache, dfs_len, n, &expr);
        }
        if n + 1 <= MAX_LENGTH {
            find_unary_operators_single(cn, cache, hashset_cache, n + 1, &expr);
            progress::advance_work(UNARY_OPERATORS.len() as u64);
        }
        if !is_leaf_expr(OP_INDEX_PARENS, n + 2) && expr.op_idx < OP_INDEX_PARENS {
            save(
                cn,
                Expr::parens((&expr).into()),
                n + 2,
                cache,
                hashset_cache,
            );
            progress::advance_work(1);
        }
        return;
    }

    cn.push(expr);
}

#[inline(always)]
fn visit_single_binary_op<Op: BinaryOpSpec>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    hashset_cache: &HashSetCache,
    n: usize,
    el: &Expr,
    er: &Expr,
    var_count: VarCount,
    op_idx: OpIndex,
) {
    if const { MatcherConfig::EXACT_GOAL && !GOAL_IS_BINARY && Op::IS_BINARY_ONLY }
        && is_leaf_expr(op_idx, n)
    {
        return;
    }
    if can_apply_bin::<Op>(el, er) {
        if MatcherConfig::MATCH_1BY1 && is_leaf_expr(op_idx, n) {
            let op_def = const { BinaryOp::of::<Op>() };
            if Matcher::match_binary_1by1(el, er, op_idx, &op_def) {
                progress::println_match(format_args!("{el}{op_idx}{er}"));
            }
        } else if let Some(output) = vec_apply_bin::<Op>(el.output.clone(), &er.output) {
            save(
                cn,
                Expr::bin(el.into(), er.into(), op_idx, var_count, output),
                n,
                cache,
                hashset_cache,
            );
        }
    }
}

macro_rules! gen_single_bin {
    ($([$idx:expr => $Op:ty]),* $(,)?) => {
        #[inline(always)]
        #[allow(unused_variables)]
        fn find_binary_operators_single<const OP_LEN: usize>(
            cn: &mut Vec<Expr>,
            cache: &Cache,
            hashset_cache: &HashSetCache,
            n: usize,
            el: &Expr,
            er: &Expr,
        ) {
            if er.is_literal() && el.is_literal() {
                return;
            }
            let Some(var_count) = add_var_counts(el.var_count, er.var_count, n) else {
                return;
            };
            $(
                if const { <$Op as BinaryOpSpec>::NAME.len() == OP_LEN } {
                    visit_single_binary_op::<$Op>(
                        cn,
                        cache,
                        hashset_cache,
                        n,
                        el,
                        er,
                        var_count,
                        OP_BINARY_INDEX_TABLE[$idx],
                    );
                }
            )*
        }
    };
}
crate::params::for_each_binary_op!(gen_single_bin);

#[inline(always)]
fn find_binary_expressions_single_for_len<const BI_DIRECTIONAL: bool, const OP_LEN: usize>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    hashset_cache: &HashSetCache,
    n: usize,
    k: usize,
    e_fixed: &Expr,
) {
    if const { (BINARY_OP_LEN_MASK & (1u16 << OP_LEN)) == 0 } || n <= k + OP_LEN {
        return;
    }
    let (leaf_ops, nonleaf_ops) = binary_op_work_counts(n, OP_LEN);
    let pair_units = leaf_ops.saturating_add(nonleaf_ops);
    for e_other in &cache[n - k - OP_LEN].exprs {
        if BI_DIRECTIONAL {
            find_binary_operators_single::<OP_LEN>(cn, cache, hashset_cache, n, e_fixed, e_other);
        }
        find_binary_operators_single::<OP_LEN>(cn, cache, hashset_cache, n, e_other, e_fixed);
        let calls = if BI_DIRECTIONAL { 2 } else { 1 };
        progress::advance_work(pair_units.saturating_mul(calls));
    }
}

pub fn find_binary_expressions_single<const BI_DIRECTIONAL: bool>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    hashset_cache: &HashSetCache,
    n: usize,
    k: usize,
    e_fixed: &Expr,
) {
    find_binary_expressions_single_for_len::<BI_DIRECTIONAL, 0>(
        cn,
        cache,
        hashset_cache,
        n,
        k,
        e_fixed,
    );
    find_binary_expressions_single_for_len::<BI_DIRECTIONAL, 1>(
        cn,
        cache,
        hashset_cache,
        n,
        k,
        e_fixed,
    );
    find_binary_expressions_single_for_len::<BI_DIRECTIONAL, 2>(
        cn,
        cache,
        hashset_cache,
        n,
        k,
        e_fixed,
    );
    find_binary_expressions_single_for_len::<BI_DIRECTIONAL, 3>(
        cn,
        cache,
        hashset_cache,
        n,
        k,
        e_fixed,
    );
    find_binary_expressions_single_for_len::<BI_DIRECTIONAL, 4>(
        cn,
        cache,
        hashset_cache,
        n,
        k,
        e_fixed,
    );
    find_binary_expressions_single_for_len::<BI_DIRECTIONAL, 5>(
        cn,
        cache,
        hashset_cache,
        n,
        k,
        e_fixed,
    );
}

#[inline(always)]
fn visit_single_unary_op<Op: UnaryOpSpec>(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    hashset_cache: &HashSetCache,
    n: usize,
    er: &Expr,
    op_idx: OpIndex,
) {
    if can_apply_unary::<Op>(er) {
        if MatcherConfig::MATCH_1BY1 && is_leaf_expr(op_idx, n) {
            let op_def = const { UnaryOp::of::<Op>() };
            if Matcher::match_unary_1by1(er, op_idx, &op_def) {
                progress::println_match(format_args!("{op_idx}{er}"));
            }
        } else {
            save(
                cn,
                Expr::unary(er, op_idx, vec_apply_unary::<Op>(er.output.clone())),
                n,
                cache,
                hashset_cache,
            );
        }
    }
}

macro_rules! gen_single_unary {
    ($([$idx:expr => $Op:ty]),* $(,)?) => {
        #[inline(always)]
        #[allow(unused_variables)]
        fn find_unary_operators_single(
            cn: &mut Vec<Expr>,
            cache: &Cache,
            hashset_cache: &HashSetCache,
            n: usize,
            er: &Expr,
        ) {
            if !can_use_required_vars(er.var_count, n) {
                return;
            }
            $(
                visit_single_unary_op::<$Op>(
                    cn,
                    cache,
                    hashset_cache,
                    n,
                    er,
                    OP_UNARY_INDEX_TABLE[$idx],
                );
            )*
        }
    };
}
crate::params::for_each_unary_op!(gen_single_unary);

pub fn find_unary_expressions_single(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    hashset_cache: &HashSetCache,
    n: usize,
) {
    if n < 2 {
        return;
    }
    for r in &cache[n - 1].exprs {
        find_unary_operators_single(cn, cache, hashset_cache, n, r);
    }
}

pub fn find_parens_expressions_single(
    cn: &mut Vec<Expr>,
    cache: &Cache,
    hashset_cache: &HashSetCache,
    n: usize,
) {
    if n < 4 || is_leaf_expr(OP_INDEX_PARENS, n) {
        return;
    }
    for er in &cache[n - 2].exprs {
        if !can_use_required_vars(er.var_count, n) {
            continue;
        }
        if er.op_idx < OP_INDEX_PARENS {
            save(cn, Expr::parens(er), n, cache, hashset_cache);
        }
    }
}
