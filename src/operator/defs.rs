use super::*;
use crate::expr::{ok_after_keyword, ok_before_keyword, Expr};
use crate::params::{Num, ERROR_VALUE};

// -----------------------------------------------------------------------------
// Logical
// -----------------------------------------------------------------------------

#[inline(always)]
fn or_solve_out0_cpu(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
    if !is_backward {
        if fixed == 0 {
            CpuOut0Solve::one(goal0)
        } else if fixed == goal0 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    } else if goal0 == 0 {
        if fixed == 0 {
            CpuOut0Solve::one(0)
        } else {
            CpuOut0Solve::None
        }
    } else if fixed == goal0 {
        CpuOut0Solve::two(goal0, 0)
    } else {
        CpuOut0Solve::one(goal0)
    }
}

#[inline(always)]
fn and_solve_out0_cpu(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
    if !is_backward {
        if fixed == 0 {
            if goal0 == 0 {
                CpuOut0Solve::BucketScan
            } else {
                CpuOut0Solve::None
            }
        } else {
            CpuOut0Solve::one(goal0)
        }
    } else if goal0 == 0 {
        if fixed == 0 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::one(0)
        }
    } else if fixed == goal0 {
        CpuOut0Solve::BucketScan
    } else {
        CpuOut0Solve::None
    }
}

macro_rules! impl_or_spec {
    ($Name:ident, $sym:expr, |$el:pat_param, $er:pat_param| $can_apply:expr) => {
        pub struct $Name;
        impl BinaryOpSpec for $Name {
            const NAME: &'static str = $sym;
            const PREC: Prec = 3;
            const SHORT_CIRCUIT: bool = true;
            const CAN_FAIL: bool = false;
            const SUPPORTS_HASH_PROBE: bool = true;
            const NEEDS_OUTER_ALL_DIMS: bool = true;

            #[inline(always)]
            fn apply(l: Num, r: Num) -> Option<Num> {
                Some(if l != 0 { l } else { r })
            }

            #[inline(always)]
            fn can_apply($el: &Expr, $er: &Expr) -> bool {
                $can_apply
            }

            #[inline(always)]
            fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
                or_solve_out0_cpu(is_backward, fixed, goal0)
            }

            #[inline(always)]
            fn outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
                if !is_backward {
                    xo == 0 || xo == g
                } else {
                    true
                }
            }
        }
    };
}

impl_or_spec!(OpOr, "or", |el, er| ok_before_keyword(el)
    && ok_after_keyword(er));
impl_or_spec!(OpSpaceOr, " or", |el, er| !ok_before_keyword(el)
    && ok_after_keyword(er));
impl_or_spec!(OpOrSpace, "or ", |el, er| ok_before_keyword(el)
    && !ok_after_keyword(er));
impl_or_spec!(OpSpaceOrSpace, " or ", |el, er| !ok_before_keyword(el)
    && !ok_after_keyword(er));
impl_or_spec!(OpOrSymbol, "||", |_, _| true);

pub struct OpOrLogical;
impl BinaryOpSpec for OpOrLogical {
    const NAME: &'static str = "||";
    const PREC: Prec = 3;
    const COMMUTATIVE: bool = true;
    const SHORT_CIRCUIT: bool = true;
    const IS_BINARY_ONLY: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        if l == 0 && Some(r) == ERROR_VALUE {
            ERROR_VALUE
        } else {
            Some((l != 0 || r != 0) as Num)
        }
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 != 0 && goal0 != 1 {
            CpuOut0Solve::None
        } else if fixed != 0 {
            if goal0 == 1 {
                CpuOut0Solve::BucketScan
            } else {
                CpuOut0Solve::None
            }
        } else if goal0 == 0 {
            CpuOut0Solve::one(0)
        } else {
            CpuOut0Solve::BucketScan
        }
    }
}

macro_rules! impl_and_spec {
    ($Name:ident, $sym:expr, |$el:pat_param, $er:pat_param| $can_apply:expr) => {
        pub struct $Name;
        impl BinaryOpSpec for $Name {
            const NAME: &'static str = $sym;
            const PREC: Prec = 4;
            const SHORT_CIRCUIT: bool = true;
            const CAN_FAIL: bool = false;
            const SUPPORTS_HASH_PROBE: bool = true;
            const NEEDS_OUTER_ALL_DIMS: bool = true;

            #[inline(always)]
            fn apply(l: Num, r: Num) -> Option<Num> {
                Some(if l != 0 { r } else { l })
            }

            #[inline(always)]
            fn can_apply($el: &Expr, $er: &Expr) -> bool {
                $can_apply
            }

            #[inline(always)]
            fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
                and_solve_out0_cpu(is_backward, fixed, goal0)
            }

            #[inline(always)]
            fn outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
                if !is_backward {
                    xo != 0 || g == 0
                } else {
                    g == 0 || xo == g
                }
            }
        }
    };
}

impl_and_spec!(OpAnd, "and", |el, er| ok_before_keyword(el)
    && ok_after_keyword(er));
impl_and_spec!(OpSpaceAnd, " and", |el, er| !ok_before_keyword(el)
    && ok_after_keyword(er));
impl_and_spec!(OpAndSpace, "and ", |el, er| ok_before_keyword(el)
    && !ok_after_keyword(er));
impl_and_spec!(OpSpaceAndSpace, " and ", |el, er| !ok_before_keyword(el)
    && !ok_after_keyword(er));
impl_and_spec!(OpAndSymbol, "&&", |_, _| true);

pub struct OpAndLogical;
impl BinaryOpSpec for OpAndLogical {
    const NAME: &'static str = "&&";
    const PREC: Prec = 4;
    const COMMUTATIVE: bool = true;
    const SHORT_CIRCUIT: bool = true;
    const IS_BINARY_ONLY: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        if l != 0 && Some(r) == ERROR_VALUE {
            ERROR_VALUE
        } else {
            Some((l != 0 && r != 0) as Num)
        }
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 != 0 && goal0 != 1 {
            CpuOut0Solve::None
        } else if fixed == 0 {
            if goal0 == 0 {
                CpuOut0Solve::BucketScan
            } else {
                CpuOut0Solve::None
            }
        } else if goal0 == 0 {
            CpuOut0Solve::one(0)
        } else {
            CpuOut0Solve::BucketScan
        }
    }
}

// -----------------------------------------------------------------------------
// Comparisons
// -----------------------------------------------------------------------------

pub struct OpLt;
impl BinaryOpSpec for OpLt {
    const NAME: &'static str = "<";
    const PREC: Prec = 5;
    const CAN_FAIL: bool = false;
    const IS_BINARY_ONLY: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some((l < r) as Num)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, _fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 == 0 || goal0 == 1 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn bucket_slice_range(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if ERROR_VALUE.is_some() {
            return (0, buckets.len());
        }
        if !is_backward {
            if goal0 == 1 {
                (buckets.partition_point(|b| b.0 <= fixed), buckets.len())
            } else {
                (0, buckets.partition_point(|b| b.0 <= fixed))
            }
        } else if goal0 == 1 {
            (0, buckets.partition_point(|b| b.0 < fixed))
        } else {
            (buckets.partition_point(|b| b.0 < fixed), buckets.len())
        }
    }
}

pub struct OpLe;
impl BinaryOpSpec for OpLe {
    const NAME: &'static str = "<=";
    const PREC: Prec = 5;
    const CAN_FAIL: bool = false;
    const IS_BINARY_ONLY: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some((l <= r) as Num)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, _fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 == 0 || goal0 == 1 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn bucket_slice_range(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if ERROR_VALUE.is_some() {
            return (0, buckets.len());
        }
        if !is_backward {
            if goal0 == 1 {
                (buckets.partition_point(|b| b.0 < fixed), buckets.len())
            } else {
                (0, buckets.partition_point(|b| b.0 < fixed))
            }
        } else if goal0 == 1 {
            (0, buckets.partition_point(|b| b.0 <= fixed))
        } else {
            (buckets.partition_point(|b| b.0 <= fixed), buckets.len())
        }
    }
}

pub struct OpGt;
impl BinaryOpSpec for OpGt {
    const NAME: &'static str = ">";
    const PREC: Prec = 5;
    const CAN_FAIL: bool = false;
    const IS_BINARY_ONLY: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some((l > r) as Num)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, _fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 == 0 || goal0 == 1 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn bucket_slice_range(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if ERROR_VALUE.is_some() {
            return (0, buckets.len());
        }
        if !is_backward {
            if goal0 == 1 {
                (0, buckets.partition_point(|b| b.0 < fixed))
            } else {
                (buckets.partition_point(|b| b.0 < fixed), buckets.len())
            }
        } else if goal0 == 1 {
            (buckets.partition_point(|b| b.0 <= fixed), buckets.len())
        } else {
            (0, buckets.partition_point(|b| b.0 <= fixed))
        }
    }
}

pub struct OpGe;
impl BinaryOpSpec for OpGe {
    const NAME: &'static str = ">=";
    const PREC: Prec = 5;
    const CAN_FAIL: bool = false;
    const IS_BINARY_ONLY: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some((l >= r) as Num)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, _fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 == 0 || goal0 == 1 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn bucket_slice_range(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if ERROR_VALUE.is_some() {
            return (0, buckets.len());
        }
        if !is_backward {
            if goal0 == 1 {
                (0, buckets.partition_point(|b| b.0 <= fixed))
            } else {
                (buckets.partition_point(|b| b.0 <= fixed), buckets.len())
            }
        } else if goal0 == 1 {
            (buckets.partition_point(|b| b.0 < fixed), buckets.len())
        } else {
            (0, buckets.partition_point(|b| b.0 < fixed))
        }
    }
}

pub struct OpEq;
impl BinaryOpSpec for OpEq {
    const NAME: &'static str = "==";
    const PREC: Prec = 5;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const IS_BINARY_ONLY: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some((l == r) as Num)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 == 1 {
            CpuOut0Solve::one(fixed)
        } else if goal0 == 0 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }
}

pub struct OpNe;
impl BinaryOpSpec for OpNe {
    const NAME: &'static str = "!=";
    const PREC: Prec = 5;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const IS_BINARY_ONLY: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some((l != r) as Num)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if goal0 == 0 {
            CpuOut0Solve::one(fixed)
        } else if goal0 == 1 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }
}

// -----------------------------------------------------------------------------
// Bitwise
// -----------------------------------------------------------------------------

pub struct OpBitOr;
impl BinaryOpSpec for OpBitOr {
    const NAME: &'static str = "|";
    const PREC: Prec = 6;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const SUPPORTS_HASH_PROBE: bool = true;
    const NEEDS_OUTER_ALL_DIMS: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l | r)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        let uf = fixed.to_u64();
        let ug = goal0.to_u64();
        if (uf & !ug) != 0 {
            return CpuOut0Solve::None;
        }
        let need = ug & !uf;
        let free_bits = uf & ug;
        if free_bits.count_ones() <= 1 {
            let first = Num::from_u64(need | free_bits);
            if free_bits == 0 {
                CpuOut0Solve::one(first)
            } else {
                CpuOut0Solve::two(first, Num::from_u64(need))
            }
        } else {
            CpuOut0Solve::BucketScan
        }
    }

    #[inline(always)]
    fn outer_dim_ok(_is_backward: bool, xo: Num, g: Num) -> bool {
        (xo.to_u64() & !g.to_u64()) == 0
    }
}

pub struct OpBitXor;
impl BinaryOpSpec for OpBitXor {
    const NAME: &'static str = "^";
    const PREC: Prec = 7;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const HAS_INVERSE: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;
    const ALWAYS_SOLVES_OUT0: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l ^ r)
    }
    #[inline(always)]
    fn apply_inverse(r: Num, goal: Num) -> Option<Num> {
        Some(r ^ goal)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        CpuOut0Solve::one(goal0 ^ fixed)
    }
}

pub struct OpBitAnd;
impl BinaryOpSpec for OpBitAnd {
    const NAME: &'static str = "&";
    const PREC: Prec = 8;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const NEEDS_OUTER_ALL_DIMS: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l & r)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if (!fixed.to_u64() & goal0.to_u64()) == 0 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn outer_dim_ok(_is_backward: bool, xo: Num, g: Num) -> bool {
        (!xo.to_u64() & g.to_u64()) == 0
    }
}

pub struct OpBitShl;
impl BinaryOpSpec for OpBitShl {
    const NAME: &'static str = "<<";
    const PREC: Prec = 9;
    const SUPPORTS_HASH_PROBE: bool = true;
    const HAS_SHIFT_INLINE: bool = true;

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        if r >= 0 && r < Num::BITS as Num {
            Some(l << r)
        } else {
            None
        }
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if !is_backward {
            if fixed == 0 {
                if goal0 == 0 {
                    CpuOut0Solve::BucketScan
                } else {
                    CpuOut0Solve::None
                }
            } else {
                CpuOut0Solve::ShiftInline
            }
        } else if fixed >= 0 && fixed < Num::BITS as Num {
            let sh = fixed as u32;
            if sh == 0 {
                return CpuOut0Solve::one(goal0);
            }
            let ug = goal0.to_u64();
            let mask = (1u64 << sh) - 1;
            if (ug & mask) != 0 {
                return CpuOut0Solve::None;
            }
            if sh == 1 {
                let rem_bits = Num::BITS - 1;
                let x0 = ug >> 1;
                let step = 1u64 << rem_bits;
                CpuOut0Solve::two(Num::from_u64(x0), Num::from_u64(x0.wrapping_add(step)))
            } else {
                CpuOut0Solve::BucketScan
            }
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn shift_matches(fixed: Num, shift: u32, goal0: Num) -> bool {
        Num::from_u64((fixed.to_u64() << shift) & Num::NUM_MASK) == goal0
    }
}

pub struct OpBitShlWrap;
impl BinaryOpSpec for OpBitShlWrap {
    const NAME: &'static str = "<<";
    const PREC: Prec = 9;
    const CAN_FAIL: bool = false;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l << r)
    }
}

pub struct OpBitShr;
impl BinaryOpSpec for OpBitShr {
    const NAME: &'static str = ">>";
    const PREC: Prec = 9;
    const SUPPORTS_HASH_PROBE: bool = true;
    const HAS_SHIFT_INLINE: bool = true;

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        if r >= 0 {
            Some(l >> r.min(Num::BITS as Num - 1))
        } else {
            None
        }
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if !is_backward {
            if (fixed >> (Num::BITS - 1)) == goal0 {
                CpuOut0Solve::BucketScan
            } else {
                CpuOut0Solve::ShiftInline
            }
        } else if fixed >= 0 {
            CpuOut0Solve::BucketScan
        } else {
            CpuOut0Solve::None
        }
    }

    #[inline(always)]
    fn bucket_slice_range(
        is_backward: bool,
        _fixed: Num,
        _goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if !is_backward && Num::IS_SIGNED && ERROR_VALUE.is_none() {
            (buckets.partition_point(|b| b.0 < 0), buckets.len())
        } else {
            (0, buckets.len())
        }
    }

    #[inline(always)]
    fn shift_matches(fixed: Num, shift: u32, goal0: Num) -> bool {
        shift < Num::BITS - 1 && (fixed >> shift) == goal0
    }
}

pub struct OpBitShrWrap;
impl BinaryOpSpec for OpBitShrWrap {
    const NAME: &'static str = ">>";
    const PREC: Prec = 9;
    const CAN_FAIL: bool = false;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l >> r)
    }
}

// -----------------------------------------------------------------------------
// Arithmetic
// -----------------------------------------------------------------------------

pub struct OpAdd;
impl BinaryOpSpec for OpAdd {
    const NAME: &'static str = "+";
    const PREC: Prec = 10;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const HAS_INVERSE: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;
    const ALWAYS_SOLVES_OUT0: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l + r)
    }
    #[inline(always)]
    fn apply_inverse(r: Num, goal: Num) -> Option<Num> {
        Some(goal - r)
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        CpuOut0Solve::one(goal0.wrapping_sub(fixed))
    }
}

pub struct OpSub;
impl BinaryOpSpec for OpSub {
    const NAME: &'static str = "-";
    const PREC: Prec = 10;
    const CAN_FAIL: bool = false;
    const HAS_INVERSE: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;
    const ALWAYS_SOLVES_OUT0: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l - r)
    }
    #[inline(always)]
    fn apply_inverse(r: Num, goal: Num) -> Option<Num> {
        Some(goal + r)
    }

    #[inline(always)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        let t = if is_backward {
            goal0.wrapping_add(fixed)
        } else {
            fixed.wrapping_sub(goal0)
        };
        CpuOut0Solve::one(t)
    }
}

pub struct OpMul;
impl BinaryOpSpec for OpMul {
    const NAME: &'static str = "*";
    const PREC: Prec = 11;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;
    const HAS_INVERSE: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(l * r)
    }
    #[inline(always)]
    #[allow(unused_comparisons)]
    fn apply_inverse(r: Num, goal: Num) -> Option<Num> {
        if r == 0 {
            None
        } else if Num::MIN < 0 && goal == Num::MIN && r == !0 {
            Some(Num::MIN)
        } else if goal % r == 0 {
            Some(goal / r)
        } else {
            None
        }
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if fixed == 0 {
            return if goal0 == 0 {
                CpuOut0Solve::BucketScan
            } else {
                CpuOut0Solve::None
            };
        }
        let uf = fixed.to_u64();
        let ug = goal0.to_u64();
        let k = uf.trailing_zeros();
        let mask = if k == 0 { 0 } else { (1u64 << k) - 1 };
        if (ug & mask) != 0 {
            return CpuOut0Solve::None;
        }
        if k <= 2 {
            let odd = uf >> k;
            let g_s = ug >> k;
            let inv = mod_inv_pow2_u64(odd);
            let rem_bits = Num::BITS - k;
            let rem_mask = if k == 0 {
                Num::NUM_MASK
            } else {
                (1u64 << rem_bits) - 1
            };
            let x0 = g_s.wrapping_mul(inv) & rem_mask;
            let step = if k == 0 { 0 } else { 1u64 << rem_bits };
            CpuOut0Solve::Targets(
                [
                    Num::from_u64(x0),
                    Num::from_u64(x0.wrapping_add(step)),
                    Num::from_u64(x0.wrapping_add(step.wrapping_mul(2))),
                    Num::from_u64(x0.wrapping_add(step.wrapping_mul(3))),
                ],
                1usize << k,
            )
        } else {
            CpuOut0Solve::BucketScan
        }
    }
}

pub struct OpModFloor;
impl BinaryOpSpec for OpModFloor {
    const NAME: &'static str = "%";
    const PREC: Prec = 11;
    const NEEDS_OUTER_ALL_DIMS: bool = true;
    const HAS_TILE_EARLY_BREAK: bool = true;

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        if r == 0 || (Num::MIN < 0 && l == Num::MIN && r == !0) {
            None
        } else {
            Some(num_integer::mod_floor(l, r))
        }
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if !is_backward && goal0 > 0 && fixed >= 0 && fixed < goal0 {
            CpuOut0Solve::None
        } else {
            CpuOut0Solve::BucketScan
        }
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
        if !is_backward {
            !(g > 0 && xo >= 0 && xo < g)
        } else {
            true
        }
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn bucket_slice_range(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if is_backward || ERROR_VALUE.is_some() {
            return (0, buckets.len());
        }
        if goal0 > 0 {
            let lo = buckets.partition_point(|b| b.0 <= goal0);
            let hi = if fixed > goal0 {
                buckets.partition_point(|b| b.0 <= fixed - goal0)
            } else {
                buckets.len()
            };
            (lo, hi.max(lo))
        } else if Num::IS_SIGNED && goal0 < 0 {
            (0, buckets.partition_point(|b| b.0 < 0))
        } else {
            (0, buckets.len())
        }
    }
}

pub struct OpModTrunc;
impl BinaryOpSpec for OpModTrunc {
    const NAME: &'static str = "%";
    const PREC: Prec = 11;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        l.checked_rem(r)
    }
}

pub struct OpDivFloor;
impl BinaryOpSpec for OpDivFloor {
    const NAME: &'static str = "//";
    const PREC: Prec = 11;
    const NEEDS_OUTER_ALL_DIMS: bool = true;

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        if r == 0 || (Num::MIN < 0 && l == Num::MIN && r == !0) {
            None
        } else {
            Some(num_integer::div_floor(l, r))
        }
    }

    #[inline(always)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if !is_backward && goal0 != 0 && fixed == 0 {
            CpuOut0Solve::None
        } else {
            CpuOut0Solve::BucketScan
        }
    }

    #[inline(always)]
    fn outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
        if !is_backward {
            !(g != 0 && xo == 0)
        } else {
            true
        }
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn bucket_slice_range(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        if !is_backward && ERROR_VALUE.is_none() && goal0 > 0 && fixed > 0 {
            let ul = fixed.to_u64();
            let ug = goal0.to_u64();
            let r_min = Num::from_u64(if ug == u64::MAX { 1 } else { ul / (ug + 1) + 1 });
            let r_max = Num::from_u64(ul / ug);
            let lo = buckets.partition_point(|b| b.0 < r_min);
            let hi = buckets.partition_point(|b| b.0 <= r_max);
            (lo, hi.max(lo))
        } else {
            (0, buckets.len())
        }
    }
}

pub struct OpDivTrunc;
impl BinaryOpSpec for OpDivTrunc {
    const NAME: &'static str = "/";
    const PREC: Prec = 11;
    const NEEDS_OUTER_ALL_DIMS: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        l.checked_div(r)
    }

    #[inline(always)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        if !is_backward && goal0 != 0 && fixed == 0 {
            CpuOut0Solve::None
        } else {
            CpuOut0Solve::BucketScan
        }
    }

    #[inline(always)]
    fn outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
        if !is_backward {
            !(g != 0 && xo == 0)
        } else {
            true
        }
    }
}

pub struct OpGcd;
impl BinaryOpSpec for OpGcd {
    const NAME: &'static str = "V";
    const PREC: Prec = 11;
    const COMMUTATIVE: bool = true;
    const CAN_FAIL: bool = false;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        Some(num_integer::gcd(l, r))
    }
}

pub struct OpExp;
impl BinaryOpSpec for OpExp {
    const NAME: &'static str = "**";
    const PREC: Prec = 13;
    const RIGHT_ASSOC: bool = true;
    const SUPPORTS_HASH_PROBE: bool = true;

    #[inline(always)]
    fn apply(l: Num, r: Num) -> Option<Num> {
        l.checked_pow(r.try_into().ok()?)
    }

    #[inline(always)]
    #[allow(unused_comparisons)]
    fn solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> CpuOut0Solve {
        let minus_one = Num::from_u64(Num::NUM_MASK);
        if !is_backward {
            if fixed == 0 {
                if goal0 == 1 {
                    CpuOut0Solve::one(0)
                } else if goal0 == 0 {
                    CpuOut0Solve::BucketScan
                } else {
                    CpuOut0Solve::None
                }
            } else if fixed == 1 {
                if goal0 == 1 {
                    CpuOut0Solve::BucketScan
                } else {
                    CpuOut0Solve::None
                }
            } else if Num::IS_SIGNED && fixed == minus_one {
                if goal0 == 1 || goal0 == minus_one {
                    CpuOut0Solve::BucketScan
                } else {
                    CpuOut0Solve::None
                }
            } else if goal0 == 1 {
                CpuOut0Solve::one(0)
            } else {
                let mut pwr: Num = 1;
                for e in 1..Num::BITS {
                    let Some(next) = pwr.checked_mul(fixed) else {
                        break;
                    };
                    pwr = next;
                    if pwr == goal0 {
                        return CpuOut0Solve::one(e as Num);
                    }
                }
                CpuOut0Solve::None
            }
        } else {
            if fixed < 0 {
                return CpuOut0Solve::None;
            }
            let uf = fixed.to_u64();
            if fixed == 0 {
                if goal0 == 1 {
                    CpuOut0Solve::BucketScan
                } else {
                    CpuOut0Solve::None
                }
            } else if fixed == 1 {
                CpuOut0Solve::one(goal0)
            } else if uf >= Num::BITS as u64 {
                if goal0 == 0 {
                    CpuOut0Solve::one(0)
                } else if goal0 == 1 {
                    if Num::IS_SIGNED && (uf & 1) == 0 {
                        CpuOut0Solve::two(1, minus_one)
                    } else {
                        CpuOut0Solve::one(1)
                    }
                } else if Num::IS_SIGNED && goal0 == minus_one && (uf & 1) == 1 {
                    CpuOut0Solve::one(minus_one)
                } else {
                    CpuOut0Solve::None
                }
            } else {
                CpuOut0Solve::BucketScan
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Unary
// -----------------------------------------------------------------------------

pub struct OpBitNeg;
impl UnaryOpSpec for OpBitNeg {
    const NAME: &'static str = "~";
    const PREC: Prec = UnaryOp::PREC;

    #[inline(always)]
    fn apply(x: Num) -> Num {
        !x
    }
}

pub struct OpNeg;
impl UnaryOpSpec for OpNeg {
    const NAME: &'static str = "-";
    const PREC: Prec = UnaryOp::PREC;

    #[inline(always)]
    fn apply(x: Num) -> Num {
        0 - x
    }
}

pub struct OpNot;
impl UnaryOpSpec for OpNot {
    const NAME: &'static str = "!";
    const PREC: Prec = UnaryOp::PREC;
    const IS_BINARY_ONLY: bool = true;

    #[inline(always)]
    fn apply(x: Num) -> Num {
        (x == 0) as Num
    }
}
