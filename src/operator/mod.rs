#![allow(dead_code)]

use std::fmt::Display;

use crate::{
    expr::Expr,
    params::{Num, BINARY_OPERATORS, ERROR_VALUE, GOAL, UNARY_OPERATORS},
    vec::Vector,
};

pub type Prec = u8;

#[derive(Clone, Copy, Debug, Eq, PartialEq, PartialOrd)]
pub struct OpIndex(u8);

impl OpIndex {
    #[inline(always)]
    pub const fn new(idx: usize) -> Self {
        Self(idx as u8)
    }

    #[inline(always)]
    pub const fn as_index(&self) -> usize {
        self.0 as usize
    }

    #[inline(always)]
    pub const fn raw(&self) -> u8 {
        self.0
    }

    #[inline(always)]
    pub const fn prec(&self) -> Prec {
        self.0 >> 4
    }

    #[inline(always)]
    pub const fn name(&self) -> &'static str {
        OP_NAME_TABLE[self.as_index()]
    }
}

impl Display for OpIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.name())
    }
}

// -----------------------------------------------------------------------------
// Numeric, Hash & Out0 Solver Helpers (CPU)
// -----------------------------------------------------------------------------

pub const HASH_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
pub const HASH_MIX1: u64 = 0xbf58_476d_1ce4_e5b9;
pub const HASH_MIX2: u64 = 0x94d0_49bb_1331_11eb;
pub const HASH_VEC_ADD: u64 = 0x52dc_e729;

#[inline(always)]
pub const fn hash_u64(mut x: u64) -> u64 {
    x = x.wrapping_add(HASH_GAMMA);
    x = (x ^ (x >> 30)).wrapping_mul(HASH_MIX1);
    x = (x ^ (x >> 27)).wrapping_mul(HASH_MIX2);
    x ^ (x >> 31)
}

pub trait CpuNum: Copy {
    const NUM_MASK: u64;
    const IS_SIGNED: bool;
    fn to_u64(self) -> u64;
    fn from_u64(u: u64) -> Self;
}

impl CpuNum for i16 {
    const NUM_MASK: u64 = 0xFFFF;
    const IS_SIGNED: bool = true;
    #[inline(always)]
    fn to_u64(self) -> u64 {
        (self as u16) as u64
    }
    #[inline(always)]
    fn from_u64(u: u64) -> Self {
        (u as u16) as i16
    }
}

impl CpuNum for u16 {
    const NUM_MASK: u64 = 0xFFFF;
    const IS_SIGNED: bool = false;
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self as u64
    }
    #[inline(always)]
    fn from_u64(u: u64) -> Self {
        u as u16
    }
}

impl CpuNum for i32 {
    const NUM_MASK: u64 = 0xFFFF_FFFF;
    const IS_SIGNED: bool = true;
    #[inline(always)]
    fn to_u64(self) -> u64 {
        (self as u32) as u64
    }
    #[inline(always)]
    fn from_u64(u: u64) -> Self {
        (u as u32) as i32
    }
}

impl CpuNum for u32 {
    const NUM_MASK: u64 = 0xFFFF_FFFF;
    const IS_SIGNED: bool = false;
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self as u64
    }
    #[inline(always)]
    fn from_u64(u: u64) -> Self {
        u as u32
    }
}

impl CpuNum for i64 {
    const NUM_MASK: u64 = u64::MAX;
    const IS_SIGNED: bool = true;
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self as u64
    }
    #[inline(always)]
    fn from_u64(u: u64) -> Self {
        u as i64
    }
}

impl CpuNum for u64 {
    const NUM_MASK: u64 = u64::MAX;
    const IS_SIGNED: bool = false;
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self
    }
    #[inline(always)]
    fn from_u64(u: u64) -> Self {
        u
    }
}

#[derive(Clone, Copy)]
pub enum CpuOut0Solve {
    None,
    BucketScan,
    Targets([Num; 4], usize),
    ShiftInline,
}

impl CpuOut0Solve {
    #[inline(always)]
    pub const fn one(t0: Num) -> Self {
        Self::Targets([t0, 0, 0, 0], 1)
    }

    #[inline(always)]
    pub const fn two(t0: Num, t1: Num) -> Self {
        Self::Targets([t0, t1, 0, 0], 2)
    }
}

#[inline(always)]
pub(crate) fn mod_inv_pow2_u64(odd: u64) -> u64 {
    let mut inv = odd;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inv)));
    }
    inv
}

pub const GOAL_IS_BINARY: bool = {
    let mut ok = true;
    let mut i = 0;
    while i < GOAL.len() {
        let g = GOAL[i];
        let is_err = match ERROR_VALUE {
            Some(ev) => g == ev,
            None => false,
        };
        if g != 0 && g != 1 && !is_err {
            ok = false;
        }
        i += 1;
    }
    ok
};

// -----------------------------------------------------------------------------
// Operator Specs & Metadata Structs
// -----------------------------------------------------------------------------

pub trait UnaryOpSpec: 'static + Send + Sync {
    const NAME: &'static str;
    const PREC: Prec;
    const IS_BINARY_ONLY: bool = false;

    fn apply(x: Num) -> Num;

    #[inline(always)]
    fn can_apply(_e: &Expr) -> bool {
        true
    }
}

pub trait BinaryOpSpec: 'static + Send + Sync {
    const NAME: &'static str;
    const PREC: Prec;
    const COMMUTATIVE: bool = false;
    const RIGHT_ASSOC: bool = false;
    const SHORT_CIRCUIT: bool = false;
    const IS_BINARY_ONLY: bool = false;
    const CAN_FAIL: bool = true;
    const HAS_INVERSE: bool = false;
    const SUPPORTS_HASH_PROBE: bool = false;
    const ALWAYS_SOLVES_OUT0: bool = false;
    const NEEDS_OUTER_ALL_DIMS: bool = false;
    const HAS_TILE_EARLY_BREAK: bool = false;
    const HAS_SHIFT_INLINE: bool = false;

    fn apply(l: Num, r: Num) -> Option<Num>;

    #[inline(always)]
    fn apply_inverse(_r: Num, _goal: Num) -> Option<Num> {
        None
    }

    #[inline(always)]
    fn can_apply(_el: &Expr, _er: &Expr) -> bool {
        true
    }

    #[inline(always)]
    fn solve_out0(_is_backward: bool, _fixed: Num, _goal0: Num) -> CpuOut0Solve {
        CpuOut0Solve::BucketScan
    }

    #[inline(always)]
    fn outer_dim_ok(_is_backward: bool, _xo: Num, _g: Num) -> bool {
        true
    }

    #[inline(always)]
    fn bucket_slice_range(
        _is_backward: bool,
        _fixed: Num,
        _goal0: Num,
        buckets: &[(Num, u32, u32)],
    ) -> (usize, usize) {
        (0, buckets.len())
    }

    #[inline(always)]
    fn shift_matches(_fixed: Num, _shift: u32, _goal0: Num) -> bool {
        false
    }
}

#[derive(Clone, Copy)]
pub struct GpuBinOpMeta {
    pub can_fail: bool,
    pub supports_hash_probe: bool,
    pub always_solves_out0: bool,
    pub needs_outer_all_dims: bool,
    pub has_tile_early_break: bool,
    pub has_shift_inline: bool,
    pub is_binary_only: bool,
}

impl GpuBinOpMeta {
    pub const fn of<T: BinaryOpSpec>() -> Self {
        Self {
            can_fail: T::CAN_FAIL,
            supports_hash_probe: T::SUPPORTS_HASH_PROBE,
            always_solves_out0: T::ALWAYS_SOLVES_OUT0,
            needs_outer_all_dims: T::NEEDS_OUTER_ALL_DIMS,
            has_tile_early_break: T::HAS_TILE_EARLY_BREAK,
            has_shift_inline: T::HAS_SHIFT_INLINE,
            is_binary_only: T::IS_BINARY_ONLY,
        }
    }
}

#[derive(Clone, Copy)]
pub struct GpuUnaryOpMeta {
    pub is_binary_only: bool,
}

impl GpuUnaryOpMeta {
    pub const fn of<T: UnaryOpSpec>() -> Self {
        Self {
            is_binary_only: T::IS_BINARY_ONLY,
        }
    }
}

#[derive(Clone, Copy)]
pub struct UnaryOp {
    pub name: &'static str,
    pub prec: Prec,
    pub apply: fn(Num) -> Num,
    pub can_apply: fn(&Expr) -> bool,
}

#[derive(Clone, Copy)]
pub struct BinaryOp {
    pub name: &'static str,
    pub prec: Prec,
    pub apply: fn(Num, Num) -> Option<Num>,
    pub apply_inverse: Option<fn(Num, Num) -> Option<Num>>,
    pub can_apply: fn(&Expr, &Expr) -> bool,
    pub commutative: bool,
    pub right_assoc: bool,
    pub short_circuit: bool,
}

impl UnaryOp {
    pub const PREC: Prec = 12;

    pub const fn of<T: UnaryOpSpec>() -> Self {
        Self {
            name: T::NAME,
            prec: T::PREC,
            apply: T::apply,
            can_apply: T::can_apply,
        }
    }

    #[inline(always)]
    pub fn apply_(&self, x: Num) -> Num {
        if Some(x) == ERROR_VALUE {
            x
        } else {
            (self.apply)(x)
        }
    }

    #[inline(always)]
    pub fn vec_apply(&self, v: Vector) -> Vector {
        v.map(|x| self.apply_(x))
    }

    #[inline(always)]
    pub fn can_apply(&self, e: &Expr) -> bool {
        e.prec() >= self.prec && (self.can_apply)(e)
    }
}

impl BinaryOp {
    pub const fn of<T: BinaryOpSpec>() -> Self {
        Self {
            name: T::NAME,
            prec: T::PREC,
            apply: T::apply,
            apply_inverse: if T::HAS_INVERSE {
                Some(T::apply_inverse)
            } else {
                None
            },
            can_apply: T::can_apply,
            commutative: T::COMMUTATIVE,
            right_assoc: T::RIGHT_ASSOC,
            short_circuit: T::SHORT_CIRCUIT,
        }
    }

    #[inline(always)]
    pub fn apply_(&self, l: Num, r: Num) -> Option<Num> {
        if Some(l) == ERROR_VALUE || !self.short_circuit && Some(r) == ERROR_VALUE {
            ERROR_VALUE
        } else {
            (self.apply)(l, r).or(ERROR_VALUE)
        }
    }

    #[inline(always)]
    pub fn vec_apply(&self, mut vl: Vector, vr: &Vector) -> Option<Vector> {
        for (l, &r) in vl.iter_mut().zip(vr.iter()) {
            *l = self.apply_(*l, r)?;
        }
        Some(vl)
    }

    #[inline(always)]
    pub fn can_apply(&self, el: &Expr, er: &Expr) -> bool {
        if !(self.can_apply)(el, er) {
            return false;
        }
        let prec = self.prec;
        if self.commutative {
            if self.right_assoc {
                el.prec() > prec
                    && (er.prec() > prec && el as *const Expr <= er as *const Expr
                        || er.prec() == prec)
            } else {
                er.prec() > prec
                    && (el.prec() > prec && el as *const Expr <= er as *const Expr
                        || el.prec() == prec)
            }
        } else if self.right_assoc {
            el.prec() > prec && er.prec() >= prec
        } else {
            el.prec() >= prec && er.prec() > prec
        }
    }
}

// -----------------------------------------------------------------------------
// Zero-Overhead Static CPU Helpers
// -----------------------------------------------------------------------------

#[inline(always)]
pub fn apply_bin_<Op: BinaryOpSpec>(l: Num, r: Num) -> Option<Num> {
    if Some(l) == ERROR_VALUE || !Op::SHORT_CIRCUIT && Some(r) == ERROR_VALUE {
        ERROR_VALUE
    } else {
        Op::apply(l, r).or(ERROR_VALUE)
    }
}

#[inline(always)]
pub fn vec_apply_bin<Op: BinaryOpSpec>(mut vl: Vector, vr: &Vector) -> Option<Vector> {
    for (l, &r) in vl.iter_mut().zip(vr.iter()) {
        *l = apply_bin_::<Op>(*l, r)?;
    }
    Some(vl)
}

#[inline(always)]
pub fn vec_apply_inverse_bin<Op: BinaryOpSpec>(mut vr: Vector, goal: &Vector) -> Option<Vector> {
    if !Op::HAS_INVERSE {
        return None;
    }
    for (r, &g) in vr.iter_mut().zip(goal.iter()) {
        *r = Op::apply_inverse(*r, g)?;
    }
    Some(vr)
}

#[inline(always)]
pub fn can_apply_bin<Op: BinaryOpSpec>(el: &Expr, er: &Expr) -> bool {
    if !Op::can_apply(el, er) {
        return false;
    }
    let prec = Op::PREC;
    if Op::COMMUTATIVE {
        if Op::RIGHT_ASSOC {
            el.prec() > prec
                && (er.prec() > prec && el as *const Expr <= er as *const Expr || er.prec() == prec)
        } else {
            er.prec() > prec
                && (el.prec() > prec && el as *const Expr <= er as *const Expr || el.prec() == prec)
        }
    } else if Op::RIGHT_ASSOC {
        el.prec() > prec && er.prec() >= prec
    } else {
        el.prec() >= prec && er.prec() > prec
    }
}

#[inline(always)]
pub fn apply_unary_<Op: UnaryOpSpec>(x: Num) -> Num {
    if Some(x) == ERROR_VALUE {
        x
    } else {
        Op::apply(x)
    }
}

#[inline(always)]
pub fn vec_apply_unary<Op: UnaryOpSpec>(v: Vector) -> Vector {
    v.map(|x| apply_unary_::<Op>(x))
}

#[inline(always)]
pub fn can_apply_unary<Op: UnaryOpSpec>(e: &Expr) -> bool {
    e.prec() >= Op::PREC && Op::can_apply(e)
}

// -----------------------------------------------------------------------------
// Operator Registration Macros
// -----------------------------------------------------------------------------

#[macro_export]
macro_rules! __zip_with_indices {
    ($cb:ident; $idx:expr; [$($acc:tt)*];) => {
        $cb!($($acc)*);
    };
    ($cb:ident; $idx:expr; [$($acc:tt)*]; $head:ty $(, $tail:ty)*) => {
        $crate::__zip_with_indices!(
            $cb;
            $idx + 1usize;
            [$($acc)* [$idx => $head],];
            $($tail),*
        );
    };
}

#[macro_export]
macro_rules! define_binary_operators {
    ($($op:ty),* $(,)?) => {
        pub const BINARY_OPERATORS: &[$crate::operator::BinaryOp] = &[
            $( $crate::operator::BinaryOp::of::<$op>(), )*
        ];
        #[allow(dead_code)]
        pub const BINARY_OP_META: &[$crate::operator::GpuBinOpMeta] = &[
            $( $crate::operator::GpuBinOpMeta::of::<$op>(), )*
        ];

        #[allow(unused_macros)]
        macro_rules! for_each_binary_op {
            ($cb:ident) => {
                $crate::__zip_with_indices!($cb; 0usize; []; $($op),*);
            };
        }
        #[allow(unused_imports)]
        pub(crate) use for_each_binary_op;
    };
}

#[macro_export]
macro_rules! define_unary_operators {
    ($($op:ty),* $(,)?) => {
        pub const UNARY_OPERATORS: &[$crate::operator::UnaryOp] = &[
            $( $crate::operator::UnaryOp::of::<$op>(), )*
        ];
        #[allow(dead_code)]
        pub const UNARY_OP_META: &[$crate::operator::GpuUnaryOpMeta] = &[
            $( $crate::operator::GpuUnaryOpMeta::of::<$op>(), )*
        ];

        #[allow(unused_macros)]
        macro_rules! for_each_unary_op {
            ($cb:ident) => {
                $crate::__zip_with_indices!($cb; 0usize; []; $($op),*);
            };
        }
        #[allow(unused_imports)]
        pub(crate) use for_each_unary_op;
    };
}

mod defs;
pub use defs::*;

// -----------------------------------------------------------------------------
// Index & Lookup Tables
// -----------------------------------------------------------------------------

pub const NUM_OPERATORS: usize = UNARY_OPERATORS.len() + BINARY_OPERATORS.len() + 3;
pub const OP_INDEX_PARENS: OpIndex = OpIndex::new(0xFD);
pub const OP_INDEX_LITERAL: OpIndex = OpIndex::new(0xFE);
pub const OP_INDEX_VARIABLE: OpIndex = OpIndex::new(0xFF);

const fn gen_index_tables() -> (
    [OpIndex; BINARY_OPERATORS.len()],
    [OpIndex; UNARY_OPERATORS.len()],
) {
    let mut binary_table = [OpIndex::new(0); BINARY_OPERATORS.len()];
    let mut unary_table = [OpIndex::new(0); UNARY_OPERATORS.len()];
    let mut cnt = [0; 16];

    let mut i: usize = 0;
    while i < BINARY_OPERATORS.len() {
        let prec = BINARY_OPERATORS[i].prec;
        assert!(prec < 16 && cnt[prec as usize] < 16);
        binary_table[i] = OpIndex(prec << 4 | cnt[prec as usize]);
        cnt[prec as usize] += 1;
        i += 1;
    }

    let mut i: usize = 0;
    while i < UNARY_OPERATORS.len() {
        let prec = UNARY_OPERATORS[i].prec;
        assert!(prec < 16 && cnt[prec as usize] < 16);
        unary_table[i] = OpIndex(prec << 4 | cnt[prec as usize]);
        cnt[prec as usize] += 1;
        i += 1;
    }

    (binary_table, unary_table)
}

pub const OP_BINARY_INDEX_TABLE: [OpIndex; BINARY_OPERATORS.len()] = gen_index_tables().0;
pub const OP_UNARY_INDEX_TABLE: [OpIndex; UNARY_OPERATORS.len()] = gen_index_tables().1;
pub const OP_NAME_TABLE: [&'static str; 256] = {
    let mut table = [""; 256];
    let mut i: usize = 0;
    while i < OP_BINARY_INDEX_TABLE.len() {
        table[OP_BINARY_INDEX_TABLE[i].as_index()] = BINARY_OPERATORS[i].name;
        i += 1;
    }
    let mut i: usize = 0;
    while i < OP_UNARY_INDEX_TABLE.len() {
        table[OP_UNARY_INDEX_TABLE[i].as_index()] = UNARY_OPERATORS[i].name;
        i += 1;
    }
    table[OP_INDEX_PARENS.as_index()] = "(";
    table
};
pub const BINARY_OP_LEN_MASK: u16 = {
    let mut mask = 0u16;
    let mut i = 0;
    while i < BINARY_OPERATORS.len() {
        mask |= 1u16 << BINARY_OPERATORS[i].name.len();
        i += 1;
    }
    mask
};
pub const MIN_BINARY_OP_LEN: usize = {
    let mut min_len = usize::MAX;
    let mut i = 0;
    while i < BINARY_OPERATORS.len() {
        if BINARY_OPERATORS[i].name.len() < min_len {
            min_len = BINARY_OPERATORS[i].name.len();
        }
        i += 1;
    }
    min_len
};
pub const MAX_BINARY_OP_LEN: usize = {
    let mut max_len = 0;
    let mut i = 0;
    while i < BINARY_OPERATORS.len() {
        if BINARY_OPERATORS[i].name.len() > max_len {
            max_len = BINARY_OPERATORS[i].name.len();
        }
        i += 1;
    }
    max_len
};
