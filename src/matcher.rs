use crate::params::{Num, GOAL, INPUTS};
use crate::{
    expr::Expr,
    operator::{BinaryOp, OpIndex, UnaryOp},
    vec::Vector,
};
use std::sync::OnceLock;

/// Row-major `INPUTS` backing buffer for the GPU 2D inputs tensor upload.
#[cfg_attr(not(feature = "gpu"), allow(dead_code))]
pub fn inputs_buffer() -> &'static [Num] {
    static INPUTS_BUFFER: OnceLock<Vec<Num>> = OnceLock::new();
    INPUTS_BUFFER.get_or_init(|| {
        INPUTS
            .iter()
            .flat_map(|input| input.vec.iter().copied())
            .collect()
    })
}

/// Default matcher trait. Custom matchers in `params.rs` can override any method;
/// CPU matchers read global `GOAL`/`INPUTS`, and configuration lives in `MatcherConfig`.
pub trait Match: Sized {
    fn new() -> Self;

    fn match_one(&mut self, index: usize, output: Num) -> bool {
        output == GOAL[index]
    }

    /// Called after all outputs match. GPU matchers should also implement
    /// `GpuMatcher::match_final` and `GpuMatcher::output_has_conflict`.
    fn match_final(self, _el: Option<&Expr>, _er: &Expr, _op: OpIndex) -> bool {
        true
    }

    fn match_all(expr: &Expr) -> bool {
        let mut matcher = Self::new();
        expr.output
            .iter()
            .enumerate()
            .all(|(i, &o)| matcher.match_one(i, o))
            && matcher.match_final(
                expr.left.map(|e| unsafe { e.as_ref() }),
                unsafe { expr.right.unwrap().as_ref() },
                expr.op_idx,
            )
    }

    /// Match a binary candidate output-by-output.
    fn match_binary_1by1(el: &Expr, er: &Expr, op_idx: OpIndex, op: &BinaryOp) -> bool {
        let mut matcher = Self::new();
        el.output
            .iter()
            .zip(er.output.iter())
            .enumerate()
            .all(|(i, (&ol, &or))| match op.apply_(ol, or) {
                Some(o) => matcher.match_one(i, o),
                None => false,
            })
            && matcher.match_final(Some(el), er, op_idx)
    }

    /// Match a unary candidate output-by-output.
    fn match_unary_1by1(er: &Expr, op_idx: OpIndex, op: &UnaryOp) -> bool {
        let mut matcher = Self::new();
        er.output
            .iter()
            .enumerate()
            .all(|(i, &or)| matcher.match_one(i, op.apply_(or)))
            && matcher.match_final(None, er, op_idx)
    }

    fn output_has_conflict(output: &Vector) -> bool {
        let mut mp = hashbrown::HashMap::new();
        for i in 0..GOAL.len() {
            if let Some(old) = mp.insert(output[i], GOAL[i]) {
                if old != GOAL[i] {
                    return true;
                }
            }
        }
        false
    }
}
