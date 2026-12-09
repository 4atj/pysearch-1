use cubecl::prelude::*;

use super::GpuUnaryOp;
use crate::gpu::ops::UNum;
use crate::operator::{OpBitNeg, OpNeg, OpNot};
use crate::params::Num;

#[cube]
impl GpuUnaryOp for OpBitNeg {
    fn gpu_apply_raw(x: Num) -> Num {
        Num::cast_from(!UNum::cast_from(x))
    }
}

#[cube]
impl GpuUnaryOp for OpNeg {
    fn gpu_apply_raw(x: Num) -> Num {
        Num::cast_from(UNum::from_int(0) - UNum::cast_from(x))
    }
}

#[cube]
impl GpuUnaryOp for OpNot {
    fn gpu_apply_raw(x: Num) -> Num {
        if x == Num::from_int(0) {
            Num::from_int(1)
        } else {
            Num::from_int(0)
        }
    }
}
