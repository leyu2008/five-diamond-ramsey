import Lake
open Lake DSL

package rkd5Rearrangement

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

@[default_target]
lean_lib RkD5 where
  roots := #[`RkD5.Rearrangement, `RkD5.LocalCharges, `RkD5.TwoPass]
