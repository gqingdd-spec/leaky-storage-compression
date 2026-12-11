import Lake
open Lake DSL

package storage_verification

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.8.0"

@[default_target]
lean_lib StorageTheorem where
  roots := #[`Trajectory, `Critical, `Identifiability, `Minimum, `Reset, `LowerBound,
    `Fleet, `GreedyMatrix, `Search, `GreedyFleet, `FastWeights, `StorageTheorem]
