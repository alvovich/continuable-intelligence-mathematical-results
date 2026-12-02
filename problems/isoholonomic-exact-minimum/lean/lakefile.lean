import Lake
open Lake DSL

package IsoholonomicVerification where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩,
    ⟨`maxSynthPendingDepth, 3⟩
  ]

require "leanprover-community" / "mathlib" @ git "v4.33.1"

@[default_target]
lean_lib IsoholonomicVerification where
  globs := #[
    .one `IsoholonomicVerification,
    .one `ActualWitness,
    .one `AlignedNorms,
    .one `FourModeWitness,
    .one `RankReduction,
    .one `Weighted,
    .one `WindowExtraction,
    .submodules `Isoholonomic
  ]
