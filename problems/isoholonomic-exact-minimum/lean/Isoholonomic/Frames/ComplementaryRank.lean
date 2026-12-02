import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! # The exact rank identity for a map and its complement -/

namespace Isoholonomic.Frames.ComplementaryRank

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Complementary kernels are disjoint, without symmetry, positivity, or dimension hypotheses. -/
theorem kernels_disjoint (P : E →ₗ[𝕜] E) : Disjoint P.ker (1 - P).ker := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have hp : P x = 0 := hx
  have hb : x - P x = 0 := hy
  simpa only [hp, sub_zero] using hb

/-- The kernel of the projection defect is the direct sum of the two complementary kernels. -/
theorem defect_kernel (P : E →ₗ[𝕜] E) :
    (P - P.comp P).ker = P.ker ⊔ (1 - P).ker := by
  apply le_antisymm
  · intro x hx
    have hp : P x - P (P x) = 0 := hx
    apply Submodule.mem_sup.mpr
    refine ⟨x - P x, ?_, P x, ?_, ?_⟩
    · change P (x - P x) = 0
      rwa [map_sub]
    · exact hp
    · abel
  · apply sup_le
    · intro x hx
      change P x - P (P x) = 0
      have hp : P x = 0 := hx
      simp [hp]
    · intro x hx
      change P x - P (P x) = 0
      have hp : x - P x = 0 := hx
      have he : x = P x := sub_eq_zero.mp hp
      exact sub_eq_zero.mpr (congrArg P he)

variable [FiniteDimensional 𝕜 E]

/-- The exact complementary rank identity holds for every endomorphism over any field. -/
theorem rank_identity (P : E →ₗ[𝕜] E) :
    Module.finrank 𝕜 P.range + Module.finrank 𝕜 (1 - P).range =
      Module.finrank 𝕜 E + Module.finrank 𝕜 (P - P.comp P).range := by
  have hP := P.finrank_range_add_finrank_ker
  have hB := (1 - P).finrank_range_add_finrank_ker
  have hC := (P - P.comp P).finrank_range_add_finrank_ker
  have hk := Submodule.finrank_sup_add_finrank_inf_eq P.ker (1 - P).ker
  rw [← defect_kernel P, (kernels_disjoint P).eq_bot, finrank_bot, add_zero] at hk
  omega

/-- The matrix form used by the minimum external frame dimension. -/
theorem matrix_rank_identity {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Matrix Q Q 𝕜) :
    P.rank + (1 - P).rank = Fintype.card Q + (P - P * P).rank := by
  have hs (A B : Matrix Q Q 𝕜) : (A - B).mulVecLin = A.mulVecLin - B.mulVecLin :=
    map_sub (Matrix.mulVecBilin 𝕜 𝕜) A B
  have h := rank_identity P.mulVecLin
  change Module.finrank 𝕜 P.mulVecLin.range + Module.finrank 𝕜 (1 - P).mulVecLin.range =
    Fintype.card Q + Module.finrank 𝕜 (P - P * P).mulVecLin.range
  rw [hs, hs, Matrix.mulVecLin_one, Matrix.mulVecLin_mul]
  simpa only [Module.finrank_fintype_fun_eq_card, Module.End.one_eq_id] using h

end Isoholonomic.Frames.ComplementaryRank
