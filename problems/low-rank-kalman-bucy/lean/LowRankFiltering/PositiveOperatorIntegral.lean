import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Positive operator integrals over real or complex Hilbert spaces -/
noncomputable section
namespace LowRankFiltering.PositiveOperatorIntegral
open ContinuousLinearMap MeasureTheory Set
open scoped ComplexOrder
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The positive cone is closed in the actual operator norm, over either scalar field. -/
theorem positive_isClosed : IsClosed {A : H →L[𝕜] H | A.IsPositive} := by
  have he : {A : H →L[𝕜] H | A.IsPositive} =
      (⋂ x : H, ⋂ y : H, {A | inner 𝕜 (A x) y = inner 𝕜 x (A y)}) ∩
        ⋂ x : H, {A | 0 ≤ RCLike.re (inner 𝕜 (A x) x)} := by
    ext A
    simp only [ContinuousLinearMap.IsPositive, LinearMap.IsSymmetric,
      ContinuousLinearMap.reApplyInnerSelf_apply, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      coe_coe]
  rw [he]
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_).inter
    (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  all_goals fun_prop

/-- Translation preserves the actual Loewner order. -/
instance operatorOrderedAdd : IsOrderedAddMonoid (H →L[𝕜] H) where
  add_le_add_left a b hab c := by simpa only [le_def, add_sub_add_right_eq_sub] using hab

/-- Closedness of Loewner order follows from the actual positive cone. -/
instance operatorOrderClosed : OrderClosedTopology (H →L[𝕜] H) := by
  have hc : IsClosed {A : H →L[𝕜] H | 0 ≤ A} := by
    simpa only [nonneg_iff_isPositive] using (positive_isClosed (𝕜 := 𝕜) (H := H))
  exact ⟨isClosed_le_of_isClosed_nonneg hc⟩

local instance operatorRealNormedSpace : NormedSpace ℝ (H →L[𝕜] H) :=
  NormedSpace.restrictScalars ℝ 𝕜 _
local instance operatorRealScalarTower : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) :=
  IsScalarTower.restrictScalars ℝ 𝕜 _

/-- Multiplication by a nonnegative real preserves Loewner order over either scalar field. -/
instance operatorRealOrdered : IsOrderedModule ℝ (H →L[𝕜] H) :=
  IsOrderedModule.of_smul_nonneg fun r hr A hA => by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), nonneg_iff_isPositive]
    exact ((nonneg_iff_isPositive A).mp hA).smul_of_nonneg (by exact_mod_cast hr)

/-- Integrating an actual positive operator family preserves positivity. -/
theorem interval_positive (f : ℝ → H →L[𝕜] H) (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ t ∈ Ioc a b, (f t).IsPositive) :
    (∫ t in a..b, f t).IsPositive := by
  rw [← nonneg_iff_isPositive, intervalIntegral.integral_of_le hab]
  apply MeasureTheory.integral_nonneg_of_ae
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
    (nonneg_iff_isPositive _).mpr (hf t ht)
end LowRankFiltering.PositiveOperatorIntegral
