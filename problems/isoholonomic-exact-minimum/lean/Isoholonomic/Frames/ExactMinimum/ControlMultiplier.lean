import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Normal and abnormal multipliers for a squared-norm objective and a
finite-dimensional constraint. The differentiability and choice of the endpoint
constraint are independent hypotheses. -/

namespace Isoholonomic.ControlMultiplier

open scoped RealInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

/-- A local minimum of the control energy has either a normalized terminal
multiplier or a nonzero multiplier annihilating the endpoint derivative. -/
theorem normal_or_abnormal {endpoint : E → F} {u : E} {D : E →L[ℝ] F}
    (hD : HasStrictFDerivAt endpoint D u)
    (hmin : IsLocalMinOn (fun v : E => ‖v‖ ^ 2) {v | endpoint v = endpoint u} u) :
    (∃ z : F, ∀ h : E, ⟪z, D h⟫ = ⟪u, h⟫) ∨
      (∃ z : F, z ≠ 0 ∧ ∀ h : E, ⟪z, D h⟫ = 0) := by
  obtain ⟨Λ, lam, hnonzero, h⟩ :=
    IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt (Or.inl hmin) hD
      (hasStrictFDerivAt_norm_sq u)
  obtain ⟨z, hz⟩ :=
    (InnerProductSpace.toDual ℝ F).surjective Λ.toContinuousLinearMap
  have hrepr (y : F) : ⟪z, y⟫ = Λ y := by
    have hy := congrArg (fun L : F →L[ℝ] ℝ => L y) hz
    exact hy
  have heq (v : E) : ⟪z, D v⟫ + lam * (2 * ⟪u, v⟫) = 0 := by
    have hv : (2 • innerSL ℝ u) v = 2 * ⟪u, v⟫ := by
      simp [two_smul, two_mul]
    rw [hrepr]
    simpa only [hv, smul_eq_mul] using h v
  by_cases hlam : lam = 0
  · right
    refine ⟨z, ?_, fun v => by simpa [hlam] using heq v⟩
    intro hz0
    have hΛ : Λ = 0 := by
      ext y
      simpa [hz0] using (hrepr y).symm
    exact hnonzero (by simp [hΛ, hlam])
  · left
    refine ⟨(-2 * lam)⁻¹ • z, fun v => ?_⟩
    rw [real_inner_smul_left]
    have hn : -2 * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
    calc
      (-2 * lam)⁻¹ * ⟪z, D v⟫ = (-2 * lam)⁻¹ * ((-2 * lam) * ⟪u, v⟫) := by
        congr 1
        linarith only [heq v]
      _ = ⟪u, v⟫ := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end Isoholonomic.ControlMultiplier

#print axioms Isoholonomic.ControlMultiplier.normal_or_abnormal
