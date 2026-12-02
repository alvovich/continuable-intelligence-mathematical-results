import AdiabaticPositivity.Repair
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! # The left inverse at order zero yields local injectivity of the completion -/

namespace AdiabaticPositivity

open Filter
open scoped Topology

variable {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
variable [NormedSpace ℂ A] [NormedSpace ℂ B]

/-- A continuous family close to a left-invertible continuous linear map stays injective. -/
theorem eventually_injective_of_leftInverse (J : ℝ → A →L[ℂ] B)
    (hJ : ContinuousAt J 0) (R₀ : B →L[ℂ] A)
    (hR : ∀ x : A, R₀ (J 0 x) = x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (J t) := by
  let D (t : ℝ) := R₀.comp (J t - J 0)
  have hD : ContinuousAt D 0 := by fun_prop
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖D t‖ < 1 :=
    (hD.norm.eventually_lt continuousAt_const) (by simp [D])
  filter_upwards [hsmall] with t ht
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hdiff : D t x = -x := by
    change R₀ (J t x - J 0 x) = -x
    rw [map_sub, show J t x = 0 from hx, map_zero, hR, zero_sub]
  have hnorm := (D t).le_opNorm x
  rw [hdiff, norm_neg] at hnorm
  by_contra h
  exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) ht)) hnorm

end AdiabaticPositivity
