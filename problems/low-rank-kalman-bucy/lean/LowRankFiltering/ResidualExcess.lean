import LowRankFiltering.ResidualForcing

/-! # Positivity and the exact upper bound for the covariance excess -/

namespace LowRankFiltering

open LowRankFiltering
open LowRankFiltering.PositiveOperatorIntegral
open ContinuousLinearMap MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

noncomputable def gainDifferenceGram (D : H →L[ℝ] H) (C : H →L[ℝ] Y) : H →L[ℝ] H :=
  let B := D.comp C.adjoint
  B.comp B.adjoint

theorem gainDifferenceGram_positive (D : H →L[ℝ] H) (C : H →L[ℝ] Y) :
    (gainDifferenceGram D C).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (D.comp C.adjoint)

theorem gainDifferenceGram_bound (D : H →L[ℝ] H) (C : H →L[ℝ] Y)
    {r c : ℝ} (hD : ‖D‖ ≤ r) (hC : ‖C‖ ≤ c) :
    ‖gainDifferenceGram D C‖ ≤ c ^ 2 * r ^ 2 := by
  let B := D.comp C.adjoint
  have hb : ‖B‖ ≤ r * c := by
    refine (opNorm_comp_le D C.adjoint).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul hD hC (norm_nonneg _) ((norm_nonneg _).trans hD)
  have hB : ‖B.comp B.adjoint‖ ≤ ‖B‖ ^ 2 := by
    have hcomp := opNorm_comp_le B B.adjoint
    rw [ContinuousLinearMap.adjoint.norm_map] at hcomp
    simpa only [pow_two] using hcomp
  refine hB.trans ?_
  rw [← mul_pow, mul_comm]
  gcongr

set_option maxHeartbeats 1200000 in
-- Apply the proved positive integral and the same exact exponential norm bound.
theorem covariance_excess_positive_and_norm {F D E : ℝ → H →L[ℝ] H}
    (C : ℝ → H →L[ℝ] Y) {T M α r c : ℝ}
    (sol : FundamentalSolution (fun s => -F s) 0 T)
    (hM : 1 ≤ M) (hα : 0 < α) (h₀ : E 0 = 0)
    (hE : AbsolutelyContinuousOnInterval E 0 T)
    (hInt : IntervalIntegrable (fun s => gainDifferenceGram (D s) (C s)) volume 0 T)
    (hODE : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt E
      (F s * E s + E s * star (F s) + gainDifferenceGram (D s) (C s)) s)
    (hF : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t,
      ‖sol.propagator t s‖ ≤ M * Real.exp (-α * (t - s)))
    (hD : ∀ s ∈ Icc 0 T, ‖D s‖ ≤ r) (hC : ∀ s ∈ Icc 0 T, ‖C s‖ ≤ c)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (E t).IsPositive ∧ ‖E t‖ ≤ expWindowMass M α T * c ^ 2 * r ^ 2 := by
  have he := lyapunov_variation_of_constants sol le_rfl ht.1 ht.2 hE hInt hODE
  rw [h₀,mul_zero,zero_mul,zero_add] at he
  rw [he]
  constructor
  · apply interval_positive _ _ _ ht.1
    intro s _
    exact (gainDifferenceGram_positive (D s) (C s)).conj_adjoint (sol.propagator t s)
  · have hNorm := exponentially_weighted_forcing ((by norm_num : (0 : ℝ) ≤ 1).trans hM)
      hα ht.1 ht.2 (show 0 ≤ c ^ 2 * r ^ 2 by positivity)
      (fun s => sol.propagator t s) (fun s => gainDifferenceGram (D s) (C s)) (hF t ht)
      (fun s hs => gainDifferenceGram_bound (D s) (C s)
        (hD s ⟨hs.1,hs.2.trans ht.2⟩) (hC s ⟨hs.1,hs.2.trans ht.2⟩))
    simpa only [mul_assoc] using hNorm

end LowRankFiltering
