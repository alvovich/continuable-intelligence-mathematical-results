import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

open scoped Matrix Matrix.Norms.L2Operator

open MeasureTheory intervalIntegral
open scoped Interval

namespace QuantumOutputControl

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem observable_remainder_identity (D L O : Matrix n n ℂ) :
    (1 + D)ᴴ * O * (1 + D) - O - (Lᴴ * O + O * L) =
      (D - L)ᴴ * O + O * (D - L) + Dᴴ * O * D := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_sub]
  noncomm_ring

theorem observable_remainder_bound (D L O : Matrix n n ℂ) (q : ℝ) (hq : 0 ≤ q)
    (hD : ‖D‖ ≤ q) (hDL : ‖D - L‖ ≤ q ^ 2 / 2) :
    ‖(1 + D)ᴴ * O * (1 + D) - O - (Lᴴ * O + O * L)‖ ≤ 2 * ‖O‖ * q ^ 2 := by
  rw [observable_remainder_identity]
  have hleft : ‖(D - L)ᴴ * O‖ ≤ q ^ 2 / 2 * ‖O‖ := by
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (by rwa [Matrix.l2_opNorm_conjTranspose]) (norm_nonneg O))
  have hright : ‖O * (D - L)‖ ≤ ‖O‖ * (q ^ 2 / 2) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hDL (norm_nonneg O))
  have hquad : ‖Dᴴ * O * D‖ ≤ q * ‖O‖ * q := by
    apply (norm_mul_le _ _).trans
    apply mul_le_mul _ hD (norm_nonneg D) (by positivity)
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (by rwa [Matrix.l2_opNorm_conjTranspose]) (norm_nonneg O))
  calc
    _ ≤ (‖(D - L)ᴴ * O‖ + ‖O * (D - L)‖) + ‖Dᴴ * O * D‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ q ^ 2 / 2 * ‖O‖ + ‖O‖ * (q ^ 2 / 2) + q * ‖O‖ * q :=
      add_le_add (add_le_add hleft hright) hquad
    _ = 2 * ‖O‖ * q ^ 2 := by ring

theorem propagator_displacement (V W : ℝ → Matrix n n ℂ) (t : ℝ)
    (ht : 0 ≤ t) (hW : W t - 1 = ∫ s in 0..t, (-Complex.I) • (V s * W s))
    (hunit : ∀ s ∈ Set.Ioc 0 t, ‖W s‖ ≤ 1)
    (hV : IntervalIntegrable (fun s => ‖V s‖) volume 0 t) :
    ‖W t - 1‖ ≤ ∫ s in 0..t, ‖V s‖ := by
  rw [hW]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ hV
  filter_upwards with s hs
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖V s‖ * ‖W s‖ := norm_mul_le _ _
    _ ≤ ‖V s‖ := by simpa using mul_le_mul_of_nonneg_left (hunit s hs) (norm_nonneg _)

theorem integrated_norm_product (f : ℝ → ℝ) (T : ℝ)
    (hf : IntervalIntegrable f volume 0 T) :
    let q := fun t => ∫ s in 0..t, f s
    (∫ s in 0..T, f s * q s) = q T ^ 2 / 2 := by
  dsimp
  let q := fun t => ∫ s in 0..t, f s
  change (∫ s in 0..T, f s * q s) = q T ^ 2 / 2
  have hq : AbsolutelyContinuousOnInterval q 0 T :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hD : (∫ s in 0..T, deriv q s * q s + q s * deriv q s) = q T ^ 2 := by
    simpa [q, pow_two] using hq.integral_deriv_mul_eq_sub hq
  have he : (∫ s in 0..T, 2 * (f s * q s)) =
      ∫ s in 0..T, deriv q s * q s + q s * deriv q s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hmem
    have hdx : deriv q x = f x := (hx (Set.uIoc_subset_uIcc hmem) 0 (by simp)).deriv
    rw [hdx]
    ring
  rw [intervalIntegral.integral_const_mul, hD] at he
  linarith

theorem propagator_quadratic (V W : ℝ → Matrix n n ℂ) (T : ℝ)
    (hT : 0 ≤ T)
    (hD : W T - 1 - (∫ s in 0..T, (-Complex.I) • V s) =
      ∫ s in 0..T, (-Complex.I) • (V s * (W s - 1)))
    (hq : ∀ s ∈ Set.Ioc 0 T, ‖W s - 1‖ ≤ ∫ x in 0..s, ‖V x‖)
    (hV : IntervalIntegrable (fun s => ‖V s‖) volume 0 T) :
    ‖W T - 1 - (∫ s in 0..T, (-Complex.I) • V s)‖ ≤
      (∫ s in 0..T, ‖V s‖)^2 / 2 := by
  let q := fun t => ∫ x in 0..t, ‖V x‖
  have hqac : AbsolutelyContinuousOnInterval q 0 T :=
    hV.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  rw [hD, ← integrated_norm_product _ T hV]
  apply intervalIntegral.norm_integral_le_of_norm_le hT _
    (hV.mul_continuousOn hqac.continuousOn)
  filter_upwards with s hs
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hq s hs) (norm_nonneg _))

theorem unit_state_observable (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n)
    (hx : ‖x‖ = 1) :
    ‖inner ℂ x ((EuclideanSpace.equiv n ℂ).symm (A *ᵥ x))‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖x‖ * ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa [hx] using A.l2_opNorm_mulVec x

theorem output_vector_quadratic {m : Type*} [Fintype m] (e M : EuclideanSpace ℝ m)
    (c : ℝ) (hc : 0 ≤ c) (he : ∀ j, |e j| ≤ c * M j) :
    ‖e‖ ≤ c * ‖M‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hc (norm_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (abs_nonneg _) (he j) 2
  simpa only [sq_abs, mul_pow] using h

end QuantumOutputControl
