import OjaSubspaceTracking.GraphSine
import OjaSubspaceTracking.PlaneProjection

namespace OjaSubspaceTracking

open Matrix Set WithLp
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r]

/-- Euclidean operator action of the rectangular graph matrix. -/
def graphOperator (Z : Matrix s r ℂ) : EuclideanSpace ℂ r →L[ℂ] EuclideanSpace ℂ s :=
  (toEuclideanLin (𝕜 := ℂ) (m := s) (n := r) ≪≫ₗ LinearMap.toContinuousLinearMap) Z

theorem graphOperator_apply (Z : Matrix s r ℂ) (x : r → ℂ) :
    graphOperator Z (toLp 2 x) = toLp 2 (Z.mulVec x) :=
  Matrix.toLpLin_toLp 2 2 Z x

set_option backward.isDefEq.respectTransparency false in
/-- The rank-dependent Frobenius bound in the physical-neighborhood implication. -/
theorem frobenius_le_sqrt_rank_mul_graphOperator (Z : Matrix s r ℂ) :
    ‖Z‖ ≤ Real.sqrt (Fintype.card r) * ‖graphOperator Z‖ := by
  have hCol (j : r) : ∑ i, ‖Z i j‖ ^ 2 ≤ ‖graphOperator Z‖ ^ 2 := by
    have hS : (toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ r) =
        PiLp.single 2 j (1 : ℂ) := rfl
    have hh := (graphOperator Z).le_opNorm (toLp 2 (Pi.single j (1 : ℂ)))
    rw [graphOperator_apply, Matrix.mulVec_single_one, hS, PiLp.norm_single, norm_one,
      mul_one] at hh
    have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
    simpa only [PiLp.norm_sq_eq_of_L2, Matrix.col_apply] using h
  have hUpper : ∑ i, ∑ j, ‖Z i j‖ ^ 2 ≤ (Fintype.card r : ℝ) * ‖graphOperator Z‖ ^ 2 := by
    calc
      _ = ∑ j, ∑ i, ‖Z i j‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _ : r, ‖graphOperator Z‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hCol j
      _ = _ := by simp
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  have h := Real.sqrt_le_sqrt hUpper
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
  exact h

private theorem slope_le_of_sine_le {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hu₁ : u < 1)
    (h : physicalSine z ≤ u) : z ≤ u / Real.sqrt (1 - u ^ 2) := by
  have hd : 0 < 1 - u ^ 2 := by nlinarith
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [div_pow, Real.sq_sqrt hd.le, le_div_iff₀ hd]
  have h₂ := pow_le_pow_left₀ (physicalSine_nonneg hz) h 2
  rw [physicalSine_sq, div_le_iff₀ (by positivity)] at h₂
  linarith

/-- A bound on the pulled-back physical angle gives the exact stated Frobenius radius. -/
theorem frobenius_of_pulled_back_sine_bound (Z : Matrix s r ℂ) {u : ℝ}
    (hu : 0 ≤ u) (hu₁ : u < 1)
    (h : directedPlaneSine (range (fun x : EuclideanSpace ℂ r ↦
      toLp 2 (x, graphOperator Z x))) firstCoordinatePlane ≤ u) :
    ‖Z‖ ≤ Real.sqrt (Fintype.card r) * u / Real.sqrt (1 - u ^ 2) := by
  rw [graph_directed_sine_exact] at h
  have hs := slope_le_of_sine_le (norm_nonneg _) hu hu₁ h
  refine (frobenius_le_sqrt_rank_mul_graphOperator Z).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (Fintype.card r))

/-- The physical initial-radius condition ensures the analytic Frobenius radius. -/
theorem guaranteed_frobenius_radius [Nonempty r] (Z : Matrix s r ℂ)
    {κ d₀ R : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d₀) (hR : 0 < R)
    (h₀ : d₀ ≤ R / (κ * Real.sqrt ((Fintype.card r : ℝ) + R ^ 2)))
    (h : directedPlaneSine (range (fun x : EuclideanSpace ℂ r ↦
      toLp 2 (x, graphOperator Z x))) firstCoordinatePlane ≤ κ * d₀) :
    ‖Z‖ ≤ R := by
  let u := κ * d₀
  let d : ℝ := Fintype.card r
  have hu : 0 ≤ u := mul_nonneg hκ.le hd
  have hN : 0 < d + R ^ 2 := by dsimp [d]; positivity
  have huN : u * Real.sqrt (d + R ^ 2) ≤ R := by
    have hD : 0 < κ * Real.sqrt (d + R ^ 2) := mul_pos hκ (Real.sqrt_pos.mpr hN)
    have hl := (le_div_iff₀ hD).mp h₀
    dsimp [u]
    linarith
  have hdpos : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hRlt : R < Real.sqrt (d + R ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  have hu₁ : u < 1 := by
    exact lt_of_mul_lt_mul_right
      (show u * Real.sqrt (d + R ^ 2) < 1 * Real.sqrt (d + R ^ 2) by
        simpa only [one_mul] using huN.trans_lt hRlt) (Real.sqrt_nonneg _)
  have hD : 0 < 1 - u ^ 2 := by nlinarith
  have hF := frobenius_of_pulled_back_sine_bound Z hu hu₁ h
  apply hF.trans
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hD)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  change (Real.sqrt d * u) ^ 2 ≤ (R * Real.sqrt (1 - u ^ 2)) ^ 2
  have hSqD : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hdpos.le
  have hSqU : (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hD.le
  rw [mul_pow (Real.sqrt d), mul_pow R, hSqD, hSqU]
  have hSq := pow_le_pow_left₀ (mul_nonneg hu (Real.sqrt_nonneg _)) huN 2
  rw [mul_pow u, Real.sq_sqrt hN.le] at hSq
  linarith

end

end OjaSubspaceTracking
