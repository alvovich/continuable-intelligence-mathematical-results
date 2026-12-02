import WignerDilation.OperatorProofs.FockNorm
import WignerDilation.OperatorProofs.ShiftEdge

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators
open ContinuousLinearMap

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
private theorem star_creation_square_mul_creation_square (i j : ι) :
    star (creation i * creation i) * (creation j * creation j) =
      if i = j then (1 : FockOperator ι) else 0 := by
  rw [star_mul]
  calc
    _ = star (creation i) * (star (creation i) * creation j) * creation j := by
      noncomm_ring
    _ = _ := by
      rw [creation_adjoint_mul]
      split_ifs with h
      · subst j
        rw [mul_one, creation_adjoint_mul, if_pos rfl]
      · simp

set_option maxHeartbeats 600000 in
-- Expansion of the square sum and compression uses the operator norm on the full word space.
/-- The exact upper edge of the free semicircular square sum in the full Fock representation. -/
theorem semicircular_squareSum_norm [Nonempty ι] :
    Real.sqrt ‖∑ i : ι, semicircular i * semicircular i‖ =
      1 + Real.sqrt (Fintype.card ι) := by
  let d : ℝ := Fintype.card ι
  let a := Real.sqrt d
  let b := d + 1
  let Q : FockOperator ι := ∑ i : ι, creation i * creation i
  let V := a⁻¹ • Q
  let T := b • (1 : FockOperator ι) + a • (V + star V)
  let A : FockOperator ι := ∑ i : ι, semicircular i * semicircular i
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hd
  have haSq : a * a = d := by rw [← pow_two, Real.sq_sqrt hd.le]
  have hQ : star Q * Q = d • (1 : FockOperator ι) := by
    simp only [Q, star_sum, Finset.sum_mul, Finset.mul_sum,
      star_creation_square_mul_creation_square]
    simp [d, Nat.cast_smul_eq_nsmul]
  have hreal (r : ℝ) (L : FockOperator ι) : star (r • L) = r • star L := by
    change star ((r : ℂ) • L) = (r : ℂ) • star L
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hVs : star V = a⁻¹ • star Q := hreal _ _
  have hVV : star V * V = 1 := by
    rw [hVs]
    change (a⁻¹ • star Q) * (a⁻¹ • Q) = 1
    rw [smul_mul_assoc, mul_smul_comm, hQ, smul_smul, smul_smul]
    have hc : a⁻¹ * (a⁻¹ * d) = 1 := by
      rw [← haSq, inv_mul_cancel_left₀ ha.ne', inv_mul_cancel₀ ha.ne']
    rw [mul_assoc, hc, one_smul]
  have hV : Isometry V := V.isometry_iff_adjoint_comp_self.mpr hVV
  have hVac : V.adjoint vacuumVector = 0 := by
    change star V vacuumVector = 0
    rw [hVs]
    have h (i : ι) : (star (creation i) * star (creation i)) vacuumVector = 0 := by
      change (creation i).adjoint ((creation i).adjoint vacuumVector) = 0
      rw [creation_adjoint_vacuum, map_zero]
    simp only [Q, star_sum, star_mul, smul_apply, sum_apply, h, Finset.sum_const_zero, smul_zero]
  have hVT : vacuumProjection * V = 0 := by
    ext x w
    change (vacuumProjection (V x)) w = 0
    rw [vacuumProjection_apply]
    have h (i : ι) : (creation i (creation i x)) ([] : List ι) = 0 := rfl
    have hh : Q x [] = 0 := by
      change (∑ i : ι, creation i * creation i) x [] = 0
      rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ h i
    have hv : V x [] = 0 := by
      change (((a⁻¹ : ℝ) : ℂ) • Q x) [] = 0
      rw [lp.coeFn_smul, Pi.smul_apply, hh, smul_zero]
    simp [hv]
  have hApositive : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro i _
    have hi : IsSelfAdjoint (semicircular i) := by simp [semicircular, IsSelfAdjoint, add_comm]
    simpa only [hi.star_eq] using star_mul_self_nonneg (semicircular i)
  have hA : A = T - vacuumProjection := by
    have h1 : ∑ i : ι, star (creation i) * creation i = d • (1 : FockOperator ι) := by
      simp [creation_adjoint_mul, d, Nat.cast_smul_eq_nsmul]
    have h2 : a • (V + star V) = Q + star Q := by
      rw [hVs, smul_add]
      change a • (a⁻¹ • Q) + a • (a⁻¹ • star Q) = _
      rw [smul_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, one_smul]
    rw [show T = b • (1 : FockOperator ι) + a • (V + star V) by rfl, h2]
    simp only [A, semicircular, add_mul, mul_add, Finset.sum_add_distrib,
      creation_sum_range, h1, Q, star_sum, star_mul, b, add_smul, one_smul]
    abel
  have hTnorm : ‖T‖ = b + 2 * a :=
    shifted_isometry_norm hV vacuumVector norm_vacuumVector hVac ha.le (by dsimp [b]; positivity)
  have hupper : ‖A‖ ≤ b + 2 * a := by
    have hSa : IsSelfAdjoint T := by
      change star T = T
      simp only [T, star_add, hreal, star_one, star_star]
      rw [add_comm (star V) V]
    have hAT : A ≤ T := by rw [hA]; exact sub_le_self _ vacuumProjection_positive
    exact (CStarAlgebra.norm_le_iff_le_algebraMap A (by dsimp [a, b]; positivity) hApositive).2
      (hAT.trans (hTnorm ▸ hSa.le_algebraMap_norm_self))
  have hvnorm : ‖V‖ ≤ 1 := by
    apply opNorm_le_bound V zero_le_one
    intro x
    simp only [one_mul]
    rw [← dist_zero_right, ← map_zero V, hV.dist_eq, dist_zero_right]
  have hcomp : star V * A * V = T := by
    rw [hA]
    have hP : star V * vacuumProjection * V = 0 := by rw [mul_assoc, hVT, mul_zero]
    have hVVV : star V * star V * V = star V := by rw [mul_assoc, hVV, mul_one]
    simp only [mul_sub, sub_mul, hP, sub_zero, T, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, hVV, hVVV, one_mul, smul_add]
  have hlower : b + 2 * a ≤ ‖A‖ := calc
    b + 2 * a = ‖star V * A * V‖ := by rw [hcomp, hTnorm]
    _ ≤ (‖star V‖ * ‖A‖) * ‖V‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖A‖ := by
      rw [norm_star]
      have h := mul_le_mul_of_nonneg_right hvnorm (norm_nonneg A)
      nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg V),
        mul_le_mul_of_nonneg_left hvnorm (norm_nonneg A)]
  change Real.sqrt ‖A‖ = 1 + a
  rw [le_antisymm hupper hlower]
  have h : b + 2 * a = (1 + a) ^ 2 := by dsimp [b]; nlinarith [haSq]
  rw [h, Real.sqrt_sq (by positivity)]

end WignerDilation.OperatorProofs
