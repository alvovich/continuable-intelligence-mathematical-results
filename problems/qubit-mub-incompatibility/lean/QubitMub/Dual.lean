import QubitMub.Frames

/-!
# The upper bound for a pair qMUB

The dual point is built from the projection `P` on the plane of the pair:
`X_i = (λ/2) P - A_i`, `i = 0, 1`, and `X_2 = (1 - λ/2) P` with `λ = 1 + 1/√2`;
the same for `b`.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

/-- The trace of the product of two positive semidefinite matrices. -/
theorem trace_mul_nonneg {d : ℕ} {M W : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    (hW : W.PosSemidef) : 0 ≤ (M * W).trace.re := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hW
  rw [Matrix.mul_sum, trace_sum, re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg (v k))).1

/-- Weak duality. -/
theorem weak_duality {d m n : ℕ} {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    {B : Fin n → Matrix (Fin d) (Fin d) ℂ} (h : JointlyMeasurable A B)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (Y : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hXY : ∀ i j, (X i + Y j).PosSemidef) :
    0 ≤ (∑ i, (A i * X i).trace + ∑ j, (B j * Y j).trace).re := by
  obtain ⟨G, hG, hA, hB⟩ := h
  have e : ∑ i, (A i * X i).trace + ∑ j, (B j * Y j).trace =
      ∑ i, ∑ j, (G i j * (X i + Y j)).trace := by
    simp_rw [mul_add, trace_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hA, Matrix.sum_mul, trace_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hB, Matrix.sum_mul, trace_sum]
  rw [e, re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [re_sum]
  exact Finset.sum_nonneg fun j _ => trace_mul_nonneg (hG i j) (hXY i j)

theorem trace_measurement_mul {d : ℕ} (a : Bases d) (i k : Fin d) :
    (measurement a i * measurement a k).trace = if i = k then 1 else 0 := by
  have h := coord_self a i k
  rw [coord] at h
  rw [measurement, measurement, vecMulVec_mul_vecMulVec, trace_vecMulVec, h, dotProduct_smul]
  split_ifs with hik
  · subst hik
    have h' := coord_self a i i
    rw [coord, if_pos rfl, dotProduct_comm] at h'
    rw [h', smul_eq_mul, mul_one]
  · simp

/-- The form of `λ P - A_i - B_j` is nonnegative. -/
theorem plane_form (α₀ α₁ : ℂ) (s : ℝ) (hs : s ^ 2 = 1) :
    0 ≤ (1 + 1 / √2) * (normSq α₀ + normSq α₁) - normSq α₀ -
      normSq (((1 / √2 : ℝ) : ℂ) * (α₀ + s * α₁)) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have h3 : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith
  have hκ : normSq ((-s / 2 : ℝ) : ℂ) ≤ ((√2 - 1) / 2) * ((√2 + 1) / 2) := by
    rw [normSq_ofReal]
    nlinarith
  have h := form_nonneg (by linarith) (by linarith) hκ α₀ α₁
  have e : normSq (((1 / √2 : ℝ) : ℂ) * (α₀ + s * α₁)) = 1 / 2 * normSq (α₀ + s * α₁) := by
    rw [normSq_mul, normSq_ofReal, h3]
    congr 1
    nlinarith
  rw [e, h3]
  refine h.trans_eq ?_
  simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, add_re, add_im]
  linear_combination ((1 / 2) * (α₁.re * α₁.re + α₁.im * α₁.im)) * hs

/-- The upper bound for the robustness of a pair qMUB. -/
theorem le_of_jointlyMeasurable {a b : Bases 3} (hab : IsQMUB a b) {η : ℝ}
    (h : JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b))) :
    η ≤ qMUBValue 3 := by
  have hu : ∀ i j, overlap a b i j = qMUBMatrix i j := fun i j => by
    rw [overlap_eq_inner, hab]
  have h22 : measurement a 2 = measurement b 2 := by
    have e := sum_coord a (b 2).ofLp
    simp only [Fin.sum_univ_three, coord_basis, hu] at e
    have : (a 2).ofLp = (b 2).ofLp := by
      rw [← e]
      simp [qMUBMatrix]
    rw [measurement, measurement, this]
  have hA := sum_measurement a
  have hB := sum_measurement b
  rw [Fin.sum_univ_three] at hA hB
  have hP : measurement a 0 + measurement a 1 = measurement b 0 + measurement b 1 := by
    rw [← h22] at hB
    exact add_right_cancel (hA.trans hB.symm)
  set P := measurement a 0 + measurement a 1 with hPdef
  set l : ℝ := 1 + 1 / √2 with hl
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hl2 : l ≤ 2 := by
    have : 1 / √2 ≤ 1 := by rw [div_le_one h0]; exact h1
    linarith
  set X : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    ![((l / 2 : ℝ) : ℂ) • P - measurement a 0, ((l / 2 : ℝ) : ℂ) • P - measurement a 1,
      ((1 - l / 2 : ℝ) : ℂ) • P] with hX
  set Y : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    ![((l / 2 : ℝ) : ℂ) • P - measurement b 0, ((l / 2 : ℝ) : ℂ) • P - measurement b 1,
      ((1 - l / 2 : ℝ) : ℂ) • P] with hY
  have hPpos : P.PosSemidef := (posSemidef_measurement a 0).add (posSemidef_measurement a 1)
  have hβ0 : ∀ x, coord b x 0 = ((1 / √2 : ℝ) : ℂ) * (coord a x 0 + (1 : ℝ) * coord a x 1) :=
    fun x => by
      rw [coord_change a b, Fin.sum_univ_three, hu, hu, hu]
      simp [qMUBMatrix]
      ring
  have hβ1 : ∀ x, coord b x 1 = ((1 / √2 : ℝ) : ℂ) * (coord a x 0 + (-1 : ℝ) * coord a x 1) :=
    fun x => by
      rw [coord_change a b, Fin.sum_univ_three, hu, hu, hu]
      simp [qMUBMatrix]
      ring
  have plane : ∀ i j, (∀ x, 0 ≤ l * (normSq (coord a x 0) + normSq (coord a x 1)) -
      normSq (coord a x i) - normSq (coord b x j)) →
      (((l / 2 : ℝ) : ℂ) • P - measurement a i +
        (((l / 2 : ℝ) : ℂ) • P - measurement b j)).PosSemidef := fun i j hx => by
    have e : ((l / 2 : ℝ) : ℂ) • P - measurement a i + (((l / 2 : ℝ) : ℂ) • P - measurement b j) =
        (l : ℂ) • P - measurement a i - measurement b j := by
      push_cast
      module
    rw [e]
    have hH : ((l : ℂ) • P - measurement a i - measurement b j).IsHermitian := by
      have k1 := isHermitian_measurement a i
      have k2 := isHermitian_measurement b j
      have k3 := hPpos.isHermitian
      rw [IsHermitian, conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, k1.eq, k2.eq,
        k3.eq, star_def, conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
    rw [sub_mulVec, sub_mulVec, smul_mulVec, hPdef, add_mulVec, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_add, sub_re, sub_re, smul_eq_mul, re_ofReal_mul, add_re,
      form_measurement, form_measurement, form_measurement, form_measurement]
    exact hx x
  have hXY : ∀ i j, (X i + Y j).PosSemidef := by
    intro i j
    fin_cases i <;> fin_cases j
    · refine plane 0 0 fun x => ?_
      rw [hβ0]
      exact plane_form _ _ 1 (by norm_num)
    · refine plane 0 1 fun x => ?_
      rw [hβ1]
      exact plane_form _ _ (-1) (by norm_num)
    · change (((l / 2 : ℝ) : ℂ) • P - measurement a 0 + ((1 - l / 2 : ℝ) : ℂ) • P).PosSemidef
      have e : ((l / 2 : ℝ) : ℂ) • P - measurement a 0 + ((1 - l / 2 : ℝ) : ℂ) • P =
          measurement a 1 := by
        rw [hPdef]; push_cast; module
      rw [e]
      exact posSemidef_measurement a 1
    · refine plane 1 0 fun x => ?_
      have k := plane_form (coord a x 1) (coord a x 0) 1 (by norm_num)
      rw [hβ0, add_comm (coord a x 0)]
      simp only [ofReal_one, one_mul] at k ⊢
      linarith
    · refine plane 1 1 fun x => ?_
      have k := plane_form (coord a x 1) (coord a x 0) (-1) (by norm_num)
      have e : ((1 / √2 : ℝ) : ℂ) * (coord a x 0 + (-1 : ℝ) * coord a x 1) =
          -(((1 / √2 : ℝ) : ℂ) * (coord a x 1 + (-1 : ℝ) * coord a x 0)) := by
        push_cast; ring
      rw [hβ1, e, normSq_neg]
      linarith
    · change (((l / 2 : ℝ) : ℂ) • P - measurement a 1 + ((1 - l / 2 : ℝ) : ℂ) • P).PosSemidef
      have e : ((l / 2 : ℝ) : ℂ) • P - measurement a 1 + ((1 - l / 2 : ℝ) : ℂ) • P =
          measurement a 0 := by
        rw [hPdef]; push_cast; module
      rw [e]
      exact posSemidef_measurement a 0
    · change (((1 - l / 2 : ℝ) : ℂ) • P + (((l / 2 : ℝ) : ℂ) • P - measurement b 0)).PosSemidef
      have e : ((1 - l / 2 : ℝ) : ℂ) • P + (((l / 2 : ℝ) : ℂ) • P - measurement b 0) =
          measurement b 1 := by
        rw [hP]; push_cast; module
      rw [e]
      exact posSemidef_measurement b 1
    · change (((1 - l / 2 : ℝ) : ℂ) • P + (((l / 2 : ℝ) : ℂ) • P - measurement b 1)).PosSemidef
      have e : ((1 - l / 2 : ℝ) : ℂ) • P + (((l / 2 : ℝ) : ℂ) • P - measurement b 1) =
          measurement b 0 := by
        rw [hP]; push_cast; module
      rw [e]
      exact posSemidef_measurement b 0
    · change (((1 - l / 2 : ℝ) : ℂ) • P + ((1 - l / 2 : ℝ) : ℂ) • P).PosSemidef
      have hc : (0 : ℂ) ≤ ((1 - l / 2 : ℝ) : ℂ) := by
        have : (0 : ℝ) ≤ 1 - l / 2 := by linarith
        exact_mod_cast this
      exact (hPpos.smul hc).add (hPpos.smul hc)
  -- the value of the dual point
  have value : ∀ (c : Bases 3), P = measurement c 0 + measurement c 1 →
      ∀ Z : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
      Z = ![((l / 2 : ℝ) : ℂ) • P - measurement c 0, ((l / 2 : ℝ) : ℂ) • P - measurement c 1,
        ((1 - l / 2 : ℝ) : ℂ) • P] →
      ∑ i, (depolarise η (measurement c) i * Z i).trace =
        ((η * (l - 2) + (1 - η) / 3 * l : ℝ) : ℂ) := by
    intro c hc Z hZ
    have e : ∀ i, (depolarise η (measurement c) i * Z i).trace =
        (η : ℂ) * (measurement c i * Z i).trace + (((1 - η) / (3 : ℕ) : ℝ) : ℂ) * (Z i).trace :=
      fun i => by
        rw [depolarise_measurement, add_mul, trace_add, smul_mul_assoc, smul_mul_assoc, one_mul,
          trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    simp_rw [e]
    rw [Fin.sum_univ_three, hZ, hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_sub, mul_smul_comm,
      mul_add, trace_sub, trace_smul, trace_add, trace_measurement_mul, trace_measurement]
    simp
    ring
  have hw := weak_duality h X Y hXY
  rw [value a hPdef X hX, value b hP Y hY, ← ofReal_add, ofReal_re] at hw
  have h3 : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff h0.ne' (by norm_num)]; nlinarith
  rw [hl, h3] at hw
  rw [qMUBValue]
  have hv : 1 / 2 * (1 + √2 / ((3 : ℕ) + √2)) = (3 + 2 * √2) / (2 * (3 + √2)) := by
    push_cast
    field_simp
    ring
  rw [hv, le_div_iff₀ (by positivity)]
  nlinarith

end QubitMub
