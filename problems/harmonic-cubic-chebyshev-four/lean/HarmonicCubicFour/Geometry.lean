import HarmonicCubicFour.Normal4
import HarmonicCubicFour.Pole4

set_option autoImplicit false

/-!
# The reduction of a harmonic cubic form in four variables to the model
-/

namespace HarmonicCubicFour

open MvPolynomial Real

/-- Forms with the same values have the same mean square. -/
theorem meanSq_congr {p q : MvPolynomial (Fin 4) ℝ} (h : ∀ x, val p x = val q x) :
    meanSq p = meanSq q := by
  simp only [meanSq, h]

/-- A form bounded by one on the sphere has overlaps at most one. -/
theorem ovp_le_one {p : MvPolynomial (Fin 4) ℝ} (H : ∀ x : Space 4, ‖x‖ = 1 → |val p x| ≤ 1)
    (A : Space 4 ≃ₗᵢ[ℝ] Space 4) : ovp p A ≤ 1 := by
  have h1 : ∀ v : ℂ × ℂ, 2 * Complex.normSq v.1 + Complex.normSq v.2 = 3 →
      val p (A (ptx v)) ≤ 1 := fun v hv => by
    refine (le_abs_self _).trans (H _ ?_)
    rw [A.norm_map]
    have h := norm_ptx v
    rw [hv, div_self (by norm_num)] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have h2 : ∀ j, 2 * Complex.normSq (pt j).1 + Complex.normSq (pt j).2 = 3 := fun j => by
    rw [pt, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [ovp, ov, div_le_one (by norm_num)]
  refine (Finset.sum_le_sum fun j _ => h1 _ (h2 j)).trans ?_
  norm_num

theorem sz_pos : 0 < sz := sqrt_pos.2 (by norm_num)

theorem so_pos : 0 < so := sqrt_pos.2 (by norm_num)

theorem scl_apply (b : Fin 20 → ℝ) (i : Fin 20) : scl b i = b i * scl (fun _ => 1) i := by
  fin_cases i <;> simp [scl, mul_assoc]

theorem scl_one_pos (i : Fin 20) : 0 < scl (fun _ => 1) i := by
  have h1 := sz_pos
  have h2 := so_pos
  fin_cases i <;>
    simp only [scl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> positivity

theorem exists_scl (a : Fin 20 → ℝ) : ∃ b, a = scl b :=
  ⟨fun i => a i / scl (fun _ => 1) i, funext fun i => by
    rw [scl_apply, div_mul_cancel₀ _ (scl_one_pos i).ne']⟩

/-- The relations of harmonicity in the coordinates of the planes. -/
theorem relations_scl {b : Fin 20 → ℝ} (h : laplacian (quart (scl b)) = 0) :
    6 * b 0 + 2 * b 4 + 4 * b 7 + 4 * b 9 = 0 ∧ 2 * b 1 + 6 * b 10 + 4 * b 13 + 4 * b 15 = 0 ∧
      2 * b 2 + 2 * b 11 + 12 * b 16 + 4 * b 18 = 0 ∧
      2 * b 3 + 2 * b 12 + 4 * b 17 + 12 * b 19 = 0 := by
  obtain ⟨l0, l1, l2, l3⟩ := relations h
  have hs := sz_sq
  have ht := so_sq
  have h1 := sz_pos.ne'
  have h2 := so_pos.ne'
  simp only [scl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    at l0 l1 l2 l3
  refine ⟨mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h2 ?_,
    mul_left_cancel₀ h2 ?_⟩
  · linear_combination 2 / 3 * l0 - 2 / 3 * sz * (6 * b 0 + 2 * b 4) * hs -
      2 / 3 * sz * (2 * b 7 + 2 * b 9) * ht
  · linear_combination 2 / 3 * l1 - 2 / 3 * sz * (2 * b 1 + 6 * b 10) * hs -
      2 / 3 * sz * (2 * b 13 + 2 * b 15) * ht
  · linear_combination 2 / 3 * l2 - 2 / 3 * so * (2 * b 2 + 2 * b 11) * hs -
      2 / 3 * so * (6 * b 16 + 2 * b 18) * ht
  · linear_combination 2 / 3 * l3 - 2 / 3 * so * (2 * b 3 + 2 * b 12) * hs -
      2 / 3 * so * (2 * b 17 + 6 * b 19) * ht

/-- The reduction: either the mean of the square is small, or the form is a model. -/
theorem exists_model {p : MvPolynomial (Fin 4) ℝ} (hp : IsHarmonicCubic p) (hsup : supNorm p = 1) :
    32 * meanSq p < 9 ∨ ∃ (A : Space 4 ≃ₗᵢ[ℝ] Space 4) (w : ℝ) (c : ℕ → ℂ), 1 / 2 ≤ w ∧ w ≤ 1 ∧
      Model w c ∧ (∀ x, val p (A x) = cub w c (zc x) (oc x)) ∧ 32 * meanSq p = vform w c := by
  have hle : ∀ x : Space 4, ‖x‖ = 1 → |val p x| ≤ 1 := fun x hx => by
    rw [← hsup]; exact le_supNorm p hx
  obtain ⟨E, e, hE, he, hel, e0, e1, e2, e3, e5, e6, e8, e47, e79, e4, e9⟩ := exists_pole hp hsup
  have hmE : meanSq p = meanSq (quart e) := by
    have h := meanSq_of_val4 (c := 1) hp.1 he.1 E.symm fun x => by
      rw [one_mul, ← hE, LinearIsometryEquiv.apply_symm_apply]
    rw [h]; ring
  have hfork := fork he hel e0 e1 e2 e3 e5 e6 e8
  rcases lt_or_ge (32 * meanSq p) 9 with hlt | hge
  · exact Or.inl hlt
  right
  rw [← hmE] at hfork
  obtain ⟨F, hF⟩ := capture e0 e1 e2 e3 e5 e6 e8
  have hl := (relations he.2).1
  have hge2 := capture_ge (x := e 4) (y := e 7) (z := e 9) (by linarith) e47 e79 e4 e9 (by linarith)
  obtain ⟨A, hA⟩ := exists_max p
  have hcap : 1 / 2 ≤ ovp p A := by
    refine (hge2.trans hF).trans ((le_of_eq ?_).trans (hA (F.trans E)))
    rw [ovp, ovp]
    congr 1
    ext v
    rw [← hE]
    rfl
  have hq := isHarmonicCubic_change A hp
  obtain ⟨a, ha⟩ := exists_quart hq.1
  rw [ha] at hq
  have hval : ∀ x, val p (A x) = val (quart a) x := fun x => by rw [← val_change, ha]
  -- the coefficients in the coordinates of the planes
  obtain ⟨b, rfl⟩ := exists_scl a
  have hov : ∀ (f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) (B : Space 4 ≃ₗᵢ[ℝ] Space 4),
      (∀ v, B (ptx v) = ptx (f v)) → ov (fun v => qv b (f v).1.re (f v).1.im (f v).2.re
        (f v).2.im) = ovp p (B.trans A) := fun f B hB => by
    rw [ovp]
    congr 1
    ext v
    rw [LinearIsometryEquiv.trans_apply, hval, hB, val_scl, zc_ptx, oc_ptx]
  have hid : ov (fun v => qv b v.1.re v.1.im v.2.re v.2.im) = ovp p A :=
    hov LinearMap.id (LinearIsometryEquiv.refl ℝ _) fun v => rfl
  have hmax : MaxAt b := fun f hf => by
    obtain ⟨B, hB⟩ := exists_of_isom hf
    rw [hov f B hB, hid]
    exact hA _
  obtain ⟨l0, l1, l2, l3⟩ := relations_scl hq.2
  obtain ⟨w, c, rfl, hw⟩ := hmax.normal l0 l1 l2 l3
  rw [hid] at hw
  refine ⟨A, w, c, hw ▸ hcap, hw ▸ ovp_le_one hle A, ⟨fun z o hzo => ?_, fun f hf => ?_⟩,
    fun x => ?_, ?_⟩
  · have h1 : ‖ptx (z, o)‖ = 1 := by
      have h := norm_ptx (z, o)
      rw [hzo, div_self (by norm_num)] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    have h2 := hle (A (ptx (z, o))) (by rw [A.norm_map, h1])
    rw [hval, val_scl, zc_ptx, oc_ptx, ← cub_eq_qv] at h2
    exact (abs_le.1 h2).2
  · obtain ⟨B, hB⟩ := exists_of_isom hf
    have h := hov f B hB
    simp only [← cub_eq_qv] at h
    rw [h, hw]
    exact hA _
  · rw [hval, val_scl, ← cub_eq_qv]
  · have h := meanSq_of_val4 (c := 1) hp.1 hq.1 A.symm fun x => by
      rw [one_mul, ← hval, LinearIsometryEquiv.apply_symm_apply]
    rw [h, meanSq_quart hq.1, msq_cubCoef]
    ring

theorem lawson_eq :
    lawson = quart ![0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have c2 : (C 2 : MvPolynomial (Fin 4) ℝ) = 2 := map_ofNat C 2
  simp [lawson, quart, c2]
  ring

theorem val_lawson (x : Space 4) :
    val lawson x = (x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3 := by
  simp [val, lawson]

theorem supNorm_lawson : supNorm lawson ^ 2 = 4 / 27 := by
  obtain ⟨x, hx, hm⟩ := exists_eq_supNorm lawson
  refine le_antisymm ?_ ?_
  · rw [← hm, sq_abs, val_lawson]
    have hn := norm_sq_four x
    rw [hx] at hn
    have h1 : ((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) ^ 2 ≤
        (x 0 ^ 2 + x 1 ^ 2) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by
      have e : (x 0 ^ 2 + x 1 ^ 2) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) =
          ((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) ^ 2 +
            ((x 0 ^ 2 - x 1 ^ 2) * x 3 + 2 * x 0 * x 1 * x 2) ^ 2 := by ring
      rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _)
    refine h1.trans ?_
    have e : x 2 ^ 2 + x 3 ^ 2 = 1 - (x 0 ^ 2 + x 1 ^ 2) := by linarith
    have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    rw [e]
    generalize x 0 ^ 2 + x 1 ^ 2 = t at *
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 3 + t) (sq_nonneg (t - 2 / 3))]
  · have h1 : ‖ptx (1, 1)‖ = 1 := by
      have h := norm_ptx (1, 1)
      norm_num at h
      exact h.resolve_right fun h => by linarith [norm_nonneg (ptx (1, 1))]
    have h2 := le_supNorm lawson h1
    have h3 : val lawson (ptx (1, 1)) = 2 / 9 * so := by
      rw [val_lawson]
      change ((2 / 3 * sz * (1 : ℂ).re) ^ 2 - (2 / 3 * sz * (1 : ℂ).im) ^ 2) * (so / 3 * (1 :
        ℂ).re) -
        2 * (2 / 3 * sz * (1 : ℂ).re) * (2 / 3 * sz * (1 : ℂ).im) * (so / 3 * (1 : ℂ).im) = _
      rw [Complex.one_re, Complex.one_im]
      linear_combination 4 / 27 * so * sz_sq
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, h3] at h4
    refine le_trans (le_of_eq ?_) h4
    linear_combination (-4 / 81) * so_sq

theorem lawson_facts : IsHarmonicCubic lawson ∧ lawson ≠ 0 ∧ ratio lawson = 32 / 9 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [lawson_eq]
    exact isHomogeneous_quart _
  · rw [lawson_eq, laplacian_quart]
    simp
  · intro h
    have := val_lawson (WithLp.toLp 2 ![1, 0, 1, 0])
    rw [h] at this
    simp [val] at this
  · rw [ratio, supNorm_lawson, lawson_eq, meanSq_quart (isHomogeneous_quart _)]
    simp [msq]
    norm_num

end HarmonicCubicFour
