import HarmonicCubicFour.Circle
import HarmonicCubicFour.Model

set_option autoImplicit false

/-!
# Linear inequalities for the coefficients
-/

namespace HarmonicCubicFour

open ComplexConjugate

variable {w : ℝ} {c : ℕ → ℂ}

theorem sum_freq {E : Type*} [AddCommMonoid E] (g : ℕ → E) :
    ∑ k ∈ freq, g k = g 2 + (g 3 + (g 4 + (g 5 + g 6))) := by
  simp [freq]

/-- The coefficients of the form on the torus `(a e^{iφ}, b e^{-2iφ})`. -/
noncomputable def kap (a b : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then b * (4 * a ^ 2 - b ^ 2) / 3
  else if k = 3 then 6 / 7 * (2 / 3 * a ^ 3 + 1 / 2 * (a * b ^ 2))
  else if k = 4 then a ^ 2 * b else if k = 5 then a * b ^ 2 else b ^ 3

/-- The value of the form on the torus. -/
theorem cub_torus (a b : ℝ) {u : ℂ} (hu : ‖u‖ = 1) : cub w c (a * u) (b * conj u ^ 2) =
    w * (a ^ 2 * b) + (∑ k ∈ freq, (kap a b k : ℂ) * c k * u ^ k).re := by
  have h1 : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hz : Complex.normSq (a * u) = a ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hu]
    ring
  have ho : Complex.normSq (b * conj u ^ 2) = b ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, map_pow, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq, hu]
    ring
  have hco : conj ((b : ℂ) * conj u ^ 2) = b * u ^ 2 := by
    rw [map_mul, Complex.conj_ofReal, map_pow, Complex.conj_conj]
  have hcz : conj ((a : ℂ) * u) = a * conj u := by rw [map_mul, Complex.conj_ofReal]
  rw [cub, hz, ho, hco, hcz, sum_freq]
  have e1 : ((a : ℂ) * u) ^ 2 * (b * conj u ^ 2) = ((a ^ 2 * b : ℝ) : ℂ) := by
    have h2 : ((a : ℂ) * u) ^ 2 * (b * conj u ^ 2) = a ^ 2 * b * (u * conj u) ^ 2 := by ring
    rw [h2, h1]
    push_cast
    ring
  rw [e1, Complex.ofReal_re]
  congr 2
  have e3 : (a : ℂ) * conj u * ((b : ℂ) * u ^ 2) ^ 2 = a * b ^ 2 * u ^ 3 := by
    have h2 : (a : ℂ) * conj u * ((b : ℂ) * u ^ 2) ^ 2 = a * b ^ 2 * (u * conj u) * u ^ 3 := by
      ring
    rw [h2, h1]
    ring
  rw [e3]
  simp only [kap]
  norm_num
  ring

/-- Scaling. -/
theorem cub_smul (t : ℝ) (z o : ℂ) : cub w c (t * z) (t * o) = t ^ 3 * cub w c z o := by
  have hz : Complex.normSq (t * z) = t ^ 2 * Complex.normSq z := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have ho : Complex.normSq (t * o) = t ^ 2 * Complex.normSq o := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have e1 : ((t : ℂ) * z) ^ 2 * (t * o) = ((t ^ 3 : ℝ) : ℂ) * (z ^ 2 * o) := by
    push_cast
    ring
  have e2 : ∀ X Y : ℂ, X = ((t ^ 3 : ℝ) : ℂ) * Y → X.re = t ^ 3 * Y.re := fun X Y h => by
    rw [h, Complex.re_ofReal_mul]
  rw [cub, cub, hz, ho, map_mul, map_mul, Complex.conj_ofReal, mul_add (t ^ 3)]
  refine congrArg₂ (· + ·) ?_ (e2 _ _ ?_)
  · rw [e1, Complex.re_ofReal_mul]
    ring
  · push_cast
    ring

/-- The inequality at a torus. -/
theorem Model.torus (h : Model w c) {a b C : ℝ} (hC : 0 < C) (hab : 0 < 2 * a ^ 2 + b ^ 2)
    (hCab : ((2 * a ^ 2 + b ^ 2) / 3) ^ 3 ≤ C ^ 2) {v : ℂ} (hv : ‖v‖ = 1) :
    Nonneg (C - w * (a ^ 2 * b)) fun k => -(kap a b k : ℂ) * v ^ k * c k := by
  intro u hu
  obtain ⟨m, hm⟩ : ∃ m, m = (2 * a ^ 2 + b ^ 2) / 3 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hs0 : 0 < √m := Real.sqrt_pos.2 hm0
  have hs2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hvu : ‖v * u‖ = 1 := by rw [norm_mul, hv, hu, one_mul]
  have hn1 : Complex.normSq (v * u) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hvu, one_pow]
  -- the point on the sphere
  have e1 : (√m)⁻¹ * (√m)⁻¹ = m⁻¹ := by rw [← mul_inv, ← sq, hs2]
  have ez : Complex.normSq (((√m)⁻¹ : ℝ) * (a * (v * u))) = m⁻¹ * a ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul (a : ℂ), hn1, Complex.normSq_ofReal,
      Complex.normSq_ofReal, e1]
    ring
  have eo : Complex.normSq (((√m)⁻¹ : ℝ) * (b * conj (v * u) ^ 2)) = m⁻¹ * b ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul (b : ℂ), map_pow, Complex.normSq_conj, hn1,
      Complex.normSq_ofReal, Complex.normSq_ofReal, e1]
    ring
  have h1 := h.le_one (((√m)⁻¹ : ℝ) * (a * (v * u))) (((√m)⁻¹ : ℝ) * (b * conj (v * u) ^ 2)) (by
    have e2 : 2 * a ^ 2 + b ^ 2 = 3 * m := by rw [hm]; ring
    have e3 : 2 * (m⁻¹ * a ^ 2) + m⁻¹ * b ^ 2 = m⁻¹ * (2 * a ^ 2 + b ^ 2) := by ring
    rw [ez, eo, e3, e2]
    field_simp)
  rw [cub_smul, cub_torus a b hvu] at h1
  have hsC : √m ^ 3 ≤ C := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hC.le ?_
    have e1 : (√m ^ 3) ^ 2 = (√m ^ 2) ^ 3 := by ring
    rw [e1, hs2, hm]
    exact hCab
  have h2 : w * (a ^ 2 * b) + (∑ k ∈ freq, (kap a b k : ℂ) * c k * (v * u) ^ k).re ≤ C := by
    have h3 : (√m)⁻¹ ^ 3 * (w * (a ^ 2 * b) +
        (∑ k ∈ freq, (kap a b k : ℂ) * c k * (v * u) ^ k).re) * √m ^ 3 ≤ 1 * √m ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : (√m)⁻¹ ^ 3 * √m ^ 3 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hs0.ne', one_pow]
    have h5 : (√m)⁻¹ ^ 3 * (w * (a ^ 2 * b) +
        (∑ k ∈ freq, (kap a b k : ℂ) * c k * (v * u) ^ k).re) * √m ^ 3 =
        (√m)⁻¹ ^ 3 * √m ^ 3 * (w * (a ^ 2 * b) +
          (∑ k ∈ freq, (kap a b k : ℂ) * c k * (v * u) ^ k).re) := by ring
    rw [h5, h4, one_mul, one_mul] at h3
    linarith
  have h6 : ∑ k ∈ freq, -(kap a b k : ℂ) * v ^ k * c k * u ^ k =
      -∑ k ∈ freq, (kap a b k : ℂ) * c k * (v * u) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  rw [trig, h6, Complex.neg_re]
  linarith

/-- The rotation of the coefficients. -/
noncomputable def turn (u : ℂ) (c : ℕ → ℂ) (k : ℕ) : ℂ := c k * u ^ k

theorem cub_turn {u : ℂ} (hu : ‖u‖ = 1) (z o : ℂ) :
    cub w (turn u c) z o = cub w c (u * z) (conj u ^ 2 * o) := by
  have h1 : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hz : Complex.normSq (u * z) = Complex.normSq z := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, hu]
    ring
  have ho : Complex.normSq (conj u ^ 2 * o) = Complex.normSq o := by
    rw [Complex.normSq_mul, map_pow, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hu]
    ring
  rw [cub, cub, hz, ho]
  simp only [turn, map_mul, map_pow, Complex.conj_conj]
  congr 2
  · congr 1
    have e1 : (u * z) ^ 2 * (conj u ^ 2 * o) = (u * conj u) ^ 2 * (z ^ 2 * o) := by ring
    rw [e1, h1]
    ring
  · have e3 : conj u * conj z * (u ^ 2 * conj o) ^ 2 = (u * conj u) * u ^ 3 *
        (conj z * conj o ^ 2) := by ring
    rw [e3, h1]
    ring

/-- The rotation `(z, o) ↦ (u z, conj u² o)`. -/
noncomputable def rot (u : ℂ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ where
  toFun v := (u * v.1, conj u ^ 2 * v.2)
  map_add' v v' := by simp [mul_add]
  map_smul' t v := by
    ext <;> simp [mul_left_comm]

theorem isom_rot {u : ℂ} (hu : ‖u‖ = 1) : Isom (rot u) := by
  intro v
  simp only [rot, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Complex.normSq_mul, Complex.normSq_mul, map_pow, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq u, hu]
  ring

theorem Isom.comp {f g : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ} (hf : Isom f) (hg : Isom g) : Isom (f.comp g) :=
  fun v => by rw [LinearMap.comp_apply, hf, hg]

theorem Model.turn (h : Model w c) {u : ℂ} (hu : ‖u‖ = 1) : Model w (turn u c) where
  le_one z o hzo := by
    rw [cub_turn hu]
    refine h.le_one _ _ ?_
    rw [Complex.normSq_mul, Complex.normSq_mul, map_pow, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq u, hu]
    linarith
  ov_le f hf := by
    have h1 := h.ov_le ((rot u).comp f) ((isom_rot hu).comp hf)
    refine le_trans (le_of_eq ?_) h1
    congr 1
    funext v
    rw [cub_turn hu]
    rfl

theorem vform_turn {u : ℂ} (hu : ‖u‖ = 1) : vform w (HarmonicCubicFour.turn u c) = vform w c := by
  have h1 : ∀ k, Complex.normSq (HarmonicCubicFour.turn u c k) = Complex.normSq (c k) := fun k => by
    rw [HarmonicCubicFour.turn, Complex.normSq_mul, map_pow, Complex.normSq_eq_norm_sq u, hu]
    ring
  simp only [vform, h1]

/-- The conjugate coefficients. -/
theorem cub_conj (z o : ℂ) : cub w (fun k => conj (c k)) z o = cub w c (conj z) (conj o) := by
  rw [cub, cub, Complex.normSq_conj, Complex.normSq_conj]
  congr 1
  · rw [← map_pow, ← map_mul, Complex.conj_re]
  · rw [← Complex.conj_re]
    congr 1
    simp only [map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]

/-- Conjugation as a linear map. -/
noncomputable def conjMap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ where
  toFun v := (conj v.1, conj v.2)
  map_add' v v' := by simp
  map_smul' t v := by
    ext <;> simp

theorem isom_conjMap : Isom conjMap := by
  intro v
  simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.normSq_conj]

theorem Model.conj (h : Model w c) : Model w fun k => conj (c k) where
  le_one z o hzo := by
    rw [cub_conj]
    refine h.le_one _ _ ?_
    rwa [Complex.normSq_conj, Complex.normSq_conj]
  ov_le f hf := by
    have h1 := h.ov_le (conjMap.comp f) (isom_conjMap.comp hf)
    refine le_trans (le_of_eq ?_) h1
    congr 1
    funext v
    rw [cub_conj]
    rfl

end HarmonicCubicFour
