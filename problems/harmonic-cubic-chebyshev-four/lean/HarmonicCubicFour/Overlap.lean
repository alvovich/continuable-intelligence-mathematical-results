import HarmonicCubicFour.Rows

set_option autoImplicit false

/-!
# Two isometries: a permutation of the coordinates and a reflection
-/

namespace HarmonicCubicFour

open ComplexConjugate

variable {w : ℝ} {c : ℕ → ℂ}

/-- The value of a function at the eight points. -/
theorem pt_eq (j : ℕ) : pt j = (⟨Real.cos (Real.pi * j / 4), Real.sin (Real.pi * j / 4)⟩,
    ⟨Real.cos (Real.pi * j / 2), -Real.sin (Real.pi * j / 2)⟩) := by
  rw [pt]
  refine Prod.ext ?_ ?_
  · apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  · apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- The eight points. -/
theorem pts (s : ℝ) (hs : s = √2 / 2) : pt 0 = (⟨1, 0⟩, ⟨1, 0⟩) ∧ pt 1 = (⟨s, s⟩, ⟨0, -1⟩) ∧
    pt 2 = (⟨0, 1⟩, ⟨-1, 0⟩) ∧ pt 3 = (⟨-s, s⟩, ⟨0, 1⟩) ∧ pt 4 = (⟨-1, 0⟩, ⟨1, 0⟩) ∧
    pt 5 = (⟨-s, -s⟩, ⟨0, -1⟩) ∧ pt 6 = (⟨0, -1⟩, ⟨-1, 0⟩) ∧ pt 7 = (⟨s, -s⟩, ⟨0, 1⟩) := by
  have c4 : Real.cos (Real.pi / 4) = s := by rw [hs, Real.cos_pi_div_four]
  have s4 : Real.sin (Real.pi / 4) = s := by rw [hs, Real.sin_pi_div_four]
  have c2 := Real.cos_pi_div_two
  have s2 := Real.sin_pi_div_two
  -- addition formulas
  have hc : ∀ x, Real.cos (x + Real.pi / 2) = -Real.sin x := Real.cos_add_pi_div_two
  have hs' : ∀ x, Real.sin (x + Real.pi / 2) = Real.cos x := Real.sin_add_pi_div_two
  have hcp : ∀ x, Real.cos (x + Real.pi) = -Real.cos x := Real.cos_add_pi
  have hsp : ∀ x, Real.sin (x + Real.pi) = -Real.sin x := Real.sin_add_pi
  have a3 : Real.pi * 3 / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have a5 : Real.pi * 5 / 4 = Real.pi / 4 + Real.pi := by ring
  have a6 : Real.pi * 6 / 4 = Real.pi / 2 + Real.pi := by ring
  have a7 : Real.pi * 7 / 4 = Real.pi / 4 + Real.pi / 2 + Real.pi := by ring
  have b3 : Real.pi * 3 / 2 = Real.pi / 2 + Real.pi := by ring
  have b4 : Real.pi * 4 / 2 = 0 + Real.pi + Real.pi := by ring
  have b5 : Real.pi * 5 / 2 = Real.pi / 2 + Real.pi + Real.pi := by ring
  have b6 : Real.pi * 6 / 2 = 0 + Real.pi + Real.pi + Real.pi := by ring
  have b7 : Real.pi * 7 / 2 = Real.pi / 2 + Real.pi + Real.pi + Real.pi := by ring
  have a2 : Real.pi * 2 / 4 = Real.pi / 2 := by ring
  have a4 : Real.pi * 4 / 4 = 0 + Real.pi := by ring
  have b2 : Real.pi * 2 / 2 = 0 + Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pt_eq]; norm_num
  · rw [pt_eq]
    norm_num [c4, s4, c2, s2]
  · rw [pt_eq]
    norm_num [a2, b2, hcp, hsp, c2, s2]
  · rw [pt_eq]
    norm_num [a3, b3, hcp, hsp, hc, hs', c2, s2, c4, s4]
  · rw [pt_eq]
    norm_num [a4, b4, hcp, hsp]
  · rw [pt_eq]
    norm_num [a5, b5, hcp, hsp, c2, s2, c4, s4]
  · rw [pt_eq]
    norm_num [a6, b6, hcp, hsp, c2, s2]
  · rw [pt_eq]
    norm_num [a7, b7, hcp, hsp, hc, hs', c2, s2, c4, s4]

/-- The mean of a function of four real coordinates. -/
theorem ov_eq (s : ℝ) (hs : s = √2 / 2) (F : ℂ × ℂ → ℝ) : ov F =
    (F (⟨1, 0⟩, ⟨1, 0⟩) + F (⟨s, s⟩, ⟨0, -1⟩) + F (⟨0, 1⟩, ⟨-1, 0⟩) + F (⟨-s, s⟩, ⟨0, 1⟩) +
      F (⟨-1, 0⟩, ⟨1, 0⟩) + F (⟨-s, -s⟩, ⟨0, -1⟩) + F (⟨0, -1⟩, ⟨-1, 0⟩) +
        F (⟨s, -s⟩, ⟨0, 1⟩)) / 8 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := pts s hs
  rw [ov]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6, h7]

/-- The cubic form in real coordinates. -/
theorem cub_real (z₁ z₂ o₁ o₂ : ℝ) : cub w c ⟨z₁, z₂⟩ ⟨o₁, o₂⟩ =
    w * ((z₁ ^ 2 - z₂ ^ 2) * o₁ - 2 * z₁ * z₂ * o₂) +
    (4 * (z₁ ^ 2 + z₂ ^ 2) - (o₁ ^ 2 + o₂ ^ 2)) / 3 * ((c 2).re * o₁ + (c 2).im * o₂) +
    6 / 7 * ((c 3).re * (2 / 3 * (z₁ ^ 3 - 3 * z₁ * z₂ ^ 2) +
        1 / 2 * (z₁ * (o₁ ^ 2 - o₂ ^ 2) - 2 * z₂ * o₁ * o₂)) -
      (c 3).im * (2 / 3 * (3 * z₁ ^ 2 * z₂ - z₂ ^ 3) +
        1 / 2 * (-2 * z₁ * o₁ * o₂ - z₂ * (o₁ ^ 2 - o₂ ^ 2)))) +
    ((c 4).re * ((z₁ ^ 2 - z₂ ^ 2) * o₁ + 2 * z₁ * z₂ * o₂) -
      (c 4).im * (2 * z₁ * z₂ * o₁ - (z₁ ^ 2 - z₂ ^ 2) * o₂)) +
    ((c 5).re * (z₁ * (o₁ ^ 2 - o₂ ^ 2) + 2 * z₂ * o₁ * o₂) -
      (c 5).im * (z₂ * (o₁ ^ 2 - o₂ ^ 2) - 2 * z₁ * o₁ * o₂)) +
    ((c 6).re * (o₁ ^ 3 - 3 * o₁ * o₂ ^ 2) - (c 6).im * (o₂ ^ 3 - 3 * o₁ ^ 2 * o₂)) := by
  simp only [cub, Complex.normSq_mk, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The permutation of two real coordinates. -/
noncomputable def swapMap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ where
  toFun v := (⟨v.1.re, v.2.im / √2⟩, ⟨v.2.re, √2 * v.1.im⟩)
  map_add' v v' := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext
      · simp
      · simp [add_div]
    · apply Complex.ext
      · simp
      · simp [mul_add]
  map_smul' t v := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext
      · simp
      · simp [mul_div_assoc]
    · apply Complex.ext
      · simp
      · simp [mul_left_comm]

theorem isom_swapMap : Isom swapMap := by
  intro v
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : √2 ≠ (0 : ℝ) := by positivity
  simp only [swapMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.normSq_apply]
  have e1 : v.2.im / √2 * (v.2.im / √2) = v.2.im * v.2.im / 2 := by
    rw [div_mul_div_comm, ← sq (√2), h2]
  have e2 : √2 * v.1.im * (√2 * v.1.im) = 2 * (v.1.im * v.1.im) := by
    linear_combination (v.1.im * v.1.im) * h2
  rw [e1, e2]
  ring

/-- The reflection. -/
noncomputable def reflMap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ where
  toFun v := (⟨v.1.re, (v.1.im + 2 * v.2.im) / 3⟩, ⟨v.2.re, (4 * v.1.im - v.2.im) / 3⟩)
  map_add' v v' := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext
      · simp
      · simp only [Prod.fst_add, Prod.snd_add, Complex.add_im]
        ring
    · apply Complex.ext
      · simp
      · simp only [Prod.fst_add, Prod.snd_add, Complex.add_im]
        ring
  map_smul' t v := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext
      · simp
      · simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        ring
    · apply Complex.ext
      · simp
      · simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        ring

theorem isom_reflMap : Isom reflMap := by
  intro v
  simp only [reflMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.normSq_apply]
  ring

theorem Isom.neg {f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ} (hf : Isom f) : Isom (-f) := by
  intro v
  have h := hf v
  rw [LinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg, Complex.normSq_neg, Complex.normSq_neg]
  exact h

/-- The mean over the image of the circle under the permutation. -/
theorem ov_swap : ov (fun v => cub w c (swapMap v).1 (swapMap v).2) =
    3 / 4 * w + (1 / 2 * (c 2).re - 1 / 4 * (c 4).re + 3 / 2 * (c 6).re) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √2 / 2 := ⟨_, rfl⟩
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs, div_pow, h2]; norm_num
  have hr : √2 = 2 * s := by rw [hs]; ring
  have hd : ∀ x : ℝ, x / √2 = x * s := fun x => by
    rw [div_eq_iff (by positivity), hr]
    linear_combination -2 * x * hs2
  rw [ov_eq s hs]
  simp only [swapMap, LinearMap.coe_mk, AddHom.coe_mk, hd]
  simp only [hr, cub_real]
  have hs4 : s ^ 4 = 1 / 4 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs2]; norm_num
  ring_nf
  simp only [hs2, hs4]
  ring

/-- The mean over the image of the circle under the reflection. -/
theorem ov_refl : ov (fun v => cub w c (reflMap v).1 (reflMap v).2) =
    2 / 3 * w + (4 / 9 * (c 2).re + 4 / 21 * (c 3).re - 1 / 9 * (c 4).re - 4 / 9 * (c 5).re +
      4 / 3 * (c 6).re) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √2 / 2 := ⟨_, rfl⟩
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs, div_pow, h2]; norm_num
  rw [ov_eq s hs]
  simp only [reflMap, LinearMap.coe_mk, AddHom.coe_mk, cub_real]
  ring_nf
  simp only [hs2]
  ring

/-- The mean is odd. -/
theorem ov_neg (f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) : ov (fun v => cub w c ((-f) v).1 ((-f) v).2) =
    -ov (fun v => cub w c (f v).1 (f v).2) := by
  have h1 : ∀ z o : ℂ, cub w c (-z) (-o) = -cub w c z o := fun z o => by
    have := cub_smul (w := w) (c := c) (-1) z o
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_one_mul] at this
    rw [this]
    ring
  simp only [ov, LinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg, h1, Finset.sum_neg_distrib,
    neg_div]

end HarmonicCubicFour
