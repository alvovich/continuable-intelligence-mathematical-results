import HarmonicCubicFour.Iso4
import HarmonicCubicFour.Model

set_option autoImplicit false

/-!
# The circle of maximum points and the capture of a form by the Lawson orbit
-/

namespace HarmonicCubicFour

open MvPolynomial Real

/-- The coordinate of the first plane. -/
noncomputable def zc (x : Space 4) : ℂ := (√(3 / 2) : ℝ) * (x 0 + x 1 * Complex.I)

/-- The coordinate of the second plane. -/
noncomputable def oc (x : Space 4) : ℂ := (√3 : ℝ) * (x 2 + x 3 * Complex.I)

/-- The scale of the first plane. -/
noncomputable def sz : ℝ := √(3 / 2)

/-- The scale of the second plane. -/
noncomputable def so : ℝ := √3

/-- The cosine of `π / 4`. -/
noncomputable def hh : ℝ := √2 / 2

theorem sz_sq : sz ^ 2 = 3 / 2 := sq_sqrt (by norm_num)

theorem so_sq : so ^ 2 = 3 := sq_sqrt (by norm_num)

theorem hh_sq : hh ^ 2 = 1 / 2 := by
  rw [hh, div_pow, sq_sqrt (by norm_num)]
  norm_num

theorem sz_mul_so : sz * so = 3 * hh := by
  have h1 : 0 ≤ sz * so := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have h2 : 0 ≤ 3 * hh := by rw [hh]; positivity
  refine (pow_left_inj₀ h1 h2 two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, sz_sq, so_sq, hh_sq]
  norm_num

/-- The point of the Euclidean space with given coordinates in the two planes. -/
noncomputable def ptx (v : ℂ × ℂ) : Space 4 :=
  WithLp.toLp 2 ![2 / 3 * sz * v.1.re, 2 / 3 * sz * v.1.im, so / 3 * v.2.re, so / 3 * v.2.im]

theorem zc_re (x : Space 4) : (zc x).re = sz * x 0 := by simp [zc, sz]

theorem zc_im (x : Space 4) : (zc x).im = sz * x 1 := by simp [zc, sz]

theorem oc_re (x : Space 4) : (oc x).re = so * x 2 := by simp [oc, so]

theorem oc_im (x : Space 4) : (oc x).im = so * x 3 := by simp [oc, so]

theorem zc_ptx (v : ℂ × ℂ) : zc (ptx v) = v.1 := by
  apply Complex.ext
  · rw [zc_re]
    change sz * (2 / 3 * sz * v.1.re) = _
    linear_combination 2 / 3 * v.1.re * sz_sq
  · rw [zc_im]
    change sz * (2 / 3 * sz * v.1.im) = _
    linear_combination 2 / 3 * v.1.im * sz_sq

theorem oc_ptx (v : ℂ × ℂ) : oc (ptx v) = v.2 := by
  apply Complex.ext
  · rw [oc_re]
    change so * (so / 3 * v.2.re) = _
    linear_combination 1 / 3 * v.2.re * so_sq
  · rw [oc_im]
    change so * (so / 3 * v.2.im) = _
    linear_combination 1 / 3 * v.2.im * so_sq

theorem ptx_coords (x : Space 4) : ptx (zc x, oc x) = x := by
  ext i
  fin_cases i
  · change 2 / 3 * sz * (zc x).re = x 0
    rw [zc_re]
    linear_combination 2 / 3 * x 0 * sz_sq
  · change 2 / 3 * sz * (zc x).im = x 1
    rw [zc_im]
    linear_combination 2 / 3 * x 1 * sz_sq
  · change so / 3 * (oc x).re = x 2
    rw [oc_re]
    linear_combination 1 / 3 * x 2 * so_sq
  · change so / 3 * (oc x).im = x 3
    rw [oc_im]
    linear_combination 1 / 3 * x 3 * so_sq

/-- The norm in the coordinates of the planes. -/
theorem norm_ptx (v : ℂ × ℂ) :
    ‖ptx v‖ ^ 2 = (2 * Complex.normSq v.1 + Complex.normSq v.2) / 3 := by
  rw [norm_sq_four, Complex.normSq_apply, Complex.normSq_apply]
  change (2 / 3 * sz * v.1.re) ^ 2 + (2 / 3 * sz * v.1.im) ^ 2 + (so / 3 * v.2.re) ^ 2 +
    (so / 3 * v.2.im) ^ 2 = _
  linear_combination 4 / 9 * (v.1.re ^ 2 + v.1.im ^ 2) * sz_sq +
    1 / 9 * (v.2.re ^ 2 + v.2.im ^ 2) * so_sq

theorem pt_pow (j : ℕ) : pt j = ((⟨hh, hh⟩ : ℂ) ^ j, (⟨0, -1⟩ : ℂ) ^ j) := by
  have h1 : Complex.exp ((π / 4 : ℝ) * Complex.I) = ⟨hh, hh⟩ := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, cos_pi_div_four, hh]
    · rw [Complex.exp_ofReal_mul_I_im, sin_pi_div_four, hh]
  have h2 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = ⟨0, -1⟩ := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, cos_neg, cos_pi_div_two]
    · rw [Complex.exp_ofReal_mul_I_im, sin_neg, sin_pi_div_two]
  rw [pt, ← h1, ← h2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 2
  · push_cast; ring
  · push_cast; ring

theorem pow_succ_coords (a b c d : ℝ) (n : ℕ) (h : (⟨a, b⟩ : ℂ) ^ n = ⟨c, d⟩) :
    (⟨a, b⟩ : ℂ) ^ (n + 1) = ⟨c * a - d * b, c * b + d * a⟩ := by
  rw [pow_succ, h]
  apply Complex.ext <;> simp

/-- The mean over the eight points. -/
theorem ov_sum (F : ℂ × ℂ → ℝ) : ov F = (F (⟨1, 0⟩, ⟨1, 0⟩) + F (⟨hh, hh⟩, ⟨0, -1⟩) +
    F (⟨0, 1⟩, ⟨-1, 0⟩) + F (⟨-hh, hh⟩, ⟨0, 1⟩) + F (⟨-1, 0⟩, ⟨1, 0⟩) + F (⟨-hh, -hh⟩, ⟨0, -1⟩) +
    F (⟨0, -1⟩, ⟨-1, 0⟩) + F (⟨hh, -hh⟩, ⟨0, 1⟩)) / 8 := by
  have hq := hh_sq
  have hz : ∀ (n : ℕ) (a b c d : ℝ), (⟨hh, hh⟩ : ℂ) ^ n = ⟨a, b⟩ → a * hh - b * hh = c →
      a * hh + b * hh = d → (⟨hh, hh⟩ : ℂ) ^ (n + 1) = ⟨c, d⟩ := fun n a b c d h h1 h2 => by
    rw [pow_succ_coords _ _ _ _ _ h, h1, h2]
  have ho : ∀ (n : ℕ) (a b c d : ℝ), (⟨0, -1⟩ : ℂ) ^ n = ⟨a, b⟩ → b = c → -a = d →
      (⟨0, -1⟩ : ℂ) ^ (n + 1) = ⟨c, d⟩ := fun n a b c d h h1 h2 => by
    rw [pow_succ_coords _ _ _ _ _ h, ← h1, ← h2]
    congr 1 <;> ring
  have z0 : (⟨hh, hh⟩ : ℂ) ^ 0 = ⟨1, 0⟩ := rfl
  have z1 := hz 0 1 0 hh hh z0 (by ring) (by ring)
  have z2 := hz 1 hh hh 0 1 z1 (by ring) (by linear_combination 2 * hq)
  have z3 := hz 2 0 1 (-hh) hh z2 (by ring) (by ring)
  have z4 := hz 3 (-hh) hh (-1) 0 z3 (by linear_combination -2 * hq) (by ring)
  have z5 := hz 4 (-1) 0 (-hh) (-hh) z4 (by ring) (by ring)
  have z6 := hz 5 (-hh) (-hh) 0 (-1) z5 (by ring) (by linear_combination -2 * hq)
  have z7 := hz 6 0 (-1) hh (-hh) z6 (by ring) (by ring)
  have o0 : (⟨0, -1⟩ : ℂ) ^ 0 = ⟨1, 0⟩ := rfl
  have o1 := ho 0 1 0 0 (-1) o0 rfl (by ring)
  have o2 := ho 1 0 (-1) (-1) 0 o1 rfl (by ring)
  have o3 := ho 2 (-1) 0 0 1 o2 rfl (by ring)
  have o4 := ho 3 0 1 1 0 o3 rfl (by ring)
  have o5 := ho 4 1 0 0 (-1) o4 rfl (by ring)
  have o6 := ho 5 0 (-1) (-1) 0 o5 rfl (by ring)
  have o7 := ho 6 (-1) 0 0 1 o6 rfl (by ring)
  rw [ov]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pt_pow]
  rw [z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4, o5, o6, o7]

/-- The overlap of a form with the image of the circle under an isometry. -/
noncomputable def ovp (p : MvPolynomial (Fin 4) ℝ) (A : Space 4 ≃ₗᵢ[ℝ] Space 4) : ℝ :=
  ov fun v => val p (A (ptx v))

/-- The two frames of the capture. -/
theorem exists_frame (ε : ℝ) (hε : ε ^ 2 = 1) : ∃ A : Space 4 ≃ₗᵢ[ℝ] Space 4, ∀ v : ℂ × ℂ,
    A (ptx v) 0 = 2 / 3 * v.1.re + 1 / 3 * v.2.re ∧
      A (ptx v) 1 = ε * (2 / 3 * v.1.im + 1 / 3 * v.2.im) ∧
      A (ptx v) 2 = ε * (2 / 3 * hh * (v.1.re - v.2.re)) ∧
      A (ptx v) 3 = ε * (2 / 3 * hh * (v.1.im - v.2.im)) := by
  have hs := sz_sq
  have ht := so_sq
  have hm := sz_mul_so
  obtain ⟨A, hA⟩ := exists_iso (n := 4) (fun i k =>
      ![![2 / 3 * sz, 0, ε * (so / 3), 0], ![0, ε * (2 / 3 * sz), 0, ε * (so / 3)],
        ![so / 3, 0, -(ε * (2 / 3 * sz)), 0], ![0, ε * (so / 3), 0, -(ε * (2 / 3 * sz))]] i k)
    fun i j => by
      rw [Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, if_true, Fin.isValue,
          reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one]
      all_goals first
        | ring1
        | linear_combination 4 / 9 * hs + 1 / 9 * ε ^ 2 * ht + 1 / 3 * hε
        | linear_combination 4 / 9 * ε ^ 2 * hs + 1 / 9 * ε ^ 2 * ht + hε
        | linear_combination 4 / 9 * ε ^ 2 * hs + 1 / 9 * ht + 2 / 3 * hε
        | linear_combination (2 / 9 * sz * so) * hε
        | linear_combination -(2 / 9 * sz * so) * hε
  refine ⟨A, fun v => ?_⟩
  have h : ∀ k, A (ptx v) k = 2 / 3 * sz * v.1.re * _ + 2 / 3 * sz * v.1.im * _ +
      so / 3 * v.2.re * _ + so / 3 * v.2.im * _ := fun k =>
    (hA (ptx v) k).trans (Fin.sum_univ_four _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h]
    simp only [Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 4 / 9 * v.1.re * hs + 1 / 9 * v.2.re * ht
  · rw [h]
    simp only [Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 4 / 9 * ε * v.1.im * hs + 1 / 9 * ε * v.2.im * ht
  · rw [h]
    simp only [Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 / 9 * ε * (v.1.re - v.2.re) * hm
  · rw [h]
    simp only [Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 / 9 * ε * (v.1.im - v.2.im) * hm

/-- The capture: a form in the normal form at a maximum point has a large overlap. -/
theorem capture {a : Fin 20 → ℝ} (h0 : a 0 = 1) (h1 : a 1 = 0) (h2 : a 2 = 0) (h3 : a 3 = 0)
    (h5 : a 5 = 0) (h6 : a 6 = 0) (h8 : a 8 = 0) : ∃ A : Space 4 ≃ₗᵢ[ℝ] Space 4,
      (1 - a 4 - a 7 / 2 + a 9 / 2) / 9 ≤ ovp (quart a) A := by
  obtain ⟨A, hA⟩ := exists_frame 1 (by norm_num)
  obtain ⟨B, hB⟩ := exists_frame (-1) (by norm_num)
  have hq := hh_sq
  have hsum : ovp (quart a) A + ovp (quart a) B = 2 * ((1 - a 4 - a 7 / 2 + a 9 / 2) / 9) := by
    rw [ovp, ovp, ov_sum, ov_sum]
    simp only [val_quart, (hA _).1, (hA _).2.1, (hA _).2.2.1, (hA _).2.2.2, (hB _).1,
      (hB _).2.1, (hB _).2.2.1, (hB _).2.2.2, qv, h0, h1, h2, h3, h5, h6, h8]
    have q4 : hh ^ 4 = 1 / 4 := by rw [show hh ^ 4 = (hh ^ 2) ^ 2 by ring, hq]; norm_num
    ring_nf
    simp only [hq, q4]
    ring
  rcases le_total (ovp (quart a) B) (ovp (quart a) A) with h | h
  · exact ⟨A, by linarith⟩
  · exact ⟨B, by linarith⟩

/-- The bound of the overlap by the quadratic form. -/
theorem capture_ge {x y z : ℝ} (hs : x + y + z = -3) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : -3 ≤ x)
    (h4 : z ≤ 3 / 2) (hN : 21 / 2 ≤ x ^ 2 + y ^ 2 + z ^ 2) :
    1 / 2 ≤ (1 - x - y / 2 + z / 2) / 9 := by
  have k1 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1)
  have k2 : 0 ≤ (9 / 2 + x + y) * (z - y) := mul_nonneg (by linarith) (by linarith)
  have hz : z = -3 - x - y := by linarith
  subst hz
  nlinarith

end HarmonicCubicFour
