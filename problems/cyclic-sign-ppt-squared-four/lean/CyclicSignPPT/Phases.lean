import CyclicSignPPT.Generators

/-! # The generators with constant phases -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexConjugate

theorem exists_modulus {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ x : ℝ, 0 ≤ x ∧
    2 * x = t * (1 + x ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith)
  set s := Real.sqrt (1 - t ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨t / (1 + s), by positivity, ?_⟩
  have hne : 1 + s ≠ 0 := by positivity
  field_simp
  nlinarith

theorem conj_phase {u : ℂ} {D : ℝ} (hu : ‖u‖ = 1) (h : u * u = D) (hD : D * D = 1) :
    conj u = D * u := by
  have h1 := mul_conj_of_norm hu
  have h2 : (D : ℂ) * D = 1 := by exact_mod_cast hD
  linear_combination (-(conj u)) * h2 - D * conj u * h + D * u * h1

theorem corr_phase_one (x : ℝ) {u : ℂ} {D : ℝ} (hu : conj u = D * u) (hD : D * D = 1) :
    corr (four 1 (x * u) D (x * (D * u))) 1 = 4 * x * u := by
  have h2 : (D : ℂ) * D = 1 := by exact_mod_cast hD
  simp only [corr_one, four_zero, four_one, four_two, four_three, star_mul', Complex.star_def,
    Complex.conj_ofReal, star_one, hu]
  linear_combination (3 * x * u : ℂ) * h2

theorem corr_phase_two (x : ℝ) {u : ℂ} {D : ℝ} (hu : conj u = D * u) (h : u * u = D)
    (hD : D * D = 1) :
    corr (four 1 (x * u) D (x * (D * u))) 2 = ((2 * (1 + x ^ 2) * D : ℝ) : ℂ) := by
  have h2 : (D : ℂ) * D = 1 := by exact_mod_cast hD
  simp only [corr_two, four_zero, four_one, four_two, four_three, star_mul', Complex.star_def,
    Complex.conj_ofReal, star_one, hu]
  push_cast
  linear_combination (2 * x ^ 2 * D * D : ℂ) * h + (2 * x ^ 2 * D : ℂ) * h2

theorem sepT_phase_unit {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {u u' : ℂ} {D D' : ℝ} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) (h : u * u = D) (h' : u' * u' = D') (hD : D * D = 1) (hD' : D' * D' = 1) :
    SepT 1 t 1 t (t * u) D (t * u') D' := by
  obtain ⟨x, hx0, hx⟩ := exists_modulus h0 h1
  obtain ⟨P, Q, hP, hQ, hPQ, hPQ'⟩ := exists_pair hu hu'
  have hy : ((Real.sqrt x : ℝ) : ℂ) * (Real.sqrt x : ℝ) = x := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx0]
  set y : ℂ := ((Real.sqrt x : ℝ) : ℂ) with hydef
  have hyc : conj y = y := Complex.conj_ofReal _
  set v := four 1 (y * P) (P * P) (y * (P * P * P)) with hv
  set w := four 1 (y * Q) (Q * Q) (y * (Q * Q * Q)) with hw
  have hvv : ∀ i, v i * star (v i) = four 1 x 1 x i := by
    refine forall_four ?_ ?_ ?_ ?_ <;>
      simp only [hv, four_zero, four_one, four_two, four_three, Complex.star_def, map_mul, map_one,
        hyc]
    · ring
    · linear_combination (y * y) * hP + hy
    · linear_combination (P * conj P + 1) * hP
    · linear_combination (y * y) * ((P * conj P) ^ 2 + P * conj P + 1) * hP + hy
  have hww : ∀ i, w i * star (w i) = four 1 x 1 x i := by
    refine forall_four ?_ ?_ ?_ ?_ <;>
      simp only [hw, four_zero, four_one, four_two, four_three, Complex.star_def, map_mul, map_one,
        hyc]
    · ring
    · linear_combination (y * y) * hQ + hy
    · linear_combination (Q * conj Q + 1) * hQ
    · linear_combination (y * y) * ((Q * conj Q) ^ 2 + Q * conj Q + 1) * hQ + hy
  have hvw : (fun i => v i * w i) = four 1 (x * u) D (x * (D * u)) := by
    refine funext (forall_four ?_ ?_ ?_ ?_) <;>
      simp only [hv, hw, four_zero, four_one, four_two, four_three]
    · ring
    · linear_combination (P * Q) * hy + x * hPQ
    · linear_combination (P * Q + u) * hPQ + h
    · linear_combination (P * Q) ^ 3 * hy + x * ((P * Q) ^ 2 + P * Q * u + u ^ 2) * hPQ +
        x * u * h
  have hvw' : (fun i => v i * star (w i)) = four 1 (x * u') D' (x * (D' * u')) := by
    refine funext (forall_four ?_ ?_ ?_ ?_) <;>
      simp only [hv, hw, four_zero, four_one, four_two, four_three, Complex.star_def, map_mul,
        map_one, hyc]
    · ring
    · linear_combination (P * conj Q) * hy + x * hPQ'
    · linear_combination (P * conj Q + u') * hPQ' + h'
    · linear_combination (P * conj Q) ^ 3 * hy +
        x * ((P * conj Q) ^ 2 + P * conj Q * u' + u' ^ 2) * hPQ' + x * u' * h'
  have hcu := conj_phase hu h hD
  have hcu' := conj_phase hu' h' hD'
  have s : SepT (2 * (1 + x ^ 2)) (4 * x) (2 * (1 + x ^ 2)) (4 * x) (4 * x * u)
      (2 * (1 + x ^ 2) * D) (4 * x * u') (2 * (1 + x ^ 2) * D') := by
    refine sepT_of_twirl v w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [twA_zero, hvv, hww, four_zero, four_one, four_two, four_three]
      push_cast
      ring
    · simp only [twA_one, hvv, hww, four_zero, four_one, four_two, four_three]
      push_cast
      ring
    · simp only [twA_two, hvv, hww, four_zero, four_one, four_two, four_three]
      push_cast
      ring
    · simp only [twA_three, hvv, hww, four_zero, four_one, four_two, four_three]
      push_cast
      ring
    · rw [hvw, corr_phase_one x hcu hD]
    · rw [hvw, corr_phase_two x hcu h hD]
    · rw [hvw', corr_phase_one x hcu' hD']
    · rw [hvw', corr_phase_two x hcu' h' hD']
  have hpos : 0 < 2 * (1 + x ^ 2) := by positivity
  have ht : 1 / (2 * (1 + x ^ 2)) * (4 * x) = t := by
    field_simp
    linarith
  have ht' : ((1 / (2 * (1 + x ^ 2)) : ℝ) : ℂ) * (4 * x) = t := by exact_mod_cast ht
  have hone : 1 / (2 * (1 + x ^ 2)) * (2 * (1 + x ^ 2)) = 1 := one_div_mul_cancel hpos.ne'
  refine (s.smul (one_div_nonneg.2 hpos.le)).cast hone ht hone ht ?_ ?_ ?_ ?_
  · rw [← mul_assoc, ht']
  · rw [← mul_assoc, hone, one_mul]
  · rw [← mul_assoc, ht']
  · rw [← mul_assoc, hone, one_mul]

/-- The mixture over the phases of the second vector. -/
theorem mix_b {t h r : ℝ} {z c1 : ℂ} {c2 : ℝ}
    (H : ∀ (u : ℂ) (D : ℝ), ‖u‖ = 1 → u * u = D → D * D = 1 → SepT 1 t 1 t (t * u) D c1 c2)
    (hre : |z.re| ≤ h + r) (him : |z.im| ≤ h - r) :
    SepT (2 * h) (2 * h * t) (2 * h) (2 * h * t) (t * z) (2 * r) (2 * h * c1) (2 * h * c2) := by
  obtain ⟨x1, x2⟩ := abs_le.1 hre
  obtain ⟨y1, y2⟩ := abs_le.1 him
  have hI : Complex.I * Complex.I = ((-1 : ℝ) : ℂ) := by simp
  have hI' : -Complex.I * -Complex.I = ((-1 : ℝ) : ℂ) := by simp
  have s := (((H 1 1 (by simp) (by simp) (by simp)).smul
    (t := (h + r + z.re) / 2) (by linarith)).add
    ((H (-1) 1 (by simp) (by simp) (by simp)).smul (t := (h + r - z.re) / 2) (by linarith))).add
    (((H Complex.I (-1) (by simp) hI (by simp)).smul
      (t := (h - r + z.im) / 2) (by linarith)).add
    ((H (-Complex.I) (-1) (by simp) hI' (by simp)).smul
      (t := (h - r - z.im) / 2) (by linarith)))
  refine s.cast (by ring) (by ring) (by ring) (by ring) ?_ (by ring) ?_ (by ring)
  · push_cast
    linear_combination (t : ℂ) * Complex.re_add_im z
  · push_cast
    ring

/-- The mixture over the phases of both vectors. -/
theorem sepT_phase {t h r r' : ℝ} {z z' : ℂ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hh : 0 < h)
    (hre : |z.re| ≤ h + r) (him : |z.im| ≤ h - r) (hre' : |z'.re| ≤ h + r')
    (him' : |z'.im| ≤ h - r') :
    SepT (2 * h) (2 * h * t) (2 * h) (2 * h * t) (t * z) (2 * r) (t * z') (2 * r') := by
  have H : ∀ (u : ℂ) (D : ℝ), ‖u‖ = 1 → u * u = D → D * D = 1 →
      SepT (2 * h) (2 * h * t) (2 * h) (2 * h * t) (t * z) (2 * r) (2 * h * (t * u)) (2 * h * D) :=
    fun u D hu hD hD' => mix_b (fun u' D' hu' hE hE' =>
      sepT_phase_unit h0 h1 hu' hu hE hD hE' hD') hre him
  obtain ⟨x1, x2⟩ := abs_le.1 hre'
  obtain ⟨y1, y2⟩ := abs_le.1 him'
  have hI : Complex.I * Complex.I = ((-1 : ℝ) : ℂ) := by simp
  have hI' : -Complex.I * -Complex.I = ((-1 : ℝ) : ℂ) := by simp
  have hw : ∀ x : ℝ, 0 ≤ x → 0 ≤ x / (4 * h) := fun x hx => by positivity
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have s := (((H 1 1 (by simp) (by simp) (by simp)).smul
    (hw (h + r' + z'.re) (by linarith))).add
    ((H (-1) 1 (by simp) (by simp) (by simp)).smul (hw (h + r' - z'.re) (by linarith)))).add
    (((H Complex.I (-1) (by simp) hI (by simp)).smul (hw (h - r' + z'.im) (by linarith))).add
    ((H (-Complex.I) (-1) (by simp) hI' (by simp)).smul (hw (h - r' - z'.im) (by linarith))))
  refine s.cast ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · push_cast
    field_simp
    ring
  · field_simp
    ring
  · push_cast
    field_simp
    linear_combination (4 * t : ℂ) * Complex.re_add_im z'
  · field_simp
    ring

/-- A real number is moved to zero by a multiple of a number of an interval. -/
theorem exists_clamp (x : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∃ y : ℝ, |y| ≤ s ∧ |x - t * y| ≤ max (|x| - t * s) 0 := by
  by_cases h : |x| ≤ t * s
  · rcases ht.eq_or_lt with rfl | ht
    · rw [zero_mul] at h
      refine ⟨0, by simpa using hs, ?_⟩
      rw [mul_zero, sub_zero]
      exact h.trans (le_max_right _ _)
    · refine ⟨x / t, ?_, ?_⟩
      · rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
        linarith
      · rw [mul_div_cancel₀ _ ht.ne', sub_self, abs_zero]
        exact le_max_right _ _
  · push Not at h
    have hts : 0 ≤ t * s := mul_nonneg ht hs
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h ⊢
      refine ⟨s, (abs_of_nonneg hs).le, ?_⟩
      rw [abs_of_pos (by linarith)]
      exact le_max_left _ _
    · rw [abs_of_nonpos hx] at h ⊢
      refine ⟨-s, by rw [abs_neg, abs_of_nonneg hs], ?_⟩
      rw [abs_of_neg (by linarith)]
      exact (by linarith : -(x - t * -s) ≤ -x - t * s).trans (le_max_left _ _)

theorem exists_clamp_complex (z : ℂ) {t h r K : ℝ} (ht : 0 ≤ t) (h1 : 0 ≤ h + r) (h2 : 0 ≤ h - r)
    (hK : 0 ≤ K)
    (H : max (|z.re| - t * (h + r)) 0 ^ 2 + max (|z.im| - t * (h - r)) 0 ^ 2 ≤ K ^ 2) :
    ∃ y : ℂ, |y.re| ≤ h + r ∧ |y.im| ≤ h - r ∧ ‖z - t * y‖ ≤ K := by
  obtain ⟨x1, hx1, hx1'⟩ := exists_clamp z.re ht h1
  obtain ⟨x2, hx2, hx2'⟩ := exists_clamp z.im ht h2
  refine ⟨⟨x1, x2⟩, hx1, hx2, ?_⟩
  refine (abs_le_of_sq_le_sq' ?_ hK).2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have e1 := pow_le_pow_left₀ (abs_nonneg _) hx1' 2
  have e2 := pow_le_pow_left₀ (abs_nonneg _) hx2' 2
  rw [sq_abs] at e1 e2
  linarith

/-- **The reduction.** The part with constant phases and the edges. -/
theorem sepT_reduce {A0 A1 A2 A3 t h r r' K : ℝ} {b c : ℂ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hh : 0 < h)
    (hr : |r| ≤ h) (hr' : |r'| ≤ h) (hK : 0 ≤ K)
    (hb : max (|b.re| - t * (h + r)) 0 ^ 2 + max (|b.im| - t * (h - r)) 0 ^ 2 ≤ K ^ 2)
    (hc : max (|c.re| - t * (h + r')) 0 ^ 2 + max (|c.im| - t * (h - r')) 0 ^ 2 ≤ K ^ 2)
    (hA0 : 2 * h + 2 * K ≤ A0) (hA2 : 2 * h ≤ A2) (hA1 : 2 * h * t ≤ A1) (hA3 : 2 * h * t ≤ A3)
    (hA : K ^ 2 ≤ (A1 - 2 * h * t) * (A3 - 2 * h * t)) :
    SepT A0 A1 A2 A3 b (2 * r) c (2 * r') := by
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨s1, s2⟩ := abs_le.1 hr'
  obtain ⟨z, hz1, hz2, hz⟩ := exists_clamp_complex b h0 (by linarith) (by linarith) hK hb
  obtain ⟨z', hz1', hz2', hz'⟩ := exists_clamp_complex c h0 (by linarith) (by linarith) hK hc
  have s := (sepT_phase h0 h1 hh hz1 hz2 hz1' hz2').add
    (sepT_edge (a0 := A0 - 2 * h) (a1 := A1 - 2 * h * t) (a2 := A2 - 2 * h)
      (a3 := A3 - 2 * h * t) hK (by linarith) (by linarith) (by linarith) (by linarith) hA hz hz')
  exact s.cast (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- The reduction without the part with constant phases. -/
theorem sepT_small {A0 A1 A2 A3 m n r r' : ℝ} {b c : ℂ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h1 : 0 ≤ A1) (h3 : 0 ≤ A3) (hb : ‖b‖ ≤ m) (hc : ‖c‖ ≤ m) (hr : |r| ≤ n) (hr' : |r'| ≤ n)
    (hA0 : 2 * m + n ≤ A0) (hA2 : n ≤ A2) (hA : m ^ 2 ≤ A1 * A3) :
    SepT A0 A1 A2 A3 b r c r' := by
  have s := (sepT_diameter hn hr hr').add
    (sepT_edge (a0 := A0 - n) (a1 := A1) (a2 := A2 - n) (a3 := A3) hm (by linarith) h1
      (by linarith) h3 hA hb hc)
  exact s.cast (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

end CyclicSignPPT
