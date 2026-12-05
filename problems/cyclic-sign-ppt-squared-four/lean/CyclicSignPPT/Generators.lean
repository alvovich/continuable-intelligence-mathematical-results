import CyclicSignPPT.Cone

/-! # The separable generators -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexConjugate

/-- The matrix of a triple with the symmetries of a hermitian circulant triple. -/
def mat8 (a0 a1 a2 a3 : ℝ) (b1 : ℂ) (b2 : ℝ) (c1 : ℂ) (c2 : ℝ) : BMat :=
  tri (four a0 a1 a2 a3) (four 0 b1 b2 (star b1)) (four 0 c1 c2 (star c1))

/-- The matrix of the triple is separable. -/
def SepT (a0 a1 a2 a3 : ℝ) (b1 : ℂ) (b2 : ℝ) (c1 : ℂ) (c2 : ℝ) : Prop :=
  Sep (mat8 a0 a1 a2 a3 b1 b2 c1 c2)

theorem tri_add (a b c a' b' c' : ZMod 4 → ℂ) :
    tri a b c + tri a' b' c' = tri (a + a') (b + b') (c + c') := by
  ext x y
  simp only [tri, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
  split_ifs <;> simp

theorem tri_smul (t : ℂ) (a b c : ZMod 4 → ℂ) :
    t • tri a b c = tri (t • a) (t • b) (t • c) := by
  ext x y
  simp only [tri, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply]
  split_ifs <;> simp

theorem four_add (x0 x1 x2 x3 y0 y1 y2 y3 : ℂ) :
    four x0 x1 x2 x3 + four y0 y1 y2 y3 = four (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) :=
  funext (forall_four rfl rfl rfl rfl)

theorem four_smul (t x0 x1 x2 x3 : ℂ) :
    t • four x0 x1 x2 x3 = four (t * x0) (t * x1) (t * x2) (t * x3) :=
  funext (forall_four rfl rfl rfl rfl)

theorem SepT.add {a0 a1 a2 a3 b2 c2 a0' a1' a2' a3' b2' c2' : ℝ} {b1 c1 b1' c1' : ℂ}
    (h : SepT a0 a1 a2 a3 b1 b2 c1 c2) (h' : SepT a0' a1' a2' a3' b1' b2' c1' c2') :
    SepT (a0 + a0') (a1 + a1') (a2 + a2') (a3 + a3') (b1 + b1') (b2 + b2') (c1 + c1')
      (c2 + c2') := by
  have h1 := Sep.add h h'
  simp only [mat8, tri_add, four_add] at h1
  simpa only [SepT, mat8, Complex.ofReal_add, star_add, add_zero] using h1

theorem SepT.smul {a0 a1 a2 a3 b2 c2 : ℝ} {b1 c1 : ℂ} (h : SepT a0 a1 a2 a3 b1 b2 c1 c2)
    {t : ℝ} (ht : 0 ≤ t) :
    SepT (t * a0) (t * a1) (t * a2) (t * a3) (t * b1) (t * b2) (t * c1) (t * c2) := by
  have h1 := Sep.smul h ht
  simp only [mat8, tri_smul, four_smul] at h1
  simpa only [SepT, mat8, Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
    mul_zero] using h1

theorem SepT.cast {a0 a1 a2 a3 b2 c2 a0' a1' a2' a3' b2' c2' : ℝ} {b1 c1 b1' c1' : ℂ}
    (h : SepT a0 a1 a2 a3 b1 b2 c1 c2) (e0 : a0 = a0') (e1 : a1 = a1') (e2 : a2 = a2')
    (e3 : a3 = a3') (e4 : b1 = b1') (e5 : b2 = b2') (e6 : c1 = c1') (e7 : c2 = c2') :
    SepT a0' a1' a2' a3' b1' b2' c1' c2' := by
  subst e0 e1 e2 e3 e4 e5 e6 e7
  exact h

theorem sepT_of_twirl {a0 a1 a2 a3 b2 c2 : ℝ} {b1 c1 : ℂ} (v w : ZMod 4 → ℂ)
    (h0 : twA v w 0 = a0) (h1 : twA v w 1 = a1) (h2 : twA v w 2 = a2) (h3 : twA v w 3 = a3)
    (h4 : corr (fun i => v i * w i) 1 = b1) (h5 : corr (fun i => v i * w i) 2 = b2)
    (h6 : corr (fun i => v i * star (w i)) 1 = c1) (h7 : corr (fun i => v i * star (w i)) 2 = c2) :
    SepT a0 a1 a2 a3 b1 b2 c1 c2 := by
  have h := sep_twirl v w
  rwa [tri_congr (forall_four (P := fun m => twA v w m = four a0 a1 a2 a3 m) h0 h1 h2 h3)
    (forall_four (P := fun m => m ≠ 0 → corr (fun i => v i * w i) m = four 0 b1 b2 (star b1) m)
      (fun h => absurd rfl h) (fun _ => h4) (fun _ => h5) (fun _ => by rw [corr_three, h4]; rfl))
    (forall_four
      (P := fun m => m ≠ 0 → corr (fun i => v i * star (w i)) m = four 0 c1 c2 (star c1) m)
      (fun h => absurd rfl h) (fun _ => h6) (fun _ => h7)
      (fun _ => by rw [corr_three, h6]; rfl))] at h

theorem sqrt_star {a : ℝ} (ha : 0 ≤ a) :
    ((Real.sqrt a : ℝ) : ℂ) * star ((Real.sqrt a : ℝ) : ℂ) = a := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]

/-- Diagonal matrices. -/
theorem sepT_diag {a0 a1 a2 a3 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) :
    SepT a0 a1 a2 a3 0 0 0 0 := by
  refine sepT_of_twirl (four 1 0 0 0)
    (four (Real.sqrt a0 : ℝ) (Real.sqrt a1 : ℝ) (Real.sqrt a2 : ℝ) (Real.sqrt a3 : ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [twA_zero, four_zero, four_one, four_two, four_three, star_one, star_zero,
      mul_zero, zero_mul, one_mul, add_zero, sqrt_star h0]
  · simp only [twA_one, four_zero, four_one, four_two, four_three, star_one, star_zero,
      mul_zero, zero_mul, one_mul, add_zero, sqrt_star h1]
  · simp only [twA_two, four_zero, four_one, four_two, four_three, star_one, star_zero,
      mul_zero, zero_mul, one_mul, add_zero, sqrt_star h2]
  · simp only [twA_three, four_zero, four_one, four_two, four_three, star_one, star_zero,
      mul_zero, zero_mul, one_mul, add_zero, sqrt_star h3]
  all_goals simp [corr_one, corr_two]

/-! ### Complex numbers of modulus one -/

theorem mul_conj_of_norm {u : ℂ} (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- A complex number of modulus at most one is the mean of two numbers of modulus one. -/
theorem exists_mean {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ u u' : ℂ, ‖u‖ = 1 ∧ ‖u'‖ = 1 ∧ z = (u + u') / 2 := by
  obtain ⟨e, he, hze⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ z = ‖z‖ * e := by
    by_cases h : z = 0
    · exact ⟨1, norm_one, by rw [h, norm_zero, Complex.ofReal_zero, zero_mul]⟩
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
      refine ⟨z / ‖z‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self hn]
      · rw [mul_div_cancel₀]
        exact_mod_cast hn
  have hs : ∀ t : ℝ, t ^ 2 = 1 - ‖z‖ ^ 2 → ‖e * (‖z‖ + t * Complex.I)‖ = 1 := by
    intro t ht
    rw [norm_mul, he, one_mul, Complex.norm_add_mul_I, ht]
    norm_num
  have hsq : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg z])
  refine ⟨_, _, hs _ hsq, hs (-Real.sqrt (1 - ‖z‖ ^ 2)) (by rw [neg_sq, hsq]), ?_⟩
  push_cast
  linear_combination hze

/-- Two numbers of modulus one as products. -/
theorem exists_pair {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    ∃ P Q : ℂ, P * conj P = 1 ∧ Q * conj Q = 1 ∧ P * Q = u ∧ P * conj Q = u' := by
  obtain ⟨P, hP⟩ := IsAlgClosed.exists_pow_nat_eq (u * u') (n := 2) (by norm_num)
  have hn : ‖P‖ = 1 := by
    have h1 : ‖P‖ ^ 2 = 1 := by rw [← norm_pow, hP, norm_mul, hu, hu', one_mul]
    nlinarith [norm_nonneg P]
  have h1 := mul_conj_of_norm hn
  have h2 := mul_conj_of_norm hu
  refine ⟨P, u * conj P, h1, ?_, ?_, ?_⟩
  · rw [map_mul, Complex.conj_conj]
    linear_combination (conj P * P) * h2 + h1
  · linear_combination u * h1
  · rw [map_mul, Complex.conj_conj]
    linear_combination conj u * hP + u' * h2

/-! ### Two neighbouring basis vectors -/

theorem sepT_edge_unit {m a1 a3 : ℝ} (hm : 0 < m) (h1 : 0 ≤ a1) (h3 : 0 ≤ a3)
    (h : a1 * a3 = m ^ 2) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    SepT (2 * m) a1 0 a3 (m * u) 0 (m * u') 0 := by
  obtain ⟨P, Q, hP, hQ, hPQ, hPQ'⟩ := exists_pair hu hu'
  set x := Real.sqrt (a3 / m)
  set y := Real.sqrt m
  set z := Real.sqrt a1
  have hx : x * x = a3 / m := Real.mul_self_sqrt (div_nonneg h3 hm.le)
  have hy : y * y = m := Real.mul_self_sqrt hm.le
  have hz : z * z = a1 := Real.mul_self_sqrt h1
  have hxz : x * z = y := by
    rw [← Real.sqrt_mul (div_nonneg h3 hm.le)]
    congr 1
    field_simp
    linarith
  have hxy : x * x * (y * y) = a3 := by
    rw [hx, hy]
    field_simp
  have cy : (y : ℂ) * y = m := by exact_mod_cast hy
  have cz : (z : ℂ) * z = a1 := by exact_mod_cast hz
  have cxz : (x : ℂ) * z = y := by exact_mod_cast hxz
  have cxy : (x : ℂ) * x * (y * y) = a3 := by exact_mod_cast hxy
  refine sepT_of_twirl (four 1 (x * P) 0 0) (four y (z * Q) 0 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [twA_zero, twA_one, twA_two, twA_three, corr_one, corr_two, four_zero,
    four_one, four_two, four_three, star_mul', Complex.star_def, Complex.conj_ofReal, star_one,
    map_zero, map_mul, Complex.conj_conj, mul_zero, zero_mul, one_mul, mul_one, add_zero,
    zero_add, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · linear_combination (x ^ 2 * z ^ 2 * Q * conj Q) * hP + (x ^ 2 * z ^ 2 : ℂ) * hQ +
      (x * z + y : ℂ) * cxz + 2 * cy
  · linear_combination (z ^ 2 : ℂ) * hQ + cz
  · linear_combination (x ^ 2 * y ^ 2 : ℂ) * hP + cxy
  · linear_combination (y * P * Q) * cxz + (P * Q) * cy + (m : ℂ) * hPQ
  · linear_combination (y * P * conj Q) * cxz + (P * conj Q) * cy + (m : ℂ) * hPQ'

/-- The edge of the cycle with the phases in a disc. -/
theorem sepT_edge {m a0 a1 a2 a3 : ℝ} (hm : 0 ≤ m) (h0 : 2 * m ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h : m ^ 2 ≤ a1 * a3) {b c : ℂ} (hb : ‖b‖ ≤ m) (hc : ‖c‖ ≤ m) :
    SepT a0 a1 a2 a3 b 0 c 0 := by
  rcases hm.eq_or_lt with rfl | hm
  · have hb0 : b = 0 := norm_le_zero_iff.1 hb
    have hc0 : c = 0 := norm_le_zero_iff.1 hc
    rw [hb0, hc0]
    exact sepT_diag (by linarith) h1 h2 h3
  · have h3' : 0 < a3 := by
      refine lt_of_le_of_ne h3 fun h' => ?_
      rw [← h', mul_zero] at h
      nlinarith
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hle : ∀ d : ℂ, ‖d‖ ≤ m → ‖d / m‖ ≤ 1 := by
      intro d hd
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
      exact (div_le_one hm).2 hd
    obtain ⟨u, u', hu, hu', hbu⟩ := exists_mean (hle b hb)
    obtain ⟨v, v', hv, hv', hcv⟩ := exists_mean (hle c hc)
    have hprod : m ^ 2 / a3 * a3 = m ^ 2 := div_mul_cancel₀ _ h3'.ne'
    have hp : 0 ≤ m ^ 2 / a3 := by positivity
    have hle1 : m ^ 2 / a3 ≤ a1 := by
      rw [div_le_iff₀ h3']
      exact h
    have q : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have s := ((((sepT_edge_unit hm hp h3 hprod hu hv).smul q).add
      ((sepT_edge_unit hm hp h3 hprod hu hv').smul q)).add
      (((sepT_edge_unit hm hp h3 hprod hu' hv).smul q).add
      ((sepT_edge_unit hm hp h3 hprod hu' hv').smul q))).add
      (sepT_diag (a0 := a0 - 2 * m) (a1 := a1 - m ^ 2 / a3) (a2 := a2) (a3 := 0) (by linarith)
        (by linarith) h2 le_rfl)
    refine s.cast (by ring) (by ring) (by ring) (by ring) ?_ (by ring) ?_ (by ring)
    · rw [div_eq_iff hm'] at hbu
      rw [hbu]
      push_cast
      ring
    · rw [div_eq_iff hm'] at hcv
      rw [hcv]
      push_cast
      ring

/-! ### Two opposite basis vectors -/

theorem sepT_diameter_unit {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    SepT 1 0 1 0 0 s 0 s' := by
  have hn : ∀ t : ℝ, t = 1 ∨ t = -1 → ‖(t : ℂ)‖ = 1 := by
    rintro t (rfl | rfl) <;> simp
  obtain ⟨P, Q, hP, hQ, hPQ, hPQ'⟩ := exists_pair (hn s hs) (hn s' hs')
  have hc : conj P * conj Q = (s : ℂ) := by
    rw [← map_mul, hPQ, Complex.conj_ofReal]
  have hc' : conj P * Q = (s' : ℂ) := by
    have := congrArg conj hPQ'
    rwa [map_mul, Complex.conj_conj, Complex.conj_ofReal] at this
  have h : SepT 2 0 2 0 0 (2 * s) 0 (2 * s') := by
    refine sepT_of_twirl (four 1 0 P 0) (four 1 0 Q 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [twA_zero, twA_one, twA_two, twA_three, corr_one, corr_two, four_zero,
      four_one, four_two, four_three, star_mul', Complex.star_def, star_one, map_zero, map_one,
      Complex.conj_conj, mul_zero, zero_mul, one_mul, mul_one, add_zero,
      Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
    · linear_combination (Q * conj Q) * hP + hQ
    · linear_combination hP + hQ
    · linear_combination hPQ + hc
    · linear_combination hPQ' + hc'
  exact (h.smul (t := 1 / 2) (by norm_num)).cast (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring)

theorem sepT_diameter {m b c : ℝ} (hm : 0 ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    SepT m 0 m 0 0 b 0 c := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  rcases hm.eq_or_lt with rfl | hm
  · rw [le_antisymm hb2 (by linarith), le_antisymm hc2 (by linarith)]
    exact sepT_diag le_rfl le_rfl le_rfl le_rfl
  · have hw : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ x * y / (4 * m) := fun x y hx hy => by positivity
    have l := Or.inl (b := (1 : ℝ) = -1) (Eq.refl (1 : ℝ))
    have r := Or.inr (a := (-1 : ℝ) = 1) (Eq.refl (-1 : ℝ))
    have s := (((sepT_diameter_unit l l).smul (hw (m + b) (m + c) (by linarith) (by linarith))).add
      ((sepT_diameter_unit l r).smul (hw (m + b) (m - c) (by linarith) (by linarith)))).add
      (((sepT_diameter_unit r l).smul (hw (m - b) (m + c) (by linarith) (by linarith))).add
      ((sepT_diameter_unit r r).smul (hw (m - b) (m - c) (by linarith) (by linarith))))
    refine s.cast ?_ (by ring) ?_ (by ring) (by ring) ?_ (by ring) ?_
    all_goals
      field_simp
      ring

end CyclicSignPPT
