import CyclicSignPPT.Phases
import CyclicSignPPT.Choice

/-! # The composition of two triples -/

set_option autoImplicit false

namespace CyclicSignPPT

open scoped ComplexConjugate

/-- The inequalities for the first rows of a PPT map. -/
structure PptRow (a0 a1 a2 a3 : ℝ) (b1 : ℂ) (b2 : ℝ) (c1 : ℂ) (c2 : ℝ) : Prop where
  h0 : 0 ≤ a0
  h1 : 0 ≤ a1
  h3 : 0 ≤ a3
  bre : |b1.re| ≤ (a0 + b2) / 2
  bim : |b1.im| ≤ (a0 - b2) / 2
  cre : |c1.re| ≤ (a0 + c2) / 2
  cim : |c1.im| ≤ (a0 - c2) / 2
  b13 : ‖b1‖ ^ 2 ≤ a1 * a3
  c13 : ‖c1‖ ^ 2 ≤ a1 * a3
  b22 : |b2| ≤ a2
  c22 : |c2| ≤ a2

theorem PptRow.scale {a0 a1 a2 a3 b2 c2 : ℝ} {b1 c1 : ℂ} (h : PptRow a0 a1 a2 a3 b1 b2 c1 c2)
    {t : ℝ} (ht : 0 ≤ t) :
    PptRow (t * a0) (t * a1) (t * a2) (t * a3) (t * b1) (t * b2) (t * c1) (t * c2) := by
  have e : ∀ x y z : ℝ, |x| ≤ (y + z) / 2 → |t * x| ≤ (t * y + t * z) / 2 := by
    intro x y z hx
    rw [abs_mul, abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_left hx ht
    linarith
  have e' : ∀ x y z : ℝ, |x| ≤ (y - z) / 2 → |t * x| ≤ (t * y - t * z) / 2 := by
    intro x y z hx
    rw [abs_mul, abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_left hx ht
    linarith
  have e2 : ∀ d : ℂ, ‖d‖ ^ 2 ≤ a1 * a3 → ‖(t : ℂ) * d‖ ^ 2 ≤ t * a1 * (t * a3) := by
    intro d hd
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, mul_pow]
    have := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
    linarith
  have e3 : ∀ x : ℝ, |x| ≤ a2 → |t * x| ≤ t * a2 := by
    intro x hx
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hx ht
  refine ⟨mul_nonneg ht h.h0, mul_nonneg ht h.h1, mul_nonneg ht h.h3, ?_, ?_, ?_, ?_,
    e2 _ h.b13, e2 _ h.c13, e3 _ h.b22, e3 _ h.c22⟩
  · rw [Complex.re_ofReal_mul]
    exact e _ _ _ h.bre
  · rw [Complex.im_ofReal_mul]
    exact e' _ _ _ h.bim
  · rw [Complex.re_ofReal_mul]
    exact e _ _ _ h.cre
  · rw [Complex.im_ofReal_mul]
    exact e' _ _ _ h.cim

/-- A map with the first entry zero has only a diagonal part. -/
theorem PptRow.eq_zero {a1 a2 a3 b2 c2 : ℝ} {b1 c1 : ℂ} (h : PptRow 0 a1 a2 a3 b1 b2 c1 c2) :
    b1 = 0 ∧ b2 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have e : ∀ (z : ℂ) (s : ℝ), |z.re| ≤ (0 + s) / 2 → |z.im| ≤ (0 - s) / 2 → z = 0 ∧ s = 0 := by
    intro z s h1 h2
    have h3 := abs_nonneg z.re
    have h4 := abs_nonneg z.im
    have hs : s = 0 := by linarith
    rw [hs] at h1 h2
    refine ⟨Complex.ext (abs_nonpos_iff.1 (by linarith)) (abs_nonpos_iff.1 (by linarith)), hs⟩
  obtain ⟨x1, x2⟩ := e _ _ h.bre h.bim
  obtain ⟨y1, y2⟩ := e _ _ h.cre h.cim
  exact ⟨x1, x2, y1, y2⟩

/-- Two products with given bounds for the products of the factors. -/
theorem add_mul_ge {x y x' y' p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (h : p ^ 2 ≤ x * y) (h' : q ^ 2 ≤ x' * y') : 2 * (p * q) ≤ x * x' + y * y' := by
  have h1 : (2 * (p * q)) ^ 2 ≤ (x * x' + y * y') ^ 2 := by
    have := mul_le_mul h h' (sq_nonneg _) (mul_nonneg hx hy)
    nlinarith [sq_nonneg (x * x' - y * y')]
  exact (abs_le_of_sq_le_sq' h1 (add_nonneg (mul_nonneg hx hx') (mul_nonneg hy hy'))).2

/-- **The off-diagonal entries of the composition.** -/
theorem offdiag {x y x' y' p q a b k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : p ^ 2 ≤ x * y) (h' : q ^ 2 ≤ x' * y') (hk : 0 ≤ k) (hk2 : k ≤ 2 * (a * q + p * b)) :
    k ≤ x + b * y + (x' + a * y') ∧ k ≤ y + b * x + (y' + a * x') ∧
      (p + q + (a * q + p * b) - k) ^ 2 ≤
        (x + b * y + (x' + a * y') - k) * (y + b * x + (y' + a * x') - k) := by
  have hpb : 0 ≤ p * b := mul_nonneg hp hb
  have hqa : 0 ≤ q * a := mul_nonneg hq ha
  obtain ⟨k1, k2, hk1, hk2', hk1', hk2'', hkk⟩ : ∃ k1 k2 : ℝ, 0 ≤ k1 ∧ 0 ≤ k2 ∧
      k1 ≤ 2 * (p * b) ∧ k2 ≤ 2 * (q * a) ∧ k = k1 + k2 := by
    rcases le_total k (2 * (p * b)) with h1 | h1
    · exact ⟨k, 0, hk, le_rfl, h1, by linarith, by ring⟩
    · exact ⟨2 * (p * b), k - 2 * (p * b), by linarith, by linarith, le_rfl, by linarith,
        by ring⟩
  obtain ⟨u1, u2, u3, u4⟩ := piece hx hy hp hb hb1 h hk1 hk1'
  obtain ⟨v1, v2, v3, v4⟩ := piece hx' hy' hq ha ha1 h' hk2' hk2''
  have w := two_pieces (sub_nonneg.2 u1) (sub_nonneg.2 u2) (sub_nonneg.2 v1) (sub_nonneg.2 v2)
    u4 v4
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hkk]
  convert w using 1 <;> ring

/-- The composition of two normalized triples. -/
theorem core_one {a1 a2 a3 b2 c2 a1' a2' a3' b2' c2' : ℝ} {b1 c1 b1' c1' : ℂ}
    (h : PptRow 1 a1 a2 a3 b1 b2 c1 c2) (h' : PptRow 1 a1' a2' a3' b1' b2' c1' c2') :
    SepT (1 + a1' * a3 + a2' * a2 + a3' * a1) (a1 + a1' + a2' * a3 + a3' * a2)
      (a2 + a1' * a1 + a2' + a3' * a3) (a3 + a1' * a2 + a2' * a1 + a3')
      (b1 * b1' + conj c1 * c1') (b2 * b2' + c2 * c2') (c1 * b1' + conj b1 * c1')
      (c2 * b2' + b2 * c2') := by
  set p := max ‖b1‖ ‖c1‖
  set q := max ‖b1'‖ ‖c1'‖
  set a := max |b2| |c2|
  set b := max |b2'| |c2'|
  have hp : 0 ≤ p := (norm_nonneg _).trans (le_max_left _ _)
  have hq : 0 ≤ q := (norm_nonneg _).trans (le_max_left _ _)
  have ha : 0 ≤ a := (abs_nonneg _).trans (le_max_left _ _)
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have cb : Circ b1 b2 p a := ⟨h.bre, h.bim, le_max_left _ _, le_max_left _ _⟩
  have cc : Circ c1 c2 p a := ⟨h.cre, h.cim, le_max_right _ _, le_max_right _ _⟩
  have cb' : Circ b1' b2' q b := ⟨h'.bre, h'.bim, le_max_left _ _, le_max_left _ _⟩
  have cc' : Circ c1' c2' q b := ⟨h'.cre, h'.cim, le_max_right _ _, le_max_right _ _⟩
  have one : ∀ (z : ℂ) (s : ℝ), |z.re| ≤ (1 + s) / 2 → |z.im| ≤ (1 - s) / 2 → |s| ≤ 1 := by
    intro z s h1 h2
    have h3 := abs_nonneg z.re
    have h4 := abs_nonneg z.im
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ha1 : a ≤ 1 := max_le (one _ _ h.bre h.bim) (one _ _ h.cre h.cim)
  have hb1 : b ≤ 1 := max_le (one _ _ h'.bre h'.bim) (one _ _ h'.cre h'.cim)
  have hpa : 2 * p ^ 2 ≤ 1 + a ^ 2 := by
    rcases max_choice ‖b1‖ ‖c1‖ with e | e
    · change p = _ at e
      rw [e]
      exact cb.sq_le
    · change p = _ at e
      rw [e]
      exact cc.sq_le
  have hqb : 2 * q ^ 2 ≤ 1 + b ^ 2 := by
    rcases max_choice ‖b1'‖ ‖c1'‖ with e | e
    · change q = _ at e
      rw [e]
      exact cb'.sq_le
    · change q = _ at e
      rw [e]
      exact cc'.sq_le
  have hp13 : p ^ 2 ≤ a1 * a3 := by
    rcases max_choice ‖b1‖ ‖c1‖ with e | e
    · change p = _ at e
      rw [e]
      exact h.b13
    · change p = _ at e
      rw [e]
      exact h.c13
  have hq13 : q ^ 2 ≤ a1' * a3' := by
    rcases max_choice ‖b1'‖ ‖c1'‖ with e | e
    · change q = _ at e
      rw [e]
      exact h'.b13
    · change q = _ at e
      rw [e]
      exact h'.c13
  have ha2 : a ≤ a2 := max_le h.b22 h.c22
  have hb2 : b ≤ a2' := max_le h'.b22 h'.c22
  have adb := adm_of_circ cb cb' cc.conj cc'
  have adc := adm_of_circ cc cb' cb.conj cc'
  have hab : a * b ≤ a2 * a2' := mul_le_mul ha2 hb2 hb (ha.trans ha2)
  have haa : a * b ≤ a := mul_le_of_le_one_right ha hb1
  have hbb : a * b ≤ b := mul_le_of_le_one_left hb ha1
  have hA0 : 1 + 2 * (p * q) + a * b ≤ 1 + a1' * a3 + a2' * a2 + a3' * a1 := by
    have := add_mul_ge (q := q) h.h1 h.h3 h'.h3 h'.h1 hp13 (by linarith)
    linarith
  have hA2 : a + b + 2 * (p * q) ≤ a2 + a1' * a1 + a2' + a3' * a3 := by
    have := add_mul_ge h.h1 h.h3 h'.h1 h'.h3 hp13 hq13
    linarith
  have hA1 : a1 + b * a3 + (a1' + a * a3') ≤ a1 + a1' + a2' * a3 + a3' * a2 := by
    have e1 := mul_le_mul_of_nonneg_right hb2 h.h3
    have e2 := mul_le_mul_of_nonneg_right ha2 h'.h3
    linarith
  have hA3 : a3 + b * a1 + (a3' + a * a1') ≤ a3 + a1' * a2 + a2' * a1 + a3' := by
    have e1 := mul_le_mul_of_nonneg_right hb2 h.h1
    have e2 := mul_le_mul_of_nonneg_right ha2 h'.h1
    linarith
  have off := fun k hk hk2 =>
    offdiag (k := k) h.h1 h.h3 h'.h1 h'.h3 hp hq ha ha1 hb hb1 hp13 hq13 hk hk2
  have hpq0 : 0 ≤ p * q := mul_nonneg hp hq
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have haq : 0 ≤ a * q := mul_nonneg ha hq
  have hpb : 0 ≤ p * b := mul_nonneg hp hb
  by_cases hE : 1 < 2 * (p * q) + a * b
  · obtain ⟨w, t, hw, ht0, ht1, habw, hw2, hwt, hwK, hwt2, H⟩ :=
      exists_choice hp hq ha hb ha1 hb1 hpa hqb hE
    have hwt0 : 0 ≤ w * t := mul_nonneg hw.le ht0
    obtain ⟨o1, o2, o3⟩ := off (2 * (w * t)) (by linarith) (by linarith)
    obtain ⟨Hb1, Hb2⟩ := H _ _ _ adb
    obtain ⟨Hc1, Hc2⟩ := H _ _ _ adc
    have hassoc : 2 * w * t = 2 * (w * t) := by ring
    set K1 := (1 + 2 * (p * q) + a * b) / 2 - w
    set K2 := p + q + (a * q + p * b) - 2 * (w * t)
    have hK1 : 0 ≤ K1 := by
      change 0 ≤ (1 + 2 * (p * q) + a * b) / 2 - w
      linarith
    have hK2 : 0 ≤ K2 := by
      change 0 ≤ p + q + (a * q + p * b) - 2 * (w * t)
      linarith
    have hK : ∀ x : ℝ, x ≤ K1 ^ 2 → x ≤ K2 ^ 2 → x ≤ min K1 K2 ^ 2 := by
      intro x h1 h2
      rcases min_choice K1 K2 with e | e <;> rw [e] <;> assumption
    have hr : |(b2 * b2' + c2 * c2') / 2| ≤ w :=
      abs_le.2 ⟨by linarith [adb.le_r], by linarith [adb.r_le]⟩
    have hr' : |(c2 * b2' + b2 * c2') / 2| ≤ w :=
      abs_le.2 ⟨by linarith [adc.le_r], by linarith [adc.r_le]⟩
    have hmin := min_le_left K1 K2
    have hmin2 : min K1 K2 ^ 2 ≤ K2 ^ 2 :=
      pow_le_pow_left₀ (le_min hK1 hK2) (min_le_right _ _) 2
    have hK1' : 2 * w + 2 * K1 = 1 + 2 * (p * q) + a * b := by
      change 2 * w + 2 * ((1 + 2 * (p * q) + a * b) / 2 - w) = _
      ring
    have hprod : K2 ^ 2 ≤ (a1 + a1' + a2' * a3 + a3' * a2 - 2 * w * t) *
        (a3 + a1' * a2 + a2' * a1 + a3' - 2 * w * t) := by
      rw [hassoc]
      exact o3.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    have s := sepT_reduce ht0 ht1 hw hr hr' (le_min hK1 hK2) (hK _ Hb1 Hb2) (hK _ Hc1 Hc2)
      (A0 := 1 + a1' * a3 + a2' * a2 + a3' * a1) (A1 := a1 + a1' + a2' * a3 + a3' * a2)
      (A2 := a2 + a1' * a1 + a2' + a3' * a3) (A3 := a3 + a1' * a2 + a2' * a1 + a3')
      (by linarith) (by linarith) (by linarith) (by linarith) (hmin2.trans hprod)
    exact s.cast rfl rfl rfl rfl rfl (by ring) rfl (by ring)
  · push Not at hE
    obtain ⟨o1, o2, o3⟩ := off 0 le_rfl (by linarith)
    have norm_le : ∀ z z' d d' : ℂ, ‖z‖ ≤ p → ‖z'‖ ≤ q → ‖d‖ ≤ p → ‖d'‖ ≤ q →
        ‖z * z' + d * d'‖ ≤ 2 * (p * q) := by
      intro z z' d d' h1 h2 h3 h4
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have e1 := mul_le_mul h1 h2 (norm_nonneg _) hp
      have e2 := mul_le_mul h3 h4 (norm_nonneg _) hp
      linarith
    have hr : |b2 * b2' + c2 * c2'| ≤ 2 * (a * b) :=
      abs_le.2 ⟨by linarith [adb.le_r], by linarith [adb.r_le]⟩
    have hr' : |c2 * b2' + b2 * c2'| ≤ 2 * (a * b) :=
      abs_le.2 ⟨by linarith [adc.le_r], by linarith [adc.r_le]⟩
    have hS : (2 * (p * q)) ^ 2 ≤ (p + q + (a * q + p * b) - 0) ^ 2 := by
      have e1 : (2 * (p * q)) ^ 2 ≤ (p + q) ^ 2 := by
        nlinarith [sq_nonneg (p - q)]
      refine e1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hprod : (2 * (p * q)) ^ 2 ≤ (a1 + a1' + a2' * a3 + a3' * a2) *
        (a3 + a1' * a2 + a2' * a1 + a3') := by
      refine (hS.trans o3).trans ?_
      rw [sub_zero, sub_zero]
      exact mul_le_mul hA1 hA3 o2 (o1.trans hA1)
    exact sepT_small (by linarith) (by linarith) (o1.trans hA1) (o2.trans hA3)
      (norm_le _ _ _ _ cb.norm cb'.norm cc.conj.norm cc'.norm)
      (norm_le _ _ _ _ cc.norm cb'.norm cb.conj.norm cc'.norm) hr hr' (by linarith) (by linarith)
      hprod

/-- **The composition of two triples.** -/
theorem core {a0 a1 a2 a3 b2 c2 a0' a1' a2' a3' b2' c2' : ℝ} {b1 c1 b1' c1' : ℂ}
    (h : PptRow a0 a1 a2 a3 b1 b2 c1 c2) (h' : PptRow a0' a1' a2' a3' b1' b2' c1' c2') :
    SepT (a0' * a0 + a1' * a3 + a2' * a2 + a3' * a1) (a0' * a1 + a1' * a0 + a2' * a3 + a3' * a2)
      (a0' * a2 + a1' * a1 + a2' * a0 + a3' * a3) (a0' * a3 + a1' * a2 + a2' * a1 + a3' * a0)
      (b1 * b1' + conj c1 * c1') (b2 * b2' + c2 * c2') (c1 * b1' + conj b1 * c1')
      (c2 * b2' + b2 * c2') := by
  have p0 := h.h0
  have p1 := h.h1
  have p2 := (abs_nonneg _).trans h.b22
  have p3 := h.h3
  have q0 := h'.h0
  have q1 := h'.h1
  have q2 := (abs_nonneg _).trans h'.b22
  have q3 := h'.h3
  have hdiag : SepT (a0' * a0 + a1' * a3 + a2' * a2 + a3' * a1)
      (a0' * a1 + a1' * a0 + a2' * a3 + a3' * a2) (a0' * a2 + a1' * a1 + a2' * a0 + a3' * a3)
      (a0' * a3 + a1' * a2 + a2' * a1 + a3' * a0) 0 0 0 0 :=
    sepT_diag (by positivity) (by positivity) (by positivity) (by positivity)
  rcases p0.eq_or_lt with rfl | hpos
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h.eq_zero
    exact hdiag.cast rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  rcases q0.eq_or_lt with rfl | hpos'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h'.eq_zero
    exact hdiag.cast rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have n := h.scale (inv_nonneg.2 p0)
  have n' := h'.scale (inv_nonneg.2 q0)
  rw [inv_mul_cancel₀ hpos.ne'] at n
  rw [inv_mul_cancel₀ hpos'.ne'] at n'
  have s := (core_one n n').smul (mul_nonneg p0 q0)
  have hc : (a0 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc' : (a0' : ℂ) ≠ 0 := by exact_mod_cast hpos'.ne'
  refine s.cast ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · simp only [map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  · field_simp
  · simp only [map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  · field_simp

end CyclicSignPPT
