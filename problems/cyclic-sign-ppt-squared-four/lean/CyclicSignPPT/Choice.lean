import CyclicSignPPT.Real

/-! # The choice of the weights, and the entries of a composition -/

set_option autoImplicit false

namespace CyclicSignPPT

/-- **The choice of the weights.** -/
theorem exists_choice {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hpa : 2 * p ^ 2 ≤ 1 + a ^ 2) (hqb : 2 * q ^ 2 ≤ 1 + b ^ 2)
    (hE : 1 < 2 * (p * q) + a * b) :
    ∃ h t : ℝ, 0 < h ∧ 0 ≤ t ∧ t ≤ 1 ∧ a * b ≤ h ∧ 2 * h ≤ a + b + 2 * (p * q) ∧
      h * t ≤ a * q + p * b ∧ h ≤ (1 + 2 * (p * q) + a * b) / 2 ∧
      2 * (h * t) ≤ p + q + (a * q + p * b) ∧
      ∀ r X Y, Adm (2 * (p * q)) (a * b) (p + q) r X Y →
        max (X - t * (h + r)) 0 ^ 2 + max (Y - t * (h - r)) 0 ^ 2 ≤
            ((1 + 2 * (p * q) + a * b) / 2 - h) ^ 2 ∧
          max (X - t * (h + r)) 0 ^ 2 + max (Y - t * (h - r)) 0 ^ 2 ≤
            (p + q + (a * q + p * b) - 2 * (h * t)) ^ 2 := by
  have hEU := excess_le hp hq ha hb ha1 hb1 hpa hqb
  have hp1 : p ≤ 1 := by
    have := pow_le_one₀ ha ha1 (n := 2)
    exact (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have hq1 : q ≤ 1 := by
    have := pow_le_one₀ hb hb1 (n := 2)
    exact (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have hpq1 : p * q ≤ 1 := mul_le_one₀ hp1 hq hq1
  have hpq0 : 0 ≤ p * q := mul_nonneg hp hq
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have haq : 0 ≤ a * q := mul_nonneg ha hq
  have hpb : 0 ≤ p * b := mul_nonneg hp hb
  have haa : a * b ≤ a := mul_le_of_le_one_right ha hb1
  have hbb : a * b ≤ b := mul_le_of_le_one_left hb ha1
  have hab1 : a * b ≤ 1 := by linarith
  have haq' : a * q ≤ a := mul_le_of_le_one_right ha hq1
  have hpb' : p * b ≤ b := mul_le_of_le_one_left hb hp1
  have hS0 : 0 ≤ p + q := by linarith
  have hSρ : 2 * (2 * (p * q)) ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
  have hUρ : 2 * (2 * (p * q) * (a * b)) ≤ (a * q + p * b) ^ 2 := by
    nlinarith [sq_nonneg (a * q - p * b)]
  have hU : a * b * (p + q) ≤ a * q + p * b := by
    have e1 : a * b * p ≤ b * p := mul_le_mul_of_nonneg_right hbb hp
    have e2 : a * b * q ≤ a * q := mul_le_mul_of_nonneg_right haa hq
    linarith
  generalize hρd : 2 * (p * q) = ρ at *
  generalize hεd : a * b = ε at *
  generalize hSd : p + q = S at *
  generalize hUd : a * q + p * b = U at *
  by_cases hε : ε ≤ 1 / 2
  · have hS1 : 1 / 2 ≤ S := (abs_le_of_sq_le_sq' (by linarith) hS0).2
    by_cases hU2 : 1 / 2 ≤ U
    · refine ⟨1 / 2, 1, by norm_num, zero_le_one, le_rfl, hε, by linarith, by linarith,
        by linarith, by linarith, fun r X Y h => ?_⟩
      exact case_half hε hab0 hE (by linarith) hS0 hSρ hU2 h
    · push Not at hU2
      have hU0 : 0 ≤ U := by linarith
      have hεU : ε ≤ U := by
        have e1 : 1 / 2 * ε ≤ ρ * ε := mul_le_mul_of_nonneg_right (by linarith) hab0
        have e2 : U * U ≤ U * 1 := mul_le_mul_of_nonneg_left (by linarith) hU0
        linarith
      have hU0' : 0 < U := lt_of_le_of_ne hU0 fun h' => by
        rw [← h'] at hEU
        norm_num at hEU
        linarith
      have hSU : U ≤ S := by linarith
      refine ⟨U, 1, hU0', zero_le_one, le_rfl, hεU, by linarith, by linarith, by linarith,
        by linarith, fun r X Y h => ?_⟩
      exact (case_disc hε hab0 hE hEU hU0 hS0 hSρ hUρ hU2 h).2
  · push Not at hε
    by_cases hS : 1 ≤ S
    · have e0 : ε * 1 ≤ ε * S := mul_le_mul_of_nonneg_left hS hab0
      have e1 : ε ≤ U := by linarith
      refine ⟨ε, 1, by linarith, zero_le_one, le_rfl, le_rfl, by linarith, by linarith,
        by linarith, by linarith, fun r X Y h => ?_⟩
      exact case_large hε hab1 hE hS hSρ hU h
    · push Not at hS
      have e1 : 0 ≤ ε * S := mul_nonneg hab0 hS0
      refine ⟨ε, S / 2, by linarith, by linarith, by linarith, le_rfl, by linarith, by linarith,
        by linarith, by linarith, fun r X Y h => ?_⟩
      exact case_small (by linarith) hε hab1 hS hS0 hSρ hU h

/-! ### Products of two entries -/

/-- One of the two weights is small. -/
theorem bilin_small {x y x' y' u u' p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x')
    (hy' : 0 ≤ y') (hq : 0 ≤ q) (hxu : x ≤ u) (hyp : y ≤ p) (hxu' : x' ≤ u')
    (hyu' : y' ≤ 1 - u') (hxq : x' ≤ q) (hyq : y' ≤ q) (hu : u ≤ p) (hS : p + q ≤ 1) :
    x * x' + y * y' ≤ (p + q) * (u * u' + (1 - u) * (1 - u')) := by
  have hp : 0 ≤ p := hy.trans hyp
  have hu0 : 0 ≤ u := hx.trans hxu
  have hu0' : 0 ≤ u' := hx'.trans hxu'
  have hu1' : u' ≤ 1 := by linarith
  have hpq : 0 ≤ p * q := mul_nonneg hp hq
  -- the two corners
  have d1 : 0 ≤ (1 - (p + q)) * (p + q - 2 * (p * q)) := by
    refine mul_nonneg (by linarith) ?_
    have : p * q ≤ p := mul_le_of_le_one_right hp (by linarith)
    have : p * q ≤ q := mul_le_of_le_one_left hq (by linarith)
    linarith
  by_cases h1 : u' ≤ q
  · have e1 : x * x' ≤ u * u' := mul_le_mul hxu hxu' hx' hu0
    have e2 : y * y' ≤ p * q := mul_le_mul hyp hyq hy' hp
    have e3 : 0 ≤ (p - u) * ((p + q) * (1 - u') + (1 - (p + q)) * u') :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) hu0'))
    have e4 : 0 ≤ (q - u') * ((p + q) * (1 - p) + (1 - (p + q)) * p) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) hp))
    nlinarith
  · push Not at h1
    by_cases h2 : 1 - u' ≤ q
    · have e1 : x * x' ≤ u * q := mul_le_mul hxu hxq hx' hu0
      have e2 : y * y' ≤ p * (1 - u') := mul_le_mul hyp hyu' hy' hp
      have e3 : 0 ≤ u * (p - u) := mul_nonneg hu0 (by linarith)
      have e4 : 0 ≤ (1 - u') * (q - (1 - u')) := mul_nonneg (by linarith) (by linarith)
      have e5 : 0 ≤ u * (1 - u') * (1 - (p + q)) :=
        mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
      nlinarith [sq_nonneg (u - (1 - u'))]
    · push Not at h2
      have e1 : x * x' ≤ u * q := mul_le_mul hxu hxq hx' hu0
      have e2 : y * y' ≤ p * q := mul_le_mul hyp hyq hy' hp
      have e3 : u * q + p * q ≤ (p + q) * (u * q + (1 - u) * (1 - q)) := by
        have e4 : 0 ≤ (p - u) * ((p + q) * (1 - q) + (1 - (p + q)) * q) :=
          mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by linarith) hq))
        nlinarith
      have e5 : u * q + p * q ≤ (p + q) * (u * (1 - q) + (1 - u) * q) := by
        have e6 : 0 ≤ p * q * (1 - (p + q)) := mul_nonneg hpq (by linarith)
        rcases le_total 0 (p - 2 * q * (p + q)) with h3 | h3
        · nlinarith [mul_nonneg hu0 h3, sq_nonneg q]
        · nlinarith [mul_nonneg (by linarith : 0 ≤ p - u)
            (by linarith : 0 ≤ -(p - 2 * q * (p + q))), sq_nonneg (p - q)]
      rcases le_total 0 (2 * u - 1) with h3 | h3
      · nlinarith [mul_nonneg (mul_nonneg (add_nonneg hp hq) h3)
          (by linarith : 0 ≤ u' - q)]
      · nlinarith [mul_nonneg (mul_nonneg (add_nonneg hp hq)
          (by linarith : 0 ≤ -(2 * u - 1))) (by linarith : 0 ≤ 1 - q - u')]

/-- The products of two entries whose moduli are small. -/
theorem bilin_le {x y x' y' u u' p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x')
    (hy' : 0 ≤ y') (hxu : x ≤ u) (hyu : y ≤ 1 - u) (hxp : x ≤ p) (hyp : y ≤ p) (hxu' : x' ≤ u')
    (hyu' : y' ≤ 1 - u') (hxq : x' ≤ q) (hyq : y' ≤ q) (hS : p + q ≤ 1) :
    x * x' + y * y' ≤ (p + q) * (u * u' + (1 - u) * (1 - u')) := by
  have hp : 0 ≤ p := hx.trans hxp
  have hq : 0 ≤ q := hx'.trans hxq
  by_cases h1 : u ≤ p
  · exact bilin_small hx hy hx' hy' hq hxu hyp hxu' hyu' hxq hyq h1 hS
  by_cases h2 : 1 - u ≤ p
  · have := bilin_small hy hx hy' hx' hq hyu hxp hyu' (by linarith) hyq hxq h2 hS
    linarith
  by_cases h3 : u' ≤ q
  · have := bilin_small hx' hy' hx hy hp hxu' hyq hxu hyu hxp hyp h3 (by linarith)
    linarith
  by_cases h4 : 1 - u' ≤ q
  · have := bilin_small hy' hx' hy hx hp hyu' hxq hyu (by linarith) hyp hxp h4 (by linarith)
    linarith
  push Not at h1 h2 h3 h4
  have e1 : x * x' ≤ p * q := mul_le_mul hxp hxq hx' hp
  have e2 : y * y' ≤ p * q := mul_le_mul hyp hyq hy' hp
  have e3 : p + q - 2 * (p * q) ≤ u * u' + (1 - u) * (1 - u') := by
    nlinarith [mul_pos (by linarith : 0 < u - p) (by linarith : 0 < u' - q),
      mul_pos (by linarith : 0 < 1 - p - u) (by linarith : 0 < 1 - q - u'),
      mul_pos (by linarith : 0 < u - p) (by linarith : 0 < 1 - q - u'),
      mul_pos (by linarith : 0 < 1 - p - u) (by linarith : 0 < u' - q)]
  have e4 : (p + q) * (p + q - 2 * (p * q)) ≤ (p + q) * (u * u' + (1 - u) * (1 - u')) :=
    mul_le_mul_of_nonneg_left e3 (by linarith)
  nlinarith [sq_nonneg (p - q), mul_nonneg (mul_nonneg hp hq) (by linarith : 0 ≤ 1 - (p + q))]

/-- The entries `b₁`, `b₂` of a positive semidefinite circulant matrix with the diagonal one. -/
structure Circ (z : ℂ) (s p a : ℝ) : Prop where
  re : |z.re| ≤ (1 + s) / 2
  im : |z.im| ≤ (1 - s) / 2
  norm : ‖z‖ ≤ p
  abs : |s| ≤ a

theorem Circ.conj {z : ℂ} {s p a : ℝ} (h : Circ z s p a) :
    Circ ((starRingEnd ℂ) z) s p a := by
  refine ⟨?_, ?_, ?_, h.abs⟩
  · rw [Complex.conj_re]
    exact h.re
  · rw [Complex.conj_im, abs_neg]
    exact h.im
  · rw [Complex.norm_conj]
    exact h.norm

theorem Circ.sq_le {z : ℂ} {s p a : ℝ} (h : Circ z s p a) : 2 * ‖z‖ ^ 2 ≤ 1 + a ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h.re 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h.im 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h.abs 2
  rw [sq_abs] at h1 h2 h3
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith

theorem abs_add_mul (x y x' y' : ℝ) : |x * x' + y * y'| ≤ |x| * |x'| + |y| * |y'| := by
  rw [← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem abs_sub_mul (x y x' y' : ℝ) : |x * x' - y * y'| ≤ |x| * |x'| + |y| * |y'| := by
  rw [← abs_mul, ← abs_mul]
  exact abs_sub _ _

/-- The real and the imaginary part of a product. -/
theorem Circ.mul {z z' : ℂ} {s s' p q a b : ℝ} (h : Circ z s p a) (h' : Circ z' s' q b) :
    |(z * z').re| ≤ (1 + s * s') / 2 ∧ |(z * z').im| ≤ (1 - s * s') / 2 ∧
      (p + q ≤ 1 → |(z * z').re| ≤ (p + q) * ((1 + s * s') / 2) ∧
        |(z * z').im| ≤ (p + q) * ((1 - s * s') / 2)) := by
  have n1 := abs_nonneg z.re
  have n2 := abs_nonneg z.im
  have n3 := abs_nonneg z'.re
  have n4 := abs_nonneg z'.im
  have h1 := (Complex.abs_re_le_norm z).trans h.norm
  have h2 := (Complex.abs_im_le_norm z).trans h.norm
  have h3 := (Complex.abs_re_le_norm z').trans h'.norm
  have h4 := (Complex.abs_im_le_norm z').trans h'.norm
  have e1 : |(z * z').re| ≤ |z.re| * |z'.re| + |z.im| * |z'.im| := by
    rw [Complex.mul_re]
    exact abs_sub_mul _ _ _ _
  have e2 : |(z * z').im| ≤ |z.re| * |z'.im| + |z.im| * |z'.re| := by
    rw [Complex.mul_im]
    exact abs_add_mul _ _ _ _
  have m1 := mul_le_mul h.re h'.re n3 (n1.trans h.re)
  have m2 := mul_le_mul h.im h'.im n4 (n2.trans h.im)
  have m3 := mul_le_mul h.re h'.im n4 (n1.trans h.re)
  have m4 := mul_le_mul h.im h'.re n3 (n2.trans h.im)
  have r1 := h.re
  have r2 := h.im
  have r3 := h'.re
  have r4 := h'.im
  refine ⟨by nlinarith, by nlinarith, fun hS => ⟨?_, ?_⟩⟩
  · have := bilin_le n1 n2 n3 n4 r1 (by linarith) h1 h2 r3 (by linarith) h3 h4 hS
    refine (e1.trans this).trans (le_of_eq ?_)
    ring
  · have := bilin_le n1 n2 n4 n3 r1 (by linarith) h1 h2 r4 (by linarith) h4 h3 hS
    refine (e2.trans this).trans (le_of_eq ?_)
    ring

/-- **The entries of a composition.** -/
theorem adm_of_circ {z1 z1' z2 z2' : ℂ} {s1 s1' s2 s2' p q a b : ℝ} (h1 : Circ z1 s1 p a)
    (h1' : Circ z1' s1' q b) (h2 : Circ z2 s2 p a) (h2' : Circ z2' s2' q b) :
    Adm (2 * (p * q)) (a * b) (p + q) ((s1 * s1' + s2 * s2') / 2) |(z1 * z1' + z2 * z2').re|
      |(z1 * z1' + z2 * z2').im| := by
  obtain ⟨a1, a2, a3⟩ := h1.mul h1'
  obtain ⟨b1, b2, b3⟩ := h2.mul h2'
  have c1 : |(z1 * z1' + z2 * z2').re| ≤ |(z1 * z1').re| + |(z2 * z2').re| := by
    rw [Complex.add_re]
    exact abs_add_le _ _
  have c2 : |(z1 * z1' + z2 * z2').im| ≤ |(z1 * z1').im| + |(z2 * z2').im| := by
    rw [Complex.add_im]
    exact abs_add_le _ _
  have ha : 0 ≤ a := (abs_nonneg _).trans h1.abs
  have d1 : |s1 * s1'| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul h1.abs h1'.abs (abs_nonneg _) ha
  have d2 : |s2 * s2'| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul h2.abs h2'.abs (abs_nonneg _) ha
  have hp : 0 ≤ p := (norm_nonneg _).trans h1.norm
  have n1 : ‖z1 * z1'‖ ≤ p * q := by
    rw [norm_mul]
    exact mul_le_mul h1.norm h1'.norm (norm_nonneg _) hp
  have n2 : ‖z2 * z2'‖ ≤ p * q := by
    rw [norm_mul]
    exact mul_le_mul h2.norm h2'.norm (norm_nonneg _) hp
  obtain ⟨d1l, d1r⟩ := abs_le.1 d1
  obtain ⟨d2l, d2r⟩ := abs_le.1 d2
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, fun hS => ?_, fun hS => ?_⟩
  · have e1 : ‖z1 * z1' + z2 * z2'‖ ≤ 2 * (p * q) := (norm_add_le _ _).trans (by linarith)
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e2
    rw [sq_abs, sq_abs]
    linarith
  · have := (a3 hS).1
    have := (b3 hS).1
    linarith
  · have := (a3 hS).2
    have := (b3 hS).2
    linarith

end CyclicSignPPT
