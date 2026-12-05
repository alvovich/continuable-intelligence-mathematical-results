import QubitMub.Two
import QubitMub.ThreeNumbers
import QubitMub.AlphaNumbers

/-!
# The numbers of three pivots

`g (a + b + c - 1) = 2 √2 + 3 - 1 / a - 1 / b - 1 / c`, weights `(1 - a) (g - 1 / a)`.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate

namespace QubitMub

/-- The bound of `p = |u_ij|^2` by the unitarity of a `3 × 3` matrix: `r`, `x`, `y`, `z` are the
moduli of the entries `(i, j)`, `(i, k)`, `(k, j)`, `(j, i)`, `c` that of `(k, k)`. -/
theorem third_bound_num {r x y z c Ki Kj : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hrow : Ki + r ^ 2 + x ^ 2 = 1) (hcol : r ^ 2 + Kj + y ^ 2 = 1)
    (hz : z ^ 2 = r ^ 2 + x ^ 2 + y ^ 2 - (1 - c ^ 2)) (hm : (r * c - x * y) ^ 2 ≤ z ^ 2) :
    r ^ 2 * (1 - (1 - c ^ 2) * √2 / 4) ≤
      1 - (Ki + Kj) / 2 - (1 - c ^ 2) / 2 + (1 - c ^ 2) * √2 / 8 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  generalize √2 = s at *
  have hu : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hS : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have h1 : (1 - c ^ 2) * (1 - r ^ 2) ≤ (x ^ 2 + y ^ 2) * (1 + r * c) := by
    have h2 : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hr hc)
    nlinarith [sq_nonneg (x * y)]
  have h4 : (1 - c ^ 2) * (1 - r) ≤ x ^ 2 + y ^ 2 := by
    have h5 : (x ^ 2 + y ^ 2) * (1 + r * c) ≤ (x ^ 2 + y ^ 2) * (1 + r) := by
      refine mul_le_mul_of_nonneg_left ?_ hS
      nlinarith
    have h6 : ((1 - c ^ 2) * (1 - r)) * (1 + r) ≤ (x ^ 2 + y ^ 2) * (1 + r) := by linarith
    exact le_of_mul_le_mul_right h6 (by linarith)
  have h7 : 2 * r ≤ s * (r ^ 2 + 1 / 2) := by
    have h8 : 0 ≤ s * (r - s / 2) ^ 2 := mul_nonneg hs0.le (sq_nonneg _)
    have e : s * (r - s / 2) ^ 2 = s * (r ^ 2 + 1 / 2) - 2 * r +
      (s * s - 2) * (s / 4 - r) := by ring
    rw [e, hs, sub_self, zero_mul, add_zero] at h8
    linarith
  have h9 := mul_le_mul_of_nonneg_left h7 hu
  nlinarith

section numbers

variable {a b c g p : ℝ}

theorem three_pivot_gamma (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < a + b + c - 1)
    (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c) :
    g = ((2 * √2 + 3) * a * b * c - b * c - a * c - a * b) / (a * b * c * (a + b + c - 1)) := by
  rw [eq_div_iff (by positivity)]
  have e : g * (a * b * c * (a + b + c - 1)) = a * b * c * (g * (a + b + c - 1)) := by ring
  rw [e, hg]
  field_simp

theorem three_pivot_weight (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < a + b + c - 1)
    (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c) :
    1 - (1 - a) * (g - 1 / a) =
      (a * b * c * (a + b + c - 1) - (1 - a) * ((2 * √2 + 3) * a * b * c - b * c - a * c - a * b -
        b * c * (a + b + c - 1))) / (a * b * c * (a + b + c - 1)) := by
  rw [three_pivot_gamma ha hb hc hL hg]
  have := hL.ne'
  field_simp

theorem three_pivot_weight' (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < a + b + c - 1)
    (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c) :
    1 - (1 - b) * (g - 1 / b) =
      (a * b * c * (a + b + c - 1) - (1 - b) * ((2 * √2 + 3) * a * b * c - b * c - a * c - a * b -
        a * c * (a + b + c - 1))) / (a * b * c * (a + b + c - 1)) := by
  rw [three_pivot_gamma ha hb hc hL hg]
  have := hL.ne'
  field_simp

/-- Three pivots: the weights are at most one. -/
theorem three_pivot_numerator {r : ℝ} (hr : r ≤ 6) (ha : 17 / 25 ≤ a)
    (hb : 17 / 25 ≤ b) (hc : 17 / 25 ≤ c) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    0 ≤ a * b * c * (a + b + c - 1) - (1 - a) * (r * a * b * c - b * c - a * c - a * b -
        b * c * (a + b + c - 1)) := by
  have hbc : 0 ≤ b * c := by nlinarith
  have h1 : a * b * c ≤ a * c := by
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ c by linarith)]
  have h2 : a * b * c ≤ a * b := by
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b by linarith)]
  have h3 : r * a * b * c - b * c - a * c - a * b ≤ b * c * ((r - 2) * a - 1) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - a by linarith)
  have h5 : (1 - a) * ((r - 2) * a - 1) ≤ a + b + c - 1 := by
    have : (1 - a) * ((r - 2) * a) ≤ (1 - a) * (4 * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 hbc
  nlinarith

theorem three_pivot_le (ha : 17 / 25 ≤ a) (hb : 17 / 25 ≤ b) (hc : 17 / 25 ≤ c) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c) :
    (1 - a) * (g - 1 / a) ≤ 1 := by
  have hs : √2 ≤ 141422 / 100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < √2 := by positivity
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hL : 0 < a + b + c - 1 := by linarith
  rw [← sub_nonneg, three_pivot_weight ha0 hb0 hc0 hL hg]
  exact div_nonneg (three_pivot_numerator (by linarith) ha hb hc ha1 hb1 hc1)
    (by positivity)

/-- Three pivots: the weights are nonnegative. -/
theorem three_pivot_ge (ha : √2 / 2 ≤ a) (hb : √2 / 2 ≤ b) (hc : √2 / 2 ≤ c) (hb1 : b ≤ 1)
    (hc1 : c ≤ 1) (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c) :
    1 ≤ g * a := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 7 / 5 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hL : 0 < a + b + c - 1 := by linarith
  refine le_of_mul_le_mul_right ?_ hL
  have e : g * a * (a + b + c - 1) = a * (2 * √2 + 2 - 1 / b - 1 / c) + (a - 1) := by
    have : g * a * (a + b + c - 1) = a * (g * (a + b + c - 1)) := by ring
    rw [this, hg]
    field_simp
    ring
  rw [e, one_mul]
  have hb2 : ∀ t : ℝ, √2 / 2 ≤ t → t ≤ 1 → 1 / t ≤ √2 + 1 - √2 * t := by
    intro t ht ht1
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ t - √2 / 2 by linarith) (show 0 ≤ 1 - t by linarith)]
  have h1 := hb2 b hb hb1
  have h2 := hb2 c hc hc1
  have h3 : √2 * (b + c) ≤ 2 * √2 + 2 - 1 / b - 1 / c := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
  have h5 := mul_le_mul_of_nonneg_right ha (show 0 ≤ √2 * (b + c) by positivity)
  nlinarith

/-- Three pivots: a cell of two of them, both at least `1 / √2`. -/
theorem three_pivot_cell (ha : √2 / 2 ≤ a) (hb : √2 / 2 ≤ b) (hc : 17 / 25 ≤ c) (hc1 : c ≤ 1)
    (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c)
    (hp : p * (1 - (1 - c ^ 2) * √2 / 4) ≤
      1 - (a ^ 2 + b ^ 2) / 2 - (1 - c ^ 2) / 2 + (1 - c ^ 2) * √2 / 8) :
    g ^ 2 * p ≤ (1 - (1 - a) * (g - 1 / a)) * (1 - (1 - b) * (g - 1 / b)) := by
  wlog hab : b ≤ a generalizing a b
  · have h := this hb ha (by rw [add_comm b a, hg]; ring) (by rw [add_comm (b ^ 2)]; exact hp)
      (le_of_not_ge hab)
    rw [mul_comm (1 - (1 - a) * (g - 1 / a))]
    exact h
  have h0 : 7 / 5 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have h2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hL : 0 < a + b + c - 1 := by linarith
  have h := three_pivot_poly (Real.mul_self_sqrt (by norm_num)) (by linarith) hb hab hc hc1
  rw [three_pivot_weight ha0 hb0 hc0 hL hg, three_pivot_weight' ha0 hb0 hc0 hL hg,
    three_pivot_gamma ha0 hb0 hc0 hL hg]
  generalize √2 = s at *
  have hlam : 0 < 1 - (1 - c ^ 2) * s / 4 := by nlinarith
  have hD : 0 < a * b * c * (a + b + c - 1) := by positivity
  rw [div_pow, div_mul_eq_mul_div, div_mul_div_comm, ← pow_two,
    div_le_div_iff_of_pos_right (by positivity)]
  refine le_of_mul_le_mul_right ?_ hlam
  have h3 := mul_le_mul_of_nonneg_left hp
    (sq_nonneg ((2 * s + 3) * a * b * c - b * c - a * c - a * b))
  rw [mul_assoc]
  exact h3.trans h

set_option maxHeartbeats 1600000 in
-- two cases, each with several products of polynomials
/-- Three pivots, one of them at most `1 / √2`: its cells. -/
theorem alpha_cell (ha : 343 / 500 ≤ a) (ha1 : a ≤ √2 / 2) (hb : √2 / 2 ≤ b) (hb1 : b ≤ 1)
    (hc : √2 / 2 ≤ c) (hc1 : c ≤ 1)
    (hg : g * (a + b + c - 1) = 2 * √2 + 3 - 1 / a - 1 / b - 1 / c) (hp0 : 0 ≤ p)
    (hpt : p ≤ 93 / 200) (hpb : p ≤ 1 - b ^ 2)
    (hp : p * (1 - (1 - c ^ 2) * √2 / 4) ≤
      1 - (a ^ 2 + b ^ 2) / 2 - (1 - c ^ 2) / 2 + (1 - c ^ 2) * √2 / 8) :
    g ^ 2 * p ≤ (1 - (1 - a) * (g - 1 / a)) * (1 - (1 - b) * (g - 1 / b)) := by
  have h0 : 141421 / 100000 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have h2 : √2 ≤ 141422 / 100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hb7 : 7 / 10 ≤ b := by linarith
  have hc7 : 7 / 10 ≤ c := by linarith
  have ha7 : a ≤ 70711 / 100000 := by linarith
  have hL : 0 < a + b + c - 1 := by linarith
  rcases le_total b (4 / 5) with hb8 | hb8
  · have h := alpha_poly ha ha7 hb7 hb8 hc7 hc1
    have hna := three_pivot_numerator (r := 145711 / 25000) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith) hb1 hc1 (a := a) (b := b) (c := c)
    have hnb := three_pivot_numerator (r := 145711 / 25000) (by norm_num)
      (by linarith) (by linarith) (by linarith) hb1 (by linarith) hc1 (a := b) (b := a) (c := c)
    rw [three_pivot_weight ha0 hb0 hc0 hL hg, three_pivot_weight' ha0 hb0 hc0 hL hg,
      three_pivot_gamma ha0 hb0 hc0 hL hg]
    generalize √2 = s at *
    have hD : 0 < a * b * c * (a + b + c - 1) := by positivity
    have habc : 0 < a * b * c := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_mul_div_comm, ← pow_two,
      div_le_div_iff_of_pos_right (by positivity)]
    have hu : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hu1 : 1 - c ^ 2 ≤ 1 := by nlinarith
    have hlam : 0 < 1 - (1 - c ^ 2) * 70711 / 200000 := by linarith
    -- the bound of `p` with a rational number
    have hp' : p * (1 - (1 - c ^ 2) * 70711 / 200000) ≤
        1 - (a ^ 2 + b ^ 2) / 2 - (1 - c ^ 2) / 2 + (1 - c ^ 2) * 70711 / 400000 := by
      have := mul_nonneg (mul_nonneg hu (show 0 ≤ 70711 / 200000 - s / 4 by linarith))
        (show 0 ≤ p + 1 / 2 by linarith)
      linarith
    have hpt' := mul_le_mul_of_nonneg_right hpt hlam.le
    obtain ⟨G, hG⟩ : ∃ G, G = (2 * s + 3) * a * b * c - b * c - a * c - a * b := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = 145711 / 25000 * a * b * c - b * c - a * c - a * b := ⟨_, rfl⟩
    have hGH : G ≤ H := by
      have : 0 ≤ (145711 / 25000 - (2 * s + 3)) * (a * b * c) :=
        mul_nonneg (by linarith) habc.le
      rw [hG, hH]
      linarith
    have hG0 : 0 ≤ G := by
      have k1 : b * c * (17 / 25) ≤ b * c * a :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k2 : a * c * (17 / 25) ≤ a * c * b :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k3 : a * b * (17 / 25) ≤ a * b * c :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k4 : 5 * (a * b * c) ≤ (2 * s + 3) * (a * b * c) :=
        mul_le_mul_of_nonneg_right (by linarith) habc.le
      rw [hG]
      linarith
    have e1 : 145711 / 25000 * b * a * c - a * c - b * c - b * a = H := by rw [hH]; ring
    have e2 : b * a * c * (b + a + c - 1) = a * b * c * (a + b + c - 1) := by ring
    have e3 : b + a + c - 1 = a + b + c - 1 := by ring
    rw [e1, e2, e3] at hnb
    rw [← hH] at hna h
    rw [← hG]
    have hNa : a * b * c * (a + b + c - 1) - (1 - a) * (H - b * c * (a + b + c - 1)) ≤
        a * b * c * (a + b + c - 1) - (1 - a) * (G - b * c * (a + b + c - 1)) := by
      have := mul_le_mul_of_nonneg_left hGH (show 0 ≤ 1 - a by linarith)
      linarith
    have hNb : a * b * c * (a + b + c - 1) - (1 - b) * (H - a * c * (a + b + c - 1)) ≤
        a * b * c * (a + b + c - 1) - (1 - b) * (G - a * c * (a + b + c - 1)) := by
      have := mul_le_mul_of_nonneg_left hGH (show 0 ≤ 1 - b by linarith)
      linarith
    refine le_trans ?_ (mul_le_mul hNa hNb hnb (hna.trans hNa))
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hGH 2) hp0).trans ?_
    refine le_of_mul_le_mul_right ?_ hlam
    have h3 : p * (1 - (1 - c ^ 2) * 70711 / 200000) ≤
        93 / 800 * (1 - (1 - c ^ 2) * 70711 / 200000) + 3 / 4 * (1 - (a ^ 2 + b ^ 2) / 2 -
          (1 - c ^ 2) / 2 + (1 - c ^ 2) * 70711 / 400000) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg H)
    rw [mul_assoc]
    exact h4.trans (sub_nonneg.1 h)
  · -- a coarse estimate
    have key : ∀ t : ℝ, 0 < t → 24248 / 10000 ≤ 147 / 100 * t + 1 / t := by
      intro t ht
      have : 147 / 100 * t + 1 / t - 24248 / 10000 =
        (147 / 100 * t ^ 2 - 24248 / 10000 * t + 1) / t := by field_simp; ring
      rw [← sub_nonneg, this]
      refine div_nonneg ?_ ht.le
      nlinarith [sq_nonneg (t - 8247 / 10000)]
    have hka : 24535 / 10000 ≤ 147 / 100 * a + 1 / a := by
      have : 147 / 100 * a + 1 / a - 24535 / 10000 =
        (147 / 100 * a ^ 2 - 24535 / 10000 * a + 1) / a := by field_simp; ring
      rw [← sub_nonneg, this]
      refine div_nonneg ?_ ha0.le
      nlinarith
    have hg1 : g ≤ 147 / 100 := by
      refine le_of_mul_le_mul_right ?_ hL
      rw [hg]
      have := key b hb0
      have := key c hc0
      linarith
    have hg0 : 0 ≤ g := by
      have h3 : 1 / a ≤ 3 / 2 := by rw [div_le_iff₀ ha0]; linarith
      have h4 : 1 / b ≤ 3 / 2 := by rw [div_le_iff₀ hb0]; linarith
      have h5 : 1 / c ≤ 3 / 2 := by rw [div_le_iff₀ hc0]; linarith
      by_contra hn
      have := mul_neg_of_neg_of_pos (not_le.1 hn) hL
      linarith
    have hMa : 49 / 50 ≤ 1 - (1 - a) * (g - 1 / a) := by
      have h3 : 14142 / 10000 ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
      have h4 : (1 - a) * (g - 1 / a) ≤ (1 - a) * (6 / 100) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hMb : 19 / 20 ≤ 1 - (1 - b) * (g - 1 / b) := by
      have h4 : (1 - b) * (g - 1 / b) ≤ (1 - b) * (147 / 100 - 1 / b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h5 : (1 - b) * (147 / 100 - 1 / b) = 247 / 100 - (147 / 100 * b + 1 / b) := by
        field_simp
        ring
      have := key b hb0
      linarith
    have hp9 : p ≤ 9 / 25 := by nlinarith
    calc g ^ 2 * p ≤ (147 / 100) ^ 2 * (9 / 25) :=
          mul_le_mul (pow_le_pow_left₀ hg0 hg1 2) hp9 hp0 (by norm_num)
      _ ≤ 49 / 50 * (19 / 20) := by norm_num
      _ ≤ _ := mul_le_mul hMa hMb (by norm_num) (by linarith)

end numbers

end QubitMub
