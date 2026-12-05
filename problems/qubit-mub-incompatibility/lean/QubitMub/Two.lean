import QubitMub.OnePivot

/-!
# The bilinear family with two pivots, every dimension
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

private theorem mixA1 {a b : ℝ} (ha : 147 / 200 ≤ a) (ha' : a ≤ 1) (hb : 7 / 10 ≤ b)
    (hb' : b ≤ 1) :
    (120711 / 25000 * a * b - a - b) ^ 2 * (1 - a ^ 2) ≤
      (a * b * (a + b) - (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) *
        (a * b * (a + b)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = a - 147 / 200 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = 1 - a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b - 7 / 10 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = 1 - b := ⟨_, rfl⟩
  have h1 : 0 ≤ x := by linarith
  have h2 : 0 ≤ x' := by linarith
  have h3 : 0 ≤ y := by linarith
  have h4 : 0 ≤ y' := by linarith
  have key : ((a * b * (a + b) -
      (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) * (a * b * (a + b)) -
      ((120711 / 25000 * a * b - a - b) ^ 2 * (1 - a ^ 2))) * 3994556006250000 =
      400000000000000000000 * (x ^ 4 * y ^ 4) + 1240000000000000000000 * (x ^ 4 * y ^ 3 *
        y' ^ 1) + 1437000000000000000000 * (x ^ 4 * y ^ 2 * y' ^ 2) + 737800000000000000000 *
        (x ^ 4 * y ^ 1 * y' ^ 3) + 141610000000000000000 * (x ^ 4 * y' ^ 4) +
        814088819819200000000 * (x ^ 3 * x' ^ 1 * y ^ 4) + 2463932477385280000000 * (x ^ 3 *
        x' ^ 1 * y ^ 3 * y' ^ 1) + 2821127530624368000000 * (x ^ 3 * x' ^ 1 * y ^ 2 * y' ^ 2) +
        1450476157189696000000 * (x ^ 3 * x' ^ 1 * y ^ 1 * y' ^ 3) + 282217634131408000000 *
        (x ^ 3 * x' ^ 1 * y' ^ 4) + 551090995927380000000 * (x ^ 2 * x' ^ 2 * y ^ 4) +
        1585014064513092000000 * (x ^ 2 * x' ^ 2 * y ^ 3 * y' ^ 1) + 1772811055482460200000 *
        (x ^ 2 * x' ^ 2 * y ^ 2 * y' ^ 2) + 921113023220564400000 * (x ^ 2 * x' ^ 2 * y ^ 1 *
        y' ^ 3) + 186441086323816200000 * (x ^ 2 * x' ^ 2 * y' ^ 4) + 136562207499766640000 *
        (x ^ 1 * x' ^ 3 * y ^ 4) + 339182344557656576000 * (x ^ 1 * x' ^ 3 * y ^ 3 * y' ^ 1) +
        354528080976198885600 * (x ^ 1 * x' ^ 3 * y ^ 2 * y' ^ 2) + 194549065725179103200 *
        (x ^ 1 * x' ^ 3 * y ^ 1 * y' ^ 3) + 45237171806870153600 * (x ^ 1 * x' ^ 3 * y' ^ 4) +
        8676196449777700100 * (x' ^ 4 * y ^ 4) + 7814963368457680340 * (x' ^ 4 * y ^ 3 *
        y' ^ 1) + 1539248973432783429 * (x' ^ 4 * y ^ 2 * y' ^ 2) + 4823627821887826238 *
        (x' ^ 4 * y ^ 1 * y' ^ 3) + 3018495767135023049 * (x' ^ 4 * y' ^ 4) := by
    subst x x' y y'
    ring
  have h0 : 0 ≤ ((a * b * (a + b) -
      (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) * (a * b * (a + b)) -
      ((120711 / 25000 * a * b - a - b) ^ 2 * (1 - a ^ 2))) * 3994556006250000 := by
    rw [key]
    positivity
  linarith

private theorem mixB1 {a b : ℝ} (ha : 7 / 10 ≤ a) (ha' : a ≤ 147 / 200) (hb : 7 / 10 ≤ b)
    (hb' : b ≤ 17 / 20) :
    (120711 / 25000 * a * b - a - b) ^ 2 * (93 / 200) ≤
      (a * b * (a + b) - (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) *
        (a * b * (a + b)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = a - 7 / 10 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = 147 / 200 - a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b - 7 / 10 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = 17 / 20 - b := ⟨_, rfl⟩
  have h1 : 0 ≤ x := by linarith
  have h2 : 0 ≤ x' := by linarith
  have h3 : 0 ≤ y := by linarith
  have h4 : 0 ≤ y' := by linarith
  have key : ((a * b * (a + b) -
      (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) * (a * b * (a + b)) -
      ((120711 / 25000 * a * b - a - b) ^ 2 * (93 / 200))) * 3038765625 =
      21849150516835344 * (x ^ 4 * y ^ 4) + 38741697711757284 * (x ^ 4 * y ^ 3 * y' ^ 1) +
        149799157178661252 * (x ^ 4 * y ^ 2 * y' ^ 2) + 229149494195814528 * (x ^ 4 * y ^ 1 *
        y' ^ 3) + 97731259212075216 * (x ^ 4 * y' ^ 4) + 196511645025351248 * (x ^ 3 * x' ^ 1 *
        y ^ 4) + 541228033559018228 * (x ^ 3 * x' ^ 1 * y ^ 3 * y' ^ 1) + 1096341872008694484 *
        (x ^ 3 * x' ^ 1 * y ^ 2 * y' ^ 2) + 1191682237723011776 * (x ^ 3 * x' ^ 1 * y ^ 1 *
        y' ^ 3) + 445939379247984272 * (x ^ 3 * x' ^ 1 * y' ^ 4) + 469675364766011814 * (x ^ 2
        * x' ^ 2 * y ^ 4) + 1430323663277187204 * (x ^ 2 * x' ^ 2 * y ^ 3 * y' ^ 1) +
        2441338666131959262 * (x ^ 2 * x' ^ 2 * y ^ 2 * y' ^ 2) + 2229925061758254168 * (x ^ 2
        * x' ^ 2 * y ^ 1 * y' ^ 3) + 757952319137470296 * (x ^ 2 * x' ^ 2 * y' ^ 4) +
        435949890931379760 * (x ^ 1 * x' ^ 3 * y ^ 4) + 1387465233960267360 * (x ^ 1 * x' ^ 3 *
        y ^ 3 * y' ^ 1) + 2186949232436428080 * (x ^ 1 * x' ^ 3 * y ^ 2 * y' ^ 2) +
        1797950282784573120 * (x ^ 1 * x' ^ 3 * y ^ 1 * y' ^ 3) + 568257268377032640 * (x ^ 1 *
        x' ^ 3 * y' ^ 4) + 140952858557653600 * (x' ^ 4 * y ^ 4) + 459684767849089600 * (x' ^ 4
        * y ^ 3 * y' ^ 1) + 692229489899128800 * (x' ^ 4 * y ^ 2 * y' ^ 2) + 530603149661603200
        * (x' ^ 4 * y ^ 1 * y' ^ 3) + 158523069053910400 * (x' ^ 4 * y' ^ 4) := by
    subst x x' y y'
    ring
  have h0 : 0 ≤ ((a * b * (a + b) -
      (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) * (a * b * (a + b)) -
      ((120711 / 25000 * a * b - a - b) ^ 2 * (93 / 200))) * 3038765625 := by
    rw [key]
    positivity
  linarith

private theorem mixB2 {a b : ℝ} (ha : 7 / 10 ≤ a) (ha' : a ≤ 147 / 200) (hb : 17 / 20 ≤ b)
    (hb' : b ≤ 1) :
    (120711 / 25000 * a * b - a - b) ^ 2 * (93 / 200) ≤
      (a * b * (a + b) - (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) *
        (a * b * (a + b)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = a - 7 / 10 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = 147 / 200 - a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b - 17 / 20 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = 1 - b := ⟨_, rfl⟩
  have h1 : 0 ≤ x := by linarith
  have h2 : 0 ≤ x' := by linarith
  have h3 : 0 ≤ y := by linarith
  have h4 : 0 ≤ y' := by linarith
  have key : ((a * b * (a + b) -
      (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) * (a * b * (a + b)) -
      ((120711 / 25000 * a * b - a - b) ^ 2 * (93 / 200))) * 3038765625 =
      278281726110398400 * (x ^ 4 * y ^ 4) + 604319578516474080 * (x ^ 4 * y ^ 3 * y' ^ 1) +
        441728583312165804 * (x ^ 4 * y ^ 2 * y' ^ 2) + 136051506422925468 * (x ^ 4 * y ^ 1 *
        y' ^ 3) + 21849150516835344 * (x ^ 4 * y' ^ 4) + 1262304443770212800 * (x ^ 3 * x' ^ 1
        * y ^ 4) + 2987321488414787360 * (x ^ 3 * x' ^ 1 * y ^ 3 * y' ^ 1) +
        2565253151263015068 * (x ^ 3 * x' ^ 1 * y ^ 2 * y' ^ 2) + 1030865126643791756 * (x ^ 3
        * x' ^ 1 * y ^ 1 * y' ^ 3) + 196511645025351248 * (x ^ 3 * x' ^ 1 * y' ^ 4) +
        2135673390187490400 * (x ^ 2 * x' ^ 2 * y ^ 4) + 5401157315955714480 * (x ^ 2 * x' ^ 2
        * y ^ 3 * y' ^ 1) + 5131605440853119574 * (x ^ 2 * x' ^ 2 * y ^ 2 * y' ^ 2) +
        2327079254850907308 * (x ^ 2 * x' ^ 2 * y ^ 1 * y' ^ 3) + 469675364766011814 * (x ^ 2 *
        x' ^ 2 * y' ^ 4) + 1595630015773536000 * (x ^ 1 * x' ^ 3 * y ^ 4) + 4250660349242083200
        * (x ^ 1 * x' ^ 3 * y ^ 3 * y' ^ 1) + 4324955211027938160 * (x ^ 1 * x' ^ 3 * y ^ 2 *
        y' ^ 2) + 2100133893490770720 * (x ^ 1 * x' ^ 3 * y ^ 1 * y' ^ 3) + 435949890931379760
        * (x ^ 1 * x' ^ 3 * y' ^ 4) + 444002323456960000 * (x' ^ 4 * y ^ 4) +
        1232589069590752000 * (x' ^ 4 * y ^ 3 * y' ^ 1) + 1316989488188277600 * (x' ^ 4 * y ^ 2
        * y' ^ 2) + 667938100612139200 * (x' ^ 4 * y ^ 1 * y' ^ 3) + 140952858557653600 *
        (x' ^ 4 * y' ^ 4) := by
    subst x x' y y'
    ring
  have h0 : 0 ≤ ((a * b * (a + b) -
      (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) * (a * b * (a + b)) -
      ((120711 / 25000 * a * b - a - b) ^ 2 * (93 / 200))) * 3038765625 := by
    rw [key]
    positivity
  linarith

/-- The polynomial inequality of two pivots (E1). -/
theorem two_pivot_poly {s a b : ℝ} (hs : s * s = 2) (hs0 : 0 ≤ s) (hb : s / 2 ≤ b) (hab : b ≤ a) :
    ((2 * s + 2) * a * b - a - b) ^ 2 * (1 - a ^ 2) ≤
      (a * b * (a + b) - (1 - a) * ((2 * s + 2) * a * b - a - b - b * (a + b))) *
      (a * b * (a + b) - (1 - b) * ((2 * s + 2) * a * b - a - b - a * (a + b))) := by
  have hs1 : 7 / 5 ≤ s := by nlinarith
  have hQ : 0 ≤ a ^ 3 * b + a ^ 3 * (1 / 2 - s / 2) - s * a ^ 2 * b + a ^ 2 * (1 - s / 2) +
      a * b ^ 2 * (s / 2 - 1 / 2) + a * b / 4 + b ^ 2 * (s / 2 - 3 / 4) := by
    obtain ⟨y, rfl⟩ : ∃ y, b = s / 2 + y := ⟨b - s / 2, by ring⟩
    obtain ⟨z, rfl⟩ : ∃ z, a = s / 2 + y + z := ⟨a - (s / 2 + y), by ring⟩
    have hy : 0 ≤ y := by linarith
    have hz : 0 ≤ z := by linarith
    have hc : 0 ≤ 3 * s / 8 - 1 / 2 := by linarith
    have h : 0 ≤ y ^ 4 + 3 * y ^ 3 * z + s * y ^ 3 + 3 * y ^ 2 * z ^ 2 +
        (3 * s / 2 + 1) * y ^ 2 * z + 1 / 2 * y ^ 2 + y * z ^ 3 + (s / 2 + 3 / 2) * y * z ^ 2 +
        3 / 4 * y * z + 1 / 2 * z ^ 3 +
        s / 4 * z ^ 2 + (3 * s / 8 - 1 / 2) * z := by positivity
    refine h.trans_eq ?_
    linear_combination (s ^ 2 / 16 + s * y / 4 + 3 * s * z / 8 + 3 * y * z / 4 + z ^ 2 / 2 +
      z / 4) * hs
  have hb0 : 0 ≤ b := by linarith
  have h : 0 ≤ b * (8 * s + 12) * (a + b) * (a ^ 3 * b + a ^ 3 * (1 / 2 - s / 2) - s * a ^ 2 * b +
      a ^ 2 * (1 - s / 2) + a * b ^ 2 * (s / 2 - 1 / 2) + a * b / 4 + b ^ 2 * (s / 2 - 3 / 4)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hb0 (by linarith)) (by linarith)) hQ
  rw [← sub_nonneg]
  refine h.trans_eq ?_
  linear_combination -(4 * a ^ 4 * b ^ 2 + 4 * a ^ 4 * b + 4 * a ^ 3 * b ^ 3 + 8 * a ^ 3 * b ^ 2 +
    4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 4 * a * b ^ 4 - 4 * a * b ^ 3 - 4 * b ^ 4) * hs

section numbers

variable {a b g : ℝ}

theorem two_pivot_gamma (ha : 0 < a) (hb : 0 < b)
    (hg : g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b) :
    g = ((2 * √2 + 2) * a * b - a - b) / (a * b * (a + b)) := by
  rw [eq_div_iff (by positivity)]
  have e : g * (a * b * (a + b)) = a * b * (g * (a + b)) := by ring
  rw [e, hg]
  field_simp
  ring

theorem two_pivot_weight (ha : 0 < a) (hb : 0 < b)
    (hg : g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b) :
    1 - (1 - a) * (g - 1 / a) =
      (a * b * (a + b) - (1 - a) * ((2 * √2 + 2) * a * b - a - b - b * (a + b))) /
        (a * b * (a + b)) := by
  rw [two_pivot_gamma ha hb hg]
  field_simp

/-- Two pivots: their common cells. -/
theorem two_pivot_cell {p : ℝ} (ha : √2 / 2 ≤ a) (hb : √2 / 2 ≤ b)
    (hg : g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b) (hpa : p ≤ 1 - a ^ 2) (hpb : p ≤ 1 - b ^ 2) :
    g ^ 2 * p ≤ (1 - (1 - a) * (g - 1 / a)) * (1 - (1 - b) * (g - 1 / b)) := by
  wlog hab : b ≤ a generalizing a b
  · have h := this hb ha (by rw [add_comm b a, hg]; ring) hpb hpa (le_of_not_ge hab)
    rw [mul_comm (1 - (1 - a) * (g - 1 / a))]
    exact h
  have h0 : 0 < √2 := by positivity
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h := two_pivot_poly (Real.mul_self_sqrt (by norm_num)) h0.le hb hab
  refine (mul_le_mul_of_nonneg_left hpa (sq_nonneg g)).trans ?_
  have hg' : g * (b + a) = 2 * √2 + 2 - 1 / b - 1 / a := by rw [add_comm b a, hg]; ring
  rw [two_pivot_weight ha0 hb0 hg, two_pivot_weight hb0 ha0 hg', two_pivot_gamma ha0 hb0 hg]
  have hD : 0 < a * b * (a + b) := by positivity
  rw [div_pow, div_mul_eq_mul_div, mul_comm b a, add_comm b a, div_mul_div_comm, ← pow_two,
    div_le_div_iff_of_pos_right (by positivity)]
  refine h.trans_eq ?_
  ring

/-- Two pivots: the cells of their rows and columns. -/
theorem two_pivot_row {p : ℝ} (ha : √2 / 2 ≤ a) (hb : √2 / 2 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hg : g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b) (hpa : p ≤ 1 - a ^ 2)
    (hp : p ≤ 93 / 200) (hp0 : 0 ≤ p) : g ^ 2 * p ≤ 1 - (1 - a) * (g - 1 / a) := by
  have hs : √2 ≤ 141422 / 100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 14142 / 10000 ≤ √2 := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num
  have ha0 : 7 / 10 ≤ a := by linarith
  have hb0 : 7 / 10 ≤ b := by linarith
  rw [two_pivot_weight (by linarith) (by linarith) hg,
    two_pivot_gamma (by linarith) (by linarith) hg]
  generalize √2 = s at *
  have hab : 0 < a * b := by nlinarith
  have hD : 0 < a * b * (a + b) := mul_pos hab (by linarith)
  set G := (2 * s + 2) * a * b - a - b with hG
  have hG0 : 0 ≤ G := by
    have e : G = 2 * (s - 1) * (a * b) + a * (2 * b - 1) + b * (2 * a - 1) := by rw [hG]; ring
    rw [e]
    have := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ 2 * b - 1 by linarith)
    have := mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ 2 * a - 1 by linarith)
    have := mul_nonneg (show 0 ≤ 2 * (s - 1) by linarith) hab.le
    linarith
  have hGG : G ≤ 120711 / 25000 * a * b - a - b := by rw [hG]; nlinarith
  have hmain : (120711 / 25000 * a * b - a - b) ^ 2 * p ≤
      (a * b * (a + b) - (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) *
        (a * b * (a + b)) := by
    rcases le_total (147 / 200) a with h | h
    · exact (mul_le_mul_of_nonneg_left hpa (sq_nonneg _)).trans (mixA1 h ha1 hb0 hb1)
    · refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_
      rcases le_total b (17 / 20) with h' | h'
      · exact mixB1 ha0 h hb0 h'
      · exact mixB2 ha0 h h' hb1
  have h1 : G ^ 2 * p ≤ (120711 / 25000 * a * b - a - b) ^ 2 * p :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hGG 2) hp0
  have h2 : (a * b * (a + b) - (1 - a) * (120711 / 25000 * a * b - a - b - b * (a + b))) *
        (a * b * (a + b)) ≤
      (a * b * (a + b) - (1 - a) * (G - b * (a + b))) * (a * b * (a + b)) := by
    refine mul_le_mul_of_nonneg_right ?_ hD.le
    have := mul_le_mul_of_nonneg_left hGG (show 0 ≤ 1 - a by linarith)
    linarith
  have h3 := h1.trans (hmain.trans h2)
  rw [le_div_iff₀ hD, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc G ^ 2 * p * (a * b * (a + b)) ≤ _ := mul_le_mul_of_nonneg_right h3 hD.le
    _ = _ := by ring

/-- Two pivots: all other cells. -/
theorem two_pivot_small (ha : √2 / 2 ≤ a) (hb : √2 / 2 ≤ b)
    (hg : g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b) : g * (343 / 500) ≤ 1 := by
  have h0 : 0 < √2 := by positivity
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hs : √2 ≤ 141422 / 100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [two_pivot_gamma ha0 hb0 hg, div_mul_eq_mul_div, div_le_one (by positivity)]
  have hab : 0 < a * b := by positivity
  have hq := Real.sq_sqrt hab.le
  have hq0 : 0 < √(a * b) := Real.sqrt_pos.2 hab
  have h2 : 2 * √(a * b) ≤ a + b := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg (a - b)]
  set q := √(a * b)
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ a * b + 17 / 25 by linarith)
  have h4 : 343 / 500 * ((2 * √2 + 2) * (a * b)) ≤ 2 * q * (a * b + 343 / 500) := by
    rw [← hq]
    have h5 : 343 / 500 * ((2 * √2 + 2) * q ^ 2) ≤
        343 / 500 * ((2 * (141422 / 100000) + 2) * q ^ 2) := by
      nlinarith [sq_nonneg q]
    have h6 : 0 ≤ q * (q - 82808 / 100000) ^ 2 := mul_nonneg hq0.le (sq_nonneg _)
    nlinarith
  nlinarith

/-- Two pivots: the weights are nonnegative. -/
theorem two_pivot_ge (ha : √2 / 2 ≤ a) (hb : √2 / 2 ≤ b) (hb1 : b ≤ 1)
    (hg : g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b) : 1 ≤ g * a := by
  have h0 : 0 < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [two_pivot_gamma ha0 hb0 hg, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  have h : b * (a + b) ≤ (2 * √2 + 2) * a * b - a - b := by
    generalize √2 = s at *
    have h1 := mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ b - s / 2 by linarith)
    have h2 := mul_nonneg (show 0 ≤ a - s / 2 by linarith)
      (show 0 ≤ (2 * s + 1) * b - 1 by nlinarith)
    nlinarith
  calc a * b * (a + b) = b * (a + b) * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h ha0.le

end numbers

/-- The bilinear family with two pivots, every dimension: two overlaps at least `1 / √2` in
different rows and columns, the cells of one row or column of them with `|u_ij|^2 ≤ 93 / 200`, and
`g |u_ij| ≤ 1` for the cells outside. -/
theorem jointlyMeasurable_of_twoPivots {d : ℕ} (hd : 0 < d) (a b : Bases d) {i₀ i₁ j₀ j₁ : Fin d}
    (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) (h₀ : √2 / 2 ≤ ‖overlap a b i₀ j₀‖)
    (h₁ : √2 / 2 ≤ ‖overlap a b i₁ j₁‖) {g : ℝ}
    (hg : g * (‖overlap a b i₀ j₀‖ + ‖overlap a b i₁ j₁‖) =
      2 * √2 + 2 - 1 / ‖overlap a b i₀ j₀‖ - 1 / ‖overlap a b i₁ j₁‖)
    (hrowp : ∀ i j, (i = i₀ ∨ i = i₁) → j ≠ j₀ → j ≠ j₁ → normSq (overlap a b i j) ≤ 93 / 200)
    (hcolp : ∀ i j, (j = j₀ ∨ j = j₁) → i ≠ i₀ → i ≠ i₁ → normSq (overlap a b i j) ≤ 93 / 200)
    (hrest : ∀ i j, i ≠ i₀ → i ≠ i₁ → j ≠ j₀ → j ≠ j₁ → g * ‖overlap a b i j‖ ≤ 1) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  have hs0 : 0 < √2 := by positivity
  -- the permutation
  obtain ⟨σ, hσ₀, hσ₁⟩ : ∃ σ : Equiv.Perm (Fin d), σ i₀ = j₀ ∧ σ i₁ = j₁ := by
    refine ⟨(Equiv.swap i₀ j₀).trans (Equiv.swap (Equiv.swap i₀ j₀ i₁) j₁), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne (fun e => hi ?_) hj
      exact (Equiv.swap i₀ j₀).injective ((Equiv.swap_apply_left _ _).trans e)
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨c, hc⟩ : ∃ c : Fin d → ℝ, ∀ i, c i = ‖overlap a b i (σ i)‖ := ⟨_, fun _ => rfl⟩
  have hA : √2 / 2 ≤ c i₀ := by rw [hc, hσ₀]; exact h₀
  have hB : √2 / 2 ≤ c i₁ := by rw [hc, hσ₁]; exact h₁
  have hc1 : ∀ i, c i ≤ 1 := fun i => (hc i).trans_le (norm_overlap_le_one a b i (σ i))
  have hpos : 0 < c i₀ + c i₁ := by linarith
  have hg : g * (c i₀ + c i₁) = 2 * √2 + 2 - 1 / c i₀ - 1 / c i₁ := by
    rw [hc, hc, hσ₀, hσ₁]; exact hg
  have hg' : g * (c i₁ + c i₀) = 2 * √2 + 2 - 1 / c i₁ - 1 / c i₀ := by
    rw [add_comm (c i₁), hg]; ring
  have hgA := two_pivot_ge hA hB (hc1 _) hg
  have hgB := two_pivot_ge hB hA (hc1 _) hg'
  have hg0 : 0 ≤ g := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) (show 0 < c i₀ by linarith)
    linarith
  have hmem : ∀ i, i ∈ ({i₀, i₁} : Finset (Fin d)) → i = i₀ ∨ i = i₁ :=
    fun i hi => by simpa using hi
  -- subrow bounds
  have hrow : ∀ i j, j ≠ σ i → normSq (overlap a b i j) ≤ 1 - c i ^ 2 := fun i j hne => by
    rw [hc, ← normSq_eq_norm_sq]
    linarith [normSq_add_le_row a b i (j := j) (j' := σ i) hne]
  have hcol : ∀ i j, j ≠ σ i → normSq (overlap a b i j) ≤ 1 - c (σ.symm j) ^ 2 := fun i j hne => by
    rw [hc, ← normSq_eq_norm_sq, Equiv.apply_symm_apply]
    have : i ≠ σ.symm j := fun e => hne (by rw [e, Equiv.apply_symm_apply])
    linarith [normSq_add_le_col a b j this]
  have hsymm : ∀ j, (σ.symm j = i₀ ↔ j = j₀) ∧ (σ.symm j = i₁ ↔ j = j₁) := fun j => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hσ₀, hσ₁]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hMA := two_pivot_row hA hB (hc1 _) (hc1 _) hg (p := 0) (by nlinarith [hc1 i₀])
    (by norm_num) le_rfl
  have hMB := two_pivot_row hB hA (hc1 _) (hc1 _) hg' (p := 0) (by nlinarith [hc1 i₁])
    (by norm_num) le_rfl
  obtain ⟨M, hM⟩ : ∃ M : Fin d → ℝ, ∀ i, M i =
      if i ∈ ({i₀, i₁} : Finset (Fin d)) then (1 - c i) * (g - 1 / c i) else 0 := ⟨_, fun _ => rfl⟩
  have hMi : ∀ i, (i = i₀ ∨ i = i₁) → M i = (1 - c i) * (g - 1 / c i) := fun i hi => by
    rw [hM, if_pos (by simpa using hi)]
  have hMo : ∀ i, ¬(i = i₀ ∨ i = i₁) → M i = 0 := fun i hi => by
    rw [hM, if_neg (by simpa using hi)]
  have hrow1 : ∀ i, (i = i₀ ∨ i = i₁) → ∀ p, p ≤ 1 - c i ^ 2 → p ≤ 93 / 200 → 0 ≤ p →
      g ^ 2 * p ≤ 1 - M i := by
    intro i hi p hp1 hp2 hp0
    rw [hMi i hi]
    rcases hi with rfl | rfl
    · exact two_pivot_row hA hB (hc1 _) (hc1 _) hg hp1 hp2 hp0
    · exact two_pivot_row hB hA (hc1 _) (hc1 _) hg' hp1 hp2 hp0
  refine jointlyMeasurable_of_pivots hd a b σ {i₀, i₁} c M g hc ?_ ?_ hM ?_ ?_ ?_
  · intro i hi
    rcases hmem i hi with rfl | rfl <;> linarith
  · rw [Finset.sum_pair hi, Finset.sum_pair hi]
    linarith
  · intro i hi
    rcases hmem i hi with rfl | rfl
    · exact hgA
    · exact hgB
  · intro i hi
    rcases hmem i hi with rfl | rfl <;> linarith
  · intro i j hne
    have hne' : ¬(j = σ i ∧ (i = i₀ ∨ i = i₁)) := fun e => hne ⟨e.1, by simpa using e.2⟩
    have hp0 := normSq_nonneg (overlap a b i j)
    by_cases hi1 : i = i₀ ∨ i = i₁
    · have hjn : j ≠ σ i := fun e => hne' ⟨e, hi1⟩
      by_cases hj1 : σ.symm j = i₀ ∨ σ.symm j = i₁
      · have hd' : σ.symm j ≠ i := fun e => hjn (by rw [← e, Equiv.apply_symm_apply])
        rw [hMi i hi1, hMi _ hj1]
        have r1 := hrow i j hjn
        have r2 := hcol i j hjn
        rcases hi1 with rfl | rfl
        · rcases hj1 with e | e
          · exact absurd e hd'
          · rw [e] at r2 ⊢
            exact two_pivot_cell hA hB hg r1 r2
        · rcases hj1 with e | e
          · rw [e] at r2 ⊢
            exact two_pivot_cell hB hA hg' r1 r2
          · exact absurd e hd'
      · rw [hMo _ hj1, sub_zero, mul_one]
        rw [(hsymm j).1, (hsymm j).2, not_or] at hj1
        exact hrow1 i hi1 _ (hrow i j hjn) (hrowp i j hi1 hj1.1 hj1.2) hp0
    · rw [hMo i hi1, sub_zero, one_mul]
      by_cases hj1 : σ.symm j = i₀ ∨ σ.symm j = i₁
      · have hjn : j ≠ σ i := fun e => hi1 (by rwa [e, Equiv.symm_apply_apply] at hj1)
        refine hrow1 _ hj1 _ (hcol i j hjn) (hcolp i j ?_ ?_ ?_) hp0
        · rwa [(hsymm j).1, (hsymm j).2] at hj1
        · exact fun e => hi1 (Or.inl e)
        · exact fun e => hi1 (Or.inr e)
      · rw [hMo _ hj1, sub_zero]
        rw [(hsymm j).1, (hsymm j).2, not_or] at hj1
        rw [not_or] at hi1
        rw [normSq_eq_norm_sq, ← mul_pow]
        exact pow_le_one₀ (mul_nonneg hg0 (norm_nonneg _)) (hrest i j hi1.1 hi1.2 hj1.1 hj1.2)

/-- Two overlaps at least `1 / √2` in different rows and columns, all the others at most
`681 / 1000`; every dimension. -/
theorem jointlyMeasurable_of_twoLarge {d : ℕ} (hd : 0 < d) (a b : Bases d) {i₀ i₁ j₀ j₁ : Fin d}
    (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) (h₀ : 1 / √2 ≤ ‖⟪a i₀, b j₀⟫_ℂ‖)
    (h₁ : 1 / √2 ≤ ‖⟪a i₁, b j₁⟫_ℂ‖)
    (h : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ¬(i = i₁ ∧ j = j₁) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  simp only [← overlap_eq_inner] at h₀ h₁ h
  have hs2 : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), Real.mul_self_sqrt (by norm_num), one_mul]
  rw [hs2] at h₀ h₁
  have hs0 : 0 < √2 := by positivity
  have hpos : 0 < ‖overlap a b i₀ j₀‖ + ‖overlap a b i₁ j₁‖ := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g * (‖overlap a b i₀ j₀‖ + ‖overlap a b i₁ j₁‖) =
      2 * √2 + 2 - 1 / ‖overlap a b i₀ j₀‖ - 1 / ‖overlap a b i₁ j₁‖ :=
    ⟨_, div_mul_cancel₀ _ hpos.ne'⟩
  have hg0 : 0 ≤ g := by
    have h1 := two_pivot_ge h₀ h₁ (norm_overlap_le_one a b _ _) hg
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) (show 0 < ‖overlap a b i₀ j₀‖ by linarith)
    linarith
  have hsm : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ¬(i = i₁ ∧ j = j₁) →
      normSq (overlap a b i j) ≤ 93 / 200 := by
    intro i j h1 h2
    rw [normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h i j h1 h2) 2).trans (by norm_num)
  refine jointlyMeasurable_of_twoPivots hd a b hi hj h₀ h₁ hg
    (fun i j _ h1 h2 => hsm i j (fun e => h1 e.2) fun e => h2 e.2)
    (fun i j _ h1 h2 => hsm i j (fun e => h1 e.1) fun e => h2 e.1) fun i j h1 h2 _ _ => ?_
  exact (mul_le_mul_of_nonneg_left (h i j (fun e => h1 e.1) fun e => h2 e.1) hg0).trans
    (by linarith [two_pivot_small h₀ h₁ hg])

end QubitMub
