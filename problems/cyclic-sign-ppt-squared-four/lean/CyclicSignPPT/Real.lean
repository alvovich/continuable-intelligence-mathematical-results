import Mathlib

/-! # The real inequalities

Four numbers `p, q, a, b` bound the entries of two maps; `2 p q + a b - 1` is the excess. The
weights `h`, `t` of the part with constant phases are chosen here.
-/

set_option autoImplicit false

namespace CyclicSignPPT

/-- The bound for the excess. -/
theorem excess_le {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hpa : 2 * p ^ 2 ≤ 1 + a ^ 2) (hqb : 2 * q ^ 2 ≤ 1 + b ^ 2) :
    2 * (p * q) + a * b - 1 ≤ (a * q + p * b) ^ 2 := by
  have hab : a * b ≤ 1 := mul_le_one₀ ha1 hb hb1
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hpq0 : 0 ≤ p * q := mul_nonneg hp hq
  have key : (a * q + p * b) ^ 2 - (2 * (p * q) + a * b - 1) =
      a ^ 2 * q ^ 2 + b ^ 2 * p ^ 2 - (2 * (p * q) - 1) * (1 - a * b) := by ring
  rcases le_total (2 * (p * q)) 1 with h | h
  · have h1 : 0 ≤ (1 - 2 * (p * q)) * (1 - a * b) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg q), mul_nonneg (sq_nonneg b) (sq_nonneg p)]
  · have h1 : (2 * (p * q) - 1) * (1 - a * b) ≤ 2 * (p * q) - 1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (p * q) - 1) hab0]
    have h2 : 0 ≤ 2 * (p * q) ^ 2 - 2 * (p * q) + 1 / 2 := by nlinarith [sq_nonneg (p * q - 1 / 2)]
    have aux : ∀ p q a b : ℝ, 0 ≤ p → 0 ≤ q → 1 ≤ 2 * (p * q) → 1 ≤ 2 * p ^ 2 →
        2 * p ^ 2 ≤ 1 + a ^ 2 → 2 * q ^ 2 ≤ 1 + b ^ 2 → p ^ 2 ≤ 1 →
        2 * (p * q) ^ 2 - 1 / 2 ≤ a ^ 2 * q ^ 2 + b ^ 2 * p ^ 2 := by
      intro p q a b hp hq h hp2 hpa hqb hp1
      have e1 : (2 * p ^ 2 - 1) * q ^ 2 ≤ a ^ 2 * q ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
      rcases le_total (2 * q ^ 2) 1 with h3 | h3
      · nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg p)]
      · have e2 : (2 * q ^ 2 - 1) * p ^ 2 ≤ b ^ 2 * p ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg p)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * q ^ 2 - 1)
          (by linarith : (0 : ℝ) ≤ 2 * p ^ 2 - 1)]
    have hp1 : p ^ 2 ≤ 1 := by nlinarith
    have hq1 : q ^ 2 ≤ 1 := by nlinarith
    rcases le_total 1 (2 * p ^ 2) with h3 | h3
    · have := aux p q a b hp hq h h3 hpa hqb hp1
      nlinarith
    · have h4 : 1 ≤ 2 * q ^ 2 := by
        by_contra hlt
        push Not at hlt
        nlinarith [sq_nonneg (p - q)]
      have := aux q p b a hq hp (by linarith) h4 hqb hpa hq1
      nlinarith

/-- One piece of the products of the off-diagonal entries. -/
theorem piece {x y p w k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hxy : p ^ 2 ≤ x * y) (hk : 0 ≤ k) (hk2 : k ≤ 2 * (p * w)) :
    k ≤ x + w * y ∧ k ≤ y + w * x ∧ 0 ≤ p * (1 + w) - k ∧
      (p * (1 + w) - k) ^ 2 ≤ (x + w * y - k) * (y + w * x - k) := by
  have hpw : 0 ≤ p * w := mul_nonneg hp hw
  have hpw1 : p * w ≤ p := mul_le_of_le_one_right hp hw1
  have aux : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → p ^ 2 ≤ x * y → k ≤ x + w * y := by
    intro x y hx hy hxy
    have h1 : 0 ≤ x + w * y := add_nonneg hx (mul_nonneg hw hy)
    have h2 : (2 * (p * w)) ^ 2 ≤ (x + w * y) ^ 2 := by
      have e1 : 4 * (w * (x * y)) ≤ (x + w * y) ^ 2 := by nlinarith [sq_nonneg (x - w * y)]
      have e2 : w * p ^ 2 ≤ w * (x * y) := mul_le_mul_of_nonneg_left hxy hw
      have e3 : w * (w * p ^ 2) ≤ w * p ^ 2 :=
        mul_le_of_le_one_left (mul_nonneg hw (sq_nonneg p)) hw1
      nlinarith
    exact hk2.trans (abs_le_of_sq_le_sq' h2 h1).2
  refine ⟨aux x y hx hy hxy, aux y x hy hx (by linarith), by linarith, ?_⟩
  have hs : 2 * p ≤ x + y := by
    have h2 : (2 * p) ^ 2 ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    exact (abs_le_of_sq_le_sq' h2 (by linarith)).2
  have e1 : (x + w * y - k) * (y + w * x - k) =
      x * y * (1 - w) ^ 2 + w * (x + y) ^ 2 - k * (1 + w) * (x + y) + k ^ 2 := by ring
  have e2 : p ^ 2 * (1 - w) ^ 2 ≤ x * y * (1 - w) ^ 2 :=
    mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
  have e3 : k * (1 + w) ≤ 4 * (w * p) := by
    have : k * (1 + w) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) hk
    nlinarith
  have e4 : 0 ≤ (x + y - 2 * p) * (w * (x + y + 2 * p) - k * (1 + w)) := by
    refine mul_nonneg (by linarith) ?_
    have : w * (4 * p) ≤ w * (x + y + 2 * p) := mul_le_mul_of_nonneg_left (by linarith) hw
    nlinarith
  nlinarith

/-- The Cauchy-Schwarz inequality for two pieces. -/
theorem two_pieces {f g f' g' s s' : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : 0 ≤ f') (hg' : 0 ≤ g')
    (h : s ^ 2 ≤ f * g) (h' : s' ^ 2 ≤ f' * g') :
    (s + s') ^ 2 ≤ (f + f') * (g + g') := by
  have h1 : (2 * (s * s')) ^ 2 ≤ (f * g' + f' * g) ^ 2 := by
    have e1 : s ^ 2 * s' ^ 2 ≤ f * g * (f' * g') :=
      mul_le_mul h h' (sq_nonneg _) (mul_nonneg hf hg)
    nlinarith [sq_nonneg (f * g' - f' * g)]
  have h2 := (abs_le_of_sq_le_sq' h1 (add_nonneg (mul_nonneg hf hg') (mul_nonneg hf' hg))).2
  nlinarith

/-- The squares of the two truncated differences. -/
theorem cap_sq {x y K : ℝ} (hK : 0 ≤ K) (hx : x ≤ K) (hy : y ≤ K)
    (h : 0 < x → 0 < y → x ^ 2 + y ^ 2 ≤ K ^ 2) : max x 0 ^ 2 + max y 0 ^ 2 ≤ K ^ 2 := by
  rcases le_or_gt x 0 with h1 | h1
  · rw [max_eq_right h1]
    have : max y 0 ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le hy hK) 2
    linarith
  · rcases le_or_gt y 0 with h2 | h2
    · rw [max_eq_right h2]
      have : max x 0 ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le hx hK) 2
      linarith
    · rw [max_eq_left h1.le, max_eq_left h2.le]
      exact h h1 h2

/-- The numbers `X, Y, r` that come from an entry of a composition. -/
structure Adm (ρ ε s r X Y : ℝ) : Prop where
  r_le : r ≤ ε
  le_r : -ε ≤ r
  sq : X ^ 2 + Y ^ 2 ≤ ρ ^ 2
  xr : X ≤ 1 + r
  yr : Y ≤ 1 - r
  xs : s ≤ 1 → X ≤ s * (1 + r)
  ys : s ≤ 1 → Y ≤ s * (1 - r)

theorem Adm.x_le {ρ ε s r X Y : ℝ} (h : Adm ρ ε s r X Y) (hρ : 0 ≤ ρ) : X ≤ ρ :=
  (abs_le_of_sq_le_sq' (by nlinarith [h.sq, sq_nonneg Y]) hρ).2

theorem Adm.y_le {ρ ε s r X Y : ℝ} (h : Adm ρ ε s r X Y) (hρ : 0 ≤ ρ) : Y ≤ ρ :=
  (abs_le_of_sq_le_sq' (by nlinarith [h.sq, sq_nonneg X]) hρ).2

theorem Adm.sum_sq {ρ ε s r X Y : ℝ} (h : Adm ρ ε s r X Y) : (X + Y) ^ 2 ≤ 2 * ρ ^ 2 := by
  nlinarith [h.sq, sq_nonneg (X - Y)]

/-- The case of a large `S` and a large `ε`. -/
theorem case_large {ρ ε S U : ℝ} (hε : 1 / 2 < ε) (hε1 : ε ≤ 1) (hE : 1 < ρ + ε)
    (hS : 1 ≤ S) (hSρ : 2 * ρ ≤ S ^ 2) (hU : ε * S ≤ U) {r X Y : ℝ} (h : Adm ρ ε S r X Y) :
    max (X - 1 * (ε + r)) 0 ^ 2 + max (Y - 1 * (ε - r)) 0 ^ 2 ≤ ((1 + ρ + ε) / 2 - ε) ^ 2 ∧
      max (X - 1 * (ε + r)) 0 ^ 2 + max (Y - 1 * (ε - r)) 0 ^ 2 ≤
        (S + U - 2 * (ε * 1)) ^ 2 := by
  have hx := h.xr
  have hy := h.yr
  have h1 := h.sum_sq
  have hK2 : 1 - ε ≤ S + U - 2 * (ε * 1) := by nlinarith
  refine ⟨cap_sq (by linarith) (by linarith) (by linarith) fun hu hv => ?_,
    cap_sq (by linarith) (by linarith) (by linarith) fun hu hv => ?_⟩
  · have hz : X - 1 * (ε + r) + (Y - 1 * (ε - r)) = X + Y - 2 * ε := by ring
    have e1 : (X - 1 * (ε + r)) ^ 2 + (Y - 1 * (ε - r)) ^ 2 ≤ (1 - ε) * (X + Y - 2 * ε) := by
      nlinarith [mul_nonneg hu.le (by linarith : 0 ≤ 1 - ε - (X - 1 * (ε + r))),
        mul_nonneg hv.le (by linarith : 0 ≤ 1 - ε - (Y - 1 * (ε - r)))]
    have e2 : 4 * ((1 - ε) * (X + Y - 2 * ε)) ≤ (1 - ε + ρ) ^ 2 := by
      have hw : X + Y ≤ 1.415 * ρ :=
        (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ρ]) (by linarith)).2
      have e3 : (1 - ε) * (X + Y - 2 * ε) ≤ (1 - ε) * (1.415 * ρ - 2 * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [sq_nonneg (ρ - 1.83 * (1 - ε)),
        mul_nonneg (by linarith : 0 ≤ 1 - ε) (by linarith : 0 ≤ ε - 1 / 2)]
    nlinarith
  · have hS2 : 1.414 * ε ≤ ρ := by
      have : 2 * ε ≤ X + Y := by linarith
      by_contra hlt
      push Not at hlt
      nlinarith
    have e1 : (X - 1 * (ε + r)) ^ 2 + (Y - 1 * (ε - r)) ^ 2 ≤ 2 * (1 - ε) ^ 2 := by
      nlinarith [mul_nonneg hu.le (by linarith : 0 ≤ 1 - ε - (X - 1 * (ε + r))),
        mul_nonneg hv.le (by linarith : 0 ≤ 1 - ε - (Y - 1 * (ε - r)))]
    have e2 : 1.415 * (1 - ε) + 2 * ε ≤ S * (1 + ε) := by
      have h2 : (1.415 * (1 - ε) + 2 * ε) ^ 2 ≤ (S * (1 + ε)) ^ 2 := by
        have h3 : 2.828 * ε * (1 + ε) ^ 2 ≤ S ^ 2 * (1 + ε) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have h4 : (1.415 * (1 - ε) + 2 * ε) ^ 2 ≤ 2.828 * ε * (1 + ε) ^ 2 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) (by linarith : 0 ≤ ε - 1 / 2),
            mul_nonneg (by linarith : 0 ≤ ε) (sq_nonneg (ε - 1 / 2))]
        rw [mul_pow]
        linarith
      exact (abs_le_of_sq_le_sq' h2 (by nlinarith)).2
    have e3 : 1.415 * (1 - ε) ≤ S + U - 2 * (ε * 1) := by nlinarith
    have e4 : (1.415 * (1 - ε)) ^ 2 ≤ (S + U - 2 * (ε * 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) e3 2
    nlinarith [sq_nonneg (1 - ε)]

/-- The case of a small `S` and a large `ε`. -/
theorem case_small {ρ ε S U : ℝ} (hρ : 0 ≤ ρ) (_hε : 1 / 2 < ε) (hε1 : ε ≤ 1)
    (hS : S < 1) (hS0 : 0 ≤ S) (hSρ : 2 * ρ ≤ S ^ 2) (hU : ε * S ≤ U) {r X Y : ℝ}
    (h : Adm ρ ε S r X Y) :
    max (X - S / 2 * (ε + r)) 0 ^ 2 + max (Y - S / 2 * (ε - r)) 0 ^ 2 ≤
        ((1 + ρ + ε) / 2 - ε) ^ 2 ∧
      max (X - S / 2 * (ε + r)) 0 ^ 2 + max (Y - S / 2 * (ε - r)) 0 ^ 2 ≤
        (S + U - 2 * (ε * (S / 2))) ^ 2 := by
  have hx := h.xs hS.le
  have hy := h.ys hS.le
  have hx' := h.x_le hρ
  have hy' := h.y_le hρ
  have h1 := h.sum_sq
  have hr := h.r_le
  have hr' := h.le_r
  have hSε : S * ε ≤ S := mul_le_of_le_one_right hS0 hε1
  have hSε' : S * (1 - ε) ≤ 1 - ε := mul_le_of_le_one_left (by linarith) hS.le
  have hw : X + Y ≤ 1.415 * ρ :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ρ]) (by linarith)).2
  have hS2 : S ^ 2 ≤ S := by nlinarith
  have hur : 0 ≤ S * (ε + r) := mul_nonneg hS0 (by linarith)
  have hvr : 0 ≤ S * (ε - r) := mul_nonneg hS0 (by linarith)
  refine ⟨cap_sq (by linarith) (by linarith) (by linarith) fun hu hv => ?_,
    cap_sq (by nlinarith) (by nlinarith) (by nlinarith) fun hu hv => ?_⟩
  · have e1 : (X - S / 2 * (ε + r)) ^ 2 + (Y - S / 2 * (ε - r)) ^ 2 ≤
        (X - S / 2 * (ε + r) + (Y - S / 2 * (ε - r))) ^ 2 := by nlinarith [mul_pos hu hv]
    refine e1.trans (pow_le_pow_left₀ (by linarith) ?_ 2)
    have e2 : 0.915 * ρ ≤ S * ε + (1 - ε) / 2 := by
      nlinarith [mul_nonneg hS0 (by linarith : 0 ≤ ε - 1 / 2)]
    linarith
  · have e1 : (X - S / 2 * (ε + r)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hu.le (by linarith) 2
    have e2 : (Y - S / 2 * (ε - r)) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hv.le (by linarith) 2
    have e3 : ρ ^ 2 ≤ (S + U - 2 * (ε * (S / 2))) ^ 2 :=
      pow_le_pow_left₀ hρ (by nlinarith) 2
    linarith [h.sq]

/-- The case of a small `ε` and a large `U`. -/
theorem case_half {ρ ε S U : ℝ} (hε : ε ≤ 1 / 2) (hε0 : 0 ≤ ε) (hE : 1 < ρ + ε) (hρ2 : ρ ≤ 2)
    (hS : 0 ≤ S) (hSρ : 2 * ρ ≤ S ^ 2) (hU : 1 / 2 ≤ U) {r X Y : ℝ} (h : Adm ρ ε S r X Y) :
    max (X - 1 * (1 / 2 + r)) 0 ^ 2 + max (Y - 1 * (1 / 2 - r)) 0 ^ 2 ≤
        ((1 + ρ + ε) / 2 - 1 / 2) ^ 2 ∧
      max (X - 1 * (1 / 2 + r)) 0 ^ 2 + max (Y - 1 * (1 / 2 - r)) 0 ^ 2 ≤
        (S + U - 2 * (1 / 2 * 1)) ^ 2 := by
  have hx := h.xr
  have hy := h.yr
  have hx' := h.x_le (by linarith)
  have hy' := h.y_le (by linarith)
  have h1 := h.sum_sq
  have hr := h.r_le
  have hr' := h.le_r
  have hS1 : ρ / 2 + 1 / 2 ≤ S := (abs_le_of_sq_le_sq' (by nlinarith) hS).2
  have hS2 : 1 ≤ S := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have key : 0 < X - 1 * (1 / 2 + r) → 0 < Y - 1 * (1 / 2 - r) →
      (X - 1 * (1 / 2 + r)) ^ 2 + (Y - 1 * (1 / 2 - r)) ^ 2 ≤ (ρ / 2) ^ 2 := by
    intro hu hv
    have e1 : (X - 1 * (1 / 2 + r)) ^ 2 + (Y - 1 * (1 / 2 - r)) ^ 2 ≤ 1 / 2 * (X + Y - 1) := by
      nlinarith [mul_nonneg hu.le (by linarith : 0 ≤ 1 / 2 - (X - 1 * (1 / 2 + r))),
        mul_nonneg hv.le (by linarith : 0 ≤ 1 / 2 - (Y - 1 * (1 / 2 - r)))]
    nlinarith [sq_nonneg (X + Y - 2)]
  refine ⟨cap_sq (by linarith) (by linarith) (by linarith) fun hu hv => ?_,
    cap_sq (by linarith) (by linarith) (by linarith) fun hu hv => ?_⟩
  · exact (key hu hv).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · exact (key hu hv).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)

theorem disc_aux {E U g : ℝ} (hE : 0 ≤ E) (hEU : E ≤ U ^ 2) (hU0 : 0 ≤ U) (hU : U < 1 / 2)
    (hg0 : 0 ≤ g) (hg2 : g ^ 2 = E * (1 - U) + E ^ 2 / 4) :
    U * E + 3 / 4 * E ^ 2 ≤ 2 * U * g := by
  have hUE : 0 ≤ U * E := mul_nonneg hU0 hE
  have hU4 : U ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hU0 hU.le 2
    linarith
  have h2 : U * E + 3 / 4 * E ^ 2 ≤ U * E * (11 / 8) := by
    have h3 : E * E ≤ E * U ^ 2 := mul_le_mul_of_nonneg_left hEU hE
    have h4 : U * E * U ≤ U * E * (1 / 2) := mul_le_mul_of_nonneg_left hU.le hUE
    linarith
  have h3 : (U * E + 3 / 4 * E ^ 2) ^ 2 ≤ (U * E * (11 / 8)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hUE (mul_nonneg (by norm_num) (sq_nonneg E))) h2 2
  have h4 : E / 2 ≤ g ^ 2 := by
    have h5 : E * U ≤ E * (1 / 2) := mul_le_mul_of_nonneg_left hU.le hE
    rw [hg2]
    linarith [sq_nonneg E]
  have hU2E : 0 ≤ U ^ 2 * E := mul_nonneg (sq_nonneg U) hE
  have h5 : U ^ 2 * E * E ≤ U ^ 2 * E * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hU2E
  have h6 : U ^ 2 * (E / 2) ≤ U ^ 2 * g ^ 2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg U)
  have h1 : (U * E + 3 / 4 * E ^ 2) ^ 2 ≤ (2 * U * g) ^ 2 := by
    have e1 : (U * E * (11 / 8)) ^ 2 = 121 / 64 * (U ^ 2 * E * E) := by ring
    have e2 : (2 * U * g) ^ 2 = 4 * (U ^ 2 * g ^ 2) := by ring
    rw [e2]
    rw [e1] at h3
    linarith
  exact (abs_le_of_sq_le_sq' h1 (mul_nonneg (mul_nonneg (by norm_num) hU0) hg0)).2

/-- The decisive inequality: two numbers that do not exceed `1 - U` and that are bounded by the
products of the two maps lie in a disc. -/
theorem disc_le {E ε U u v : ℝ} (hE : 0 ≤ E) (hEU : E ≤ U ^ 2) (hε0 : 0 ≤ ε) (hεU : ε ≤ U)
    (hU : U < 1 / 2) (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1 - U)
    (h : (u + U) ^ 2 + (v + U) ^ 2 ≤ (1 + E - ε) ^ 2 + 2 * ε * (u - v)) :
    u ^ 2 + v ^ 2 ≤ (1 + E / 2 - U) ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hU0 : 0 ≤ U := hε0.trans hεU
  have hg2 : Real.sqrt (E * (1 - U) + E ^ 2 / 4) ^ 2 = E * (1 - U) + E ^ 2 / 4 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg hE (by linarith)) (by positivity))
  have hg0 : 0 ≤ Real.sqrt (E * (1 - U) + E ^ 2 / 4) := Real.sqrt_nonneg _
  generalize Real.sqrt (E * (1 - U) + E ^ 2 / 4) = g at hg2 hg0
  have hKg : (1 + E / 2 - U) ^ 2 = (1 - U) ^ 2 + g ^ 2 := by rw [hg2]; ring
  -- the second number is larger than `g`
  have hvg : g < v := by
    by_contra hle
    push Not at hle
    have e1 : v ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hv hle 2
    have e2 : u ^ 2 ≤ (1 - U) ^ 2 := pow_le_pow_left₀ (hv.trans hvu) hu 2
    linarith
  have hsum : 1 - U + g ≤ u + v := by
    by_contra hlt'
    push Not at hlt'
    have h1 : v ^ 2 ≤ (g + (1 - U - u)) ^ 2 := pow_le_pow_left₀ hv (by linarith) 2
    have h2 : 0 ≤ (1 - U - u) * (u - g) := mul_nonneg (by linarith) (by linarith)
    have h3 : u ^ 2 + (g + (1 - U - u)) ^ 2 =
        (1 - U) ^ 2 + g ^ 2 - 2 * ((1 - U - u) * (u - g)) := by ring
    linarith
  have e1 : (1 + E - ε) ^ 2 + 2 * ε * (u - v) ≤ (1 + E) ^ 2 := by
    have h1 : 2 * ε * (u - v) ≤ 2 * ε * (1 - U) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 0 ≤ ε * E := mul_nonneg hε0 hE
    have h3 : 0 ≤ ε * (U - ε) := mul_nonneg hε0 (by linarith)
    have h4 : 0 ≤ ε * U := mul_nonneg hε0 hU0
    linarith
  have e2 : 2 * U * (1 - U + g) ≤ 2 * U * (u + v) :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have e3 : U ^ 2 + 2 * U * g < E * (1 + U) + 3 / 4 * E ^ 2 := by
    have h1 := h.trans e1
    linarith
  have e4 := disc_aux hE hEU hU0 hU hg0 hg2
  linarith

/-- The case of a small `U` and a small `ε`. -/
theorem case_disc {ρ ε S U : ℝ} (hε : ε ≤ 1 / 2) (hε0 : 0 ≤ ε) (hE : 1 < ρ + ε)
    (hEU : ρ + ε - 1 ≤ U ^ 2) (hU0 : 0 ≤ U)
    (hS : 0 ≤ S) (hSρ : 2 * ρ ≤ S ^ 2) (hUρ : 2 * (ρ * ε) ≤ U ^ 2) (hU : U < 1 / 2) {r X Y : ℝ}
    (h : Adm ρ ε S r X Y) :
    ε ≤ U ∧ max (X - 1 * (U + r)) 0 ^ 2 + max (Y - 1 * (U - r)) 0 ^ 2 ≤
        ((1 + ρ + ε) / 2 - U) ^ 2 ∧
      max (X - 1 * (U + r)) 0 ^ 2 + max (Y - 1 * (U - r)) 0 ^ 2 ≤ (S + U - 2 * (U * 1)) ^ 2 := by
  have hx := h.xr
  have hy := h.yr
  have hr := h.r_le
  have hr' := h.le_r
  have hεU2 : ε ≤ U ^ 2 := by nlinarith [mul_nonneg hε0 (by linarith : 0 ≤ 1 / 2 - ε)]
  have hεU : ε ≤ U := by nlinarith
  have hS1 : (1 + ρ + ε) / 2 ≤ S := by
    refine (abs_le_of_sq_le_sq' ?_ hS).2
    have h1 : U ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : 0 ≤ (ρ + ε - 1) * (1 / 4 - (ρ + ε - 1)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have key : max (X - 1 * (U + r)) 0 ^ 2 + max (Y - 1 * (U - r)) 0 ^ 2 ≤
      ((1 + ρ + ε) / 2 - U) ^ 2 := by
    refine cap_sq (by linarith) (by linarith) (by linarith) fun hu hv => ?_
    have hK : (1 + ρ + ε) / 2 - U = 1 + (ρ + ε - 1) / 2 - U := by ring
    have hρ : 1 + (ρ + ε - 1) - ε = ρ := by ring
    have hsq := h.sq
    rw [hK]
    rcases le_total (Y - 1 * (U - r)) (X - 1 * (U + r)) with hle | hle
    · refine disc_le (by linarith) hEU hε0 hεU hU hv.le hle (by linarith) ?_
      rw [hρ]
      nlinarith [mul_nonneg (by linarith : 0 ≤ ε + r)
        (by linarith : 0 ≤ X - 1 * (U + r) - (Y - 1 * (U - r))), sq_nonneg r]
    · rw [add_comm]
      refine disc_le (by linarith) hEU hε0 hεU hU hu.le hle (by linarith) ?_
      rw [hρ]
      nlinarith [mul_nonneg (by linarith : 0 ≤ ε - r)
        (by linarith : 0 ≤ Y - 1 * (U - r) - (X - 1 * (U + r))), sq_nonneg r]
  refine ⟨hεU, key, key.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)⟩

end CyclicSignPPT
