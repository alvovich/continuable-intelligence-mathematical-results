import QubitMub.Two

/-!
# The weights of the bilinear family near `1 / √2`

One weight at an overlap `c` with `c^2 = 1 / 2 + k`, and two weights at overlaps `a`, `b`, where `b`
is at least `1 / √2` and `a` may be slightly smaller.
-/

set_option autoImplicit false

namespace QubitMub

/-- One weight: its size, the number `g`, and the cells of its row and column. -/
theorem one_weight {c k : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 7 / 200)
    (hck : c ^ 2 = 1 / 2 + k) :
    ∃ g M : ℝ, g = √2 + M / 2 ∧ g * (c + 1) = 2 * √2 + 1 - 1 / c ∧ M = (1 - c) * (g - 1 / c) ∧
      0 ≤ M ∧ M ≤ k / 2 ∧ g ≤ 14231 / 10000 ∧ g ^ 2 ≤ 2 + 71 / 100 * k ∧
      g ^ 2 * (1 - c ^ 2) ≤ 1 - M := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : √2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hcp : 0 < c := by nlinarith
  have hc7 : 7 / 10 ≤ c := by nlinarith
  have hv : 1 ≤ √2 * c := by nlinarith [mul_pos hs0 hcp]
  have hden : 0 < c * (c + 1) := by positivity
  have hrow := one_pivot_row (k := c) (by linarith) hc hc1
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (1 - c) * (√2 * c - 1) / (c * (c + 1)) := ⟨_, rfl⟩
  have hgM : √2 + M / 2 = ((2 * √2 + 1) * c - 1) / (c * (c + 1)) := by
    rw [hM]; field_simp; ring
  have hM0 : 0 ≤ M := hM ▸ div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have hMk : M ≤ k / 2 := by
    rw [hM, div_le_iff₀ hden]
    -- `(√2 c - 1) (√2 c + 1) = 2 k`
    have h1 : (√2 * c - 1) * (√2 * c + 1) = 2 * k := by
      have : (√2 * c - 1) * (√2 * c + 1) = √2 * √2 * c ^ 2 - 1 := by ring
      rw [this, hs, hck]; ring
    have h2 : 8 * (1 - c) ≤ c * (c + 1) * (√2 * c + 1) := by
      have h3 : 8 * (1 - c) ≤ c * (c + 1) * 2 := by
        have : 8 / 1 * (1 - c) ≤ c * (c + 1) * 2 ∨ c < 703 / 1000 := by
          rcases le_total (703 / 1000) c with h | h
          · left; nlinarith
          · rcases h.eq_or_lt with h | h
            · left; rw [h]; norm_num
            · right; exact h
        rcases this with h | h
        · linarith
        · nlinarith
      have h4 : c * (c + 1) * 2 ≤ c * (c + 1) * (√2 * c + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hden.le
      linarith
    have h5 : 0 < √2 * c + 1 := by linarith
    refine le_of_mul_le_mul_right ?_ h5
    have h6 := mul_le_mul_of_nonneg_left h2 hk
    have e : 2 * (1 - c) * (√2 * c - 1) * (√2 * c + 1) = 2 * (1 - c) * (2 * k) := by
      rw [mul_assoc, h1]
    rw [e]
    linarith
  have hg0 : 0 ≤ √2 + M / 2 := by positivity
  refine ⟨√2 + M / 2, M, rfl, ?_, ?_, hM0, hMk, by linarith, ?_, ?_⟩
  · rw [hgM]; field_simp
  · rw [hgM, hM]; field_simp; ring
  · have e : (√2 + M / 2) ^ 2 = √2 * √2 + √2 * M + M ^ 2 / 4 := by ring
    have h1 : √2 * M ≤ 14143 / 10000 * (k / 2) := mul_le_mul hs1 hMk hM0 (by norm_num)
    have h2 : M ^ 2 ≤ (k / 2) ^ 2 := pow_le_pow_left₀ hM0 hMk 2
    have h3 : k ^ 2 ≤ 7 / 200 * k := by nlinarith
    rw [e, hs]
    linarith
  · have e1 : 1 - M = (c * (c * (c + 1) - 2 * (1 - c) * (√2 * c - 1))) / (c ^ 2 * (c + 1)) := by
      rw [hM]; field_simp
    have e2 : (√2 + M / 2) ^ 2 * (1 - c ^ 2) =
        (((2 * √2 + 1) * c - 1) ^ 2 * (1 - c)) / (c ^ 2 * (c + 1)) := by
      rw [hgM]; field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hrow (by positivity)

/-- The tangent bound of `1 / x + g x` on the overlaps below `√(107 / 200)`. -/
private theorem tangent_bound {x : ℝ} (hx : 0 < x) (h : x ^ 2 ≤ 107 / 200) :
    241422 / 100000 ≤ 1 / x + 179 / 125 * x := by
  have h1 : x ≤ 73144 / 100000 := by nlinarith
  rw [← sub_nonneg]
  have e : 1 / x + 179 / 125 * x - 241422 / 100000 =
      (1 - 241422 / 100000 * x + 179 / 125 * x ^ 2) / x := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by nlinarith) hx.le

set_option maxHeartbeats 800000 in
-- long chain of elementary inequalities with divisions in one context
/-- Two weights, at an overlap `b ≥ 1 / √2` and at an overlap `a` with `g₁ a ≥ 1`, where `g₁` is the
number of the family with the only weight at `b`. -/
theorem two_weights {a b g₁ p : ℝ} (ha : 0 < a) (hb : √2 / 2 ≤ b) (ha2 : a ^ 2 ≤ 107 / 200)
    (hb2 : b ^ 2 ≤ 107 / 200) (hg₁ : g₁ * (b + 1) = 2 * √2 + 1 - 1 / b) (h1 : 1 ≤ g₁ * a)
    (hpa : p ≤ 1 - a ^ 2) (hpb : p ≤ 1 - b ^ 2) (hp : 0 ≤ p) :
    ∃ g M₀ M₁ : ℝ, g = √2 + (M₀ + M₁) / 2 ∧ 0 ≤ M₀ ∧ M₀ ≤ 9 / 500 ∧ 0 ≤ M₁ ∧ M₁ ≤ 9 / 500 ∧
      g ≤ 179 / 125 ∧ M₀ = (1 - a) * (g - 1 / a) ∧ M₁ = (1 - b) * (g - 1 / b) ∧
      g ^ 2 * p ≤ (1 - M₀) * (1 - M₁) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : √2 ≤ 141422 / 100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2 : 14142 / 10000 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hb0 : 0 < b := by linarith
  have ha1 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have ta := tangent_bound ha ha2
  have tb := tangent_bound hb0 hb2
  obtain ⟨g, hg⟩ : ∃ g, g * (a + b) = 2 * √2 + 2 - 1 / a - 1 / b :=
    ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hab : 0 < a + b := by positivity
  have hgG : g ≤ 179 / 125 := by
    refine le_of_mul_le_mul_right ?_ hab
    rw [hg]
    linarith
  have hga : 1 ≤ g * a := by
    have e : g * a * (a + b) = a * (g₁ * (b + 1)) + a - 1 := by
      have e1 : g * a * (a + b) = a * (g * (a + b)) := by ring
      rw [e1, hg, hg₁]
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ hab
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ b + 1 by linarith)
    linarith
  have hg0 : 0 ≤ g := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) ha
    linarith
  have hgp : √2 ≤ g ∨ √2 / 2 ≤ a := by
    rcases le_total (√2 / 2) a with h | h
    · exact Or.inr h
    · left
      have h2 : g * a ≤ g * (√2 / 2) := mul_le_mul_of_nonneg_left h hg0
      nlinarith
  have hgb : 1 ≤ g * b := by
    rcases hgp with h | h
    · nlinarith
    · exact two_pivot_ge hb h ha1 (by rw [add_comm, hg]; ring)
  have hM : ∀ x, 0 < x → x ≤ 1 → 1 ≤ g * x → 241422 / 100000 ≤ 1 / x + 179 / 125 * x →
      0 ≤ (1 - x) * (g - 1 / x) ∧ (1 - x) * (g - 1 / x) ≤ 9 / 500 := by
    intro x hx hx1 hgx ht
    have h2 : 1 / x ≤ g := by rwa [div_le_iff₀ hx]
    refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
    have h3 : (1 - x) * (g - 1 / x) ≤ (1 - x) * (179 / 125 - 1 / x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : (1 - x) * (179 / 125 - 1 / x) = 179 / 125 + 1 - (1 / x + 179 / 125 * x) := by
      field_simp
      ring
    linarith
  have hMa := hM a ha ha1 hga ta
  have hMb := hM b hb0 hb1 hgb tb
  refine ⟨g, (1 - a) * (g - 1 / a), (1 - b) * (g - 1 / b), ?_, hMa.1, hMa.2, hMb.1, hMb.2, hgG, rfl,
    rfl, ?_⟩
  · have e1 : (1 - a) * (g - 1 / a) = g - 1 / a - g * a + 1 := by field_simp; ring
    have e2 : (1 - b) * (g - 1 / b) = g - 1 / b - g * b + 1 := by field_simp; ring
    rw [e1, e2]
    linarith
  rcases le_total (√2 / 2) a with h | h
  · exact two_pivot_cell h hb hg hpa hpb
  · -- the family is monotone in `a`
    obtain ⟨A, hA⟩ : ∃ A, A = √2 / 2 := ⟨_, rfl⟩
    have hA0 : 0 < A := by rw [hA]; positivity
    have hA1 : A ≤ 1 := by rw [hA]; linarith
    have hA2 : A ^ 2 = 1 / 2 := by rw [hA, div_pow, pow_two, hs]; norm_num
    obtain ⟨g', hg'⟩ : ∃ g', g' * (A + b) = 2 * √2 + 2 - 1 / A - 1 / b :=
      ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have hg'A := two_pivot_ge (g := g') hA.ge hb hb1 hg'
    have hg'0 : 0 ≤ g' := by
      by_contra hn
      have := mul_neg_of_neg_of_pos (not_le.1 hn) hA0
      linarith
    have hg'G : g' ≤ 179 / 125 := by
      have tA := tangent_bound hA0 (by rw [hA2]; norm_num)
      refine le_of_mul_le_mul_right ?_ (show 0 < A + b by positivity)
      rw [hg']
      linarith
    have hAa : 0 ≤ A - a := by linarith
    have hinv : 1 / a - 1 / A = (A - a) * (1 / (a * A)) := by field_simp
    have hprod : 179 / 125 * (a * A) ≤ 1 := by nlinarith
    have hdiff : 179 / 125 * (A - a) ≤ 1 / a - 1 / A := by
      rw [hinv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hAa
      rw [le_div_iff₀ (by positivity)]
      exact hprod
    have hgg : g ≤ g' := by
      refine le_of_mul_le_mul_right ?_ hab
      have e : g' * (a + b) = 2 * √2 + 2 - 1 / A - 1 / b - g' * (A - a) := by
        rw [← hg']; ring
      rw [hg, e]
      have := mul_le_mul_of_nonneg_right hg'G hAa
      linarith
    have hb3 : 1 / 2 ≤ b ^ 2 := hA2 ▸ pow_le_pow_left₀ hA0.le (hA ▸ hb) 2
    have key := two_pivot_cell (g := g') hA.ge hb hg' (p := p) (by linarith) hpb
    have h2 : g ^ 2 * p ≤ g' ^ 2 * p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg0 hgg 2) hp
    have hMA : (1 - a) * (g - 1 / a) ≤ (1 - A) * (g' - 1 / A) := by
      have e1 : (1 - a) * (g - 1 / a) = g - 1 / a - g * a + 1 := by field_simp; ring
      have e2 : (1 - A) * (g' - 1 / A) = g' - 1 / A - g' * A + 1 := by field_simp; ring
      rw [e1, e2]
      have h3 := mul_le_mul_of_nonneg_right hgG hAa
      have h4 := mul_nonneg (sub_nonneg.2 hgg) (show 0 ≤ 1 - A by linarith)
      linarith
    have hMB : (1 - b) * (g - 1 / b) ≤ (1 - b) * (g' - 1 / b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hMB2 := hMb.2
    have hMA2 := hMa.2
    refine (h2.trans key).trans (mul_le_mul (by linarith) (by linarith) ?_ (by linarith))
    have h5 : (1 - b) * (g' - 1 / b) ≤ (1 - b) * (179 / 125 - 1 / b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : (1 - b) * (179 / 125 - 1 / b) = 179 / 125 + 1 - (1 / b + 179 / 125 * b) := by
      field_simp
      ring
    linarith

end QubitMub
