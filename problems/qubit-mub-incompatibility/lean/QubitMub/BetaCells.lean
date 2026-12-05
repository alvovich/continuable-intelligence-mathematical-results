import QubitMub.Cells

/-!
# Positivity of the cells with bilinear weights

The statements of `QubitMub.Cells` for the forms `D₁ |α|^2 + D₂ |β|^2 + 2 g Re (conj α y β)`.
-/

set_option autoImplicit false

open Complex ComplexConjugate

namespace QubitMub

/-- Two rank-one terms are subtracted from a form with the weights `D₁`, `D₂`, `g`. -/
theorem weighted_cell_form {y m₁ x₁ m₂ x₂ : ℂ} {w₁ w₂ D₁ D₂ g : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : w₁ * normSq m₁ + w₂ * normSq m₂ ≤ D₁) (h₂ : w₁ * normSq x₁ + w₂ * normSq x₂ ≤ D₂)
    (hdet : w₁ * (D₂ * normSq m₁ + D₁ * normSq x₁ - g * (2 * (conj (y * x₁) * m₁).re)) +
      w₂ * (D₂ * normSq m₂ + D₁ * normSq x₂ - g * (2 * (conj (y * x₂) * m₂).re)) ≤
        D₁ * D₂ - g ^ 2 * normSq y)
    (α β : ℂ) :
    0 ≤ D₁ * normSq α + D₂ * normSq β + 2 * g * (conj α * y * β).re -
      w₁ * normSq (conj m₁ * α + conj x₁ * β) - w₂ * normSq (conj m₂ * α + conj x₂ * β) := by
  have hκ : normSq (g * y - w₁ * (m₁ * conj x₁) - w₂ * (m₂ * conj x₂)) ≤
      (D₁ - (w₁ * normSq m₁ + w₂ * normSq m₂)) * (D₂ - (w₁ * normSq x₁ + w₂ * normSq x₂)) := by
    have hn := mul_nonneg (mul_nonneg hw₁ hw₂) (normSq_nonneg (m₁ * x₂ - m₂ * x₁))
    have e : (D₁ - (w₁ * normSq m₁ + w₂ * normSq m₂)) * (D₂ - (w₁ * normSq x₁ + w₂ * normSq x₂)) -
        normSq (g * y - w₁ * (m₁ * conj x₁) - w₂ * (m₂ * conj x₂)) =
        (D₁ * D₂ - g ^ 2 * normSq y) -
        (w₁ * (D₂ * normSq m₁ + D₁ * normSq x₁ - g * (2 * (conj (y * x₁) * m₁).re)) +
          w₂ * (D₂ * normSq m₂ + D₁ * normSq x₂ - g * (2 * (conj (y * x₂) * m₂).re))) +
        w₁ * w₂ * normSq (m₁ * x₂ - m₂ * x₁) := by
      simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
        ofReal_im, map_mul]
      ring
    linarith
  have h := form_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂) hκ α β
  refine h.trans_eq ?_
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
    ofReal_im, add_re, add_im]
  ring

/-- The form of the pivot cell with `g` in place of `√2`. -/
theorem weighted_pivot_form {x₀ x₁ y₀ y₁ z n₀ n₁ α β e₀₀ e₀₁ e₁₀ e₁₁ : ℂ}
    {t g ρ₀ ρ₁ σ₀ σ₁ R S : ℝ}
    (ht : 0 ≤ t) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    (hR : R = ρ₁ * normSq x₀ + ρ₀ * normSq x₁) (hS : S = σ₁ * normSq y₀ + σ₀ * normSq y₁)
    (hR0 : 0 < R) (hS0 : 0 < S)
    (hn₀ : normSq n₀ = normSq y₁) (hn₁ : normSq n₁ = normSq y₀)
    (hΓ₀ : conj x₀ * e₀₀ - conj x₁ * e₁₀ = -(conj z * conj n₀ * α))
    (hΓ₁ : conj x₀ * e₀₁ - conj x₁ * e₁₁ = -(conj z * conj n₁ * α))
    (hΔ₀ : y₀ * e₀₀ + y₁ * e₀₁ = -(z * conj x₁ * β))
    (hΔ₁ : y₀ * e₁₀ + y₁ * e₁₁ = -(z * conj x₀ * β))
    (hz : g ^ 2 * normSq z ≤ (1 + t * normSq z * (ρ₀ * ρ₁) * S / R) *
      (1 + t * normSq z * (σ₀ * σ₁) * R / S)) :
    0 ≤ normSq α + normSq β + 2 * g * (conj α * z * β).re +
      t * (ρ₀ * σ₀ * normSq e₀₀ + ρ₀ * σ₁ * normSq e₀₁ + ρ₁ * σ₀ * normSq e₁₀ +
        ρ₁ * σ₁ * normSq e₁₁) := by
  set E := ρ₀ * σ₀ * normSq e₀₀ + ρ₀ * σ₁ * normSq e₀₁ + ρ₁ * σ₀ * normSq e₁₀ +
        ρ₁ * σ₁ * normSq e₁₁ with hE
  have l₀ := lagrange ρ₀ ρ₁ x₀ x₁ e₀₀ e₁₀
  have l₁ := lagrange ρ₀ ρ₁ x₀ x₁ e₀₁ e₁₁
  set T₀ := (ρ₀ : ℂ) * x₁ * e₀₀ + ρ₁ * x₀ * e₁₀ with hT₀
  set T₁ := (ρ₀ : ℂ) * x₁ * e₀₁ + ρ₁ * x₀ * e₁₁ with hT₁
  rw [hΓ₀, ← hR, normSq_neg, normSq_mul, normSq_mul, normSq_conj, normSq_conj, hn₀] at l₀
  rw [hΓ₁, ← hR, normSq_neg, normSq_mul, normSq_mul, normSq_conj, normSq_conj, hn₁] at l₁
  have l₂ := lagrange σ₀ σ₁ (conj y₀) (-conj y₁) T₀ T₁
  have hT : conj (conj y₀) * T₀ - conj (-conj y₁) * T₁ = -(z * R * β) := by
    have hRc : (R : ℂ) = ρ₁ * (x₀ * conj x₀) + ρ₀ * (x₁ * conj x₁) := by
      rw [mul_conj, mul_conj, hR]; push_cast; ring
    rw [map_neg, conj_conj, conj_conj, hT₀, hT₁, hRc]
    linear_combination (ρ₀ : ℂ) * x₁ * hΔ₀ + (ρ₁ : ℂ) * x₀ * hΔ₁
  rw [hT, normSq_neg, normSq_neg, normSq_mul, normSq_mul, normSq_conj, normSq_conj, ← hS,
    normSq_ofReal] at l₂
  have l₃ := normSq_nonneg ((σ₀ : ℂ) * (-conj y₁) * T₀ + σ₁ * conj y₀ * T₁)
  have key : ρ₀ * ρ₁ * normSq z * S ^ 2 * normSq α + σ₀ * σ₁ * normSq z * R ^ 2 * normSq β ≤
      R * S * E := by
    have : R * E = ρ₀ * ρ₁ * normSq z * S * normSq α + (σ₀ * normSq T₀ + σ₁ * normSq T₁) := by
      rw [hE, hS]
      linear_combination -σ₀ * l₀ - σ₁ * l₁
    have h2 : σ₀ * σ₁ * (normSq z * (R * R) * normSq β) ≤
      S * (σ₀ * normSq T₀ + σ₁ * normSq T₁) := by linarith
    calc _ ≤ ρ₀ * ρ₁ * normSq z * S ^ 2 * normSq α +
          S * (σ₀ * normSq T₀ + σ₁ * normSq T₁) := by linarith
      _ = S * (R * E) := by rw [this]; ring
      _ = _ := by ring
  have key' : normSq z * (ρ₀ * ρ₁) * S / R * normSq α +
      normSq z * (σ₀ * σ₁) * R / S * normSq β ≤ E := by
    have : normSq z * (ρ₀ * ρ₁) * S / R * normSq α + normSq z * (σ₀ * σ₁) * R / S * normSq β =
        (ρ₀ * ρ₁ * normSq z * S ^ 2 * normSq α + σ₀ * σ₁ * normSq z * R ^ 2 * normSq β) /
          (R * S) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have hκ : normSq ((g : ℂ) * z) ≤ (1 + t * normSq z * (ρ₀ * ρ₁) * S / R) *
      (1 + t * normSq z * (σ₀ * σ₁) * R / S) := by
    rwa [normSq_mul, normSq_ofReal, ← pow_two]
  have hzn := normSq_nonneg z
  have h := form_nonneg (by positivity) (by positivity) hκ α β
  have e : (conj α * ((g : ℂ) * z) * β).re = g * (conj α * z * β).re := by
    rw [← re_ofReal_mul]; congr 1; ring
  rw [e] at h
  have h3 := mul_le_mul_of_nonneg_left key' ht
  have e2 : (1 + t * normSq z * (ρ₀ * ρ₁) * S / R) * normSq α +
      (1 + t * normSq z * (σ₀ * σ₁) * R / S) * normSq β = normSq α + normSq β +
      t * (normSq z * (ρ₀ * ρ₁) * S / R * normSq α +
      normSq z * (σ₀ * σ₁) * R / S * normSq β) := by ring
  rw [e2] at h
  linarith

/-- The two terms on the diagonal. -/
theorem weighted_diag {t k q₀ q₁ p₀ p₁ : ℝ} (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk : k ≤ 1) (hq₀ : 0 ≤ q₀)
    (hq₁ : 0 ≤ q₁) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp : p₀ + p₁ ≤ 1) :
    t * (1 - 2 * q₀) * k * p₀ + t * (1 - 2 * q₁) * k * p₁ ≤ t := by
  have h1 : (1 - 2 * q₀) * p₀ + (1 - 2 * q₁) * p₁ ≤ 1 := by
    nlinarith [mul_nonneg hq₀ hp₀, mul_nonneg hq₁ hp₁]
  calc _ = t * k * ((1 - 2 * q₀) * p₀ + (1 - 2 * q₁) * p₁) := by ring
    _ ≤ t * k * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht hk0)
    _ ≤ t := by nlinarith

/-- A cell of the row of the pivot: the column is `(a₀, a₁, y)`, the other column is `(b₀, b₁, _)`
and the column of the pivot is `(x₀, x₁, z)`. -/
theorem weighted_row_cell {a₀ a₁ b₀ b₁ x₀ x₁ y z : ℂ} {t g M c : ℝ} (ht : 0 ≤ t) (htM : t ≤ 1 - M)
    (hM : 0 ≤ M) (hz : normSq z = c) (hx₀ : normSq x₀ ≤ 1 / 2) (hx₁ : normSq x₁ ≤ 1 / 2)
    (hy : normSq y ≤ 1 / 2) (hb : normSq b₀ + normSq b₁ ≤ 1)
    (hm₀ : normSq (a₁ * z - x₁ * y) = normSq b₀) (hm₁ : normSq (a₀ * z - x₀ * y) = normSq b₁)
    (h : g ^ 2 * normSq y + t * (1 - 2 * normSq y) *
      ((1 - 2 * normSq x₀) * (normSq b₀ + (1 - M) * normSq x₁ -
        g * (normSq a₁ * c - normSq b₀ - normSq x₁ * normSq y)) +
      (1 - 2 * normSq x₁) * (normSq b₁ + (1 - M) * normSq x₀ -
        g * (normSq a₀ * c - normSq b₁ - normSq x₀ * normSq y))) ≤ 1 - M) (α β : ℂ) :
    0 ≤ (1 - M) * normSq α + normSq β + 2 * g * (conj α * y * β).re -
      t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y) *
        normSq (conj (a₁ * z - x₁ * y) * α + conj x₁ * β) -
      t * (1 - 2 * normSq x₁) * (1 - 2 * normSq y) *
        normSq (conj (a₀ * z - x₀ * y) * α + conj x₀ * β) := by
  have n₀ := normSq_nonneg x₀
  have n₁ := normSq_nonneg x₁
  have ny := normSq_nonneg y
  have c₀ : 2 * (conj (y * x₁) * (a₁ * z - x₁ * y)).re =
      normSq a₁ * c - normSq b₀ - normSq x₁ * normSq y := by
    have h := normSq_add (a₁ * z - x₁ * y) (y * x₁)
    rw [show a₁ * z - x₁ * y + y * x₁ = a₁ * z by ring, hm₀, normSq_mul, normSq_mul, hz,
      mul_comm (a₁ * z - x₁ * y)] at h
    linarith
  have c₁ : 2 * (conj (y * x₀) * (a₀ * z - x₀ * y)).re =
      normSq a₀ * c - normSq b₁ - normSq x₀ * normSq y := by
    have h := normSq_add (a₀ * z - x₀ * y) (y * x₀)
    rw [show a₀ * z - x₀ * y + y * x₀ = a₀ * z by ring, hm₁, normSq_mul, normSq_mul, hz,
      mul_comm (a₀ * z - x₀ * y)] at h
    linarith
  have hσ : 0 ≤ 1 - 2 * normSq y := by linarith
  have key := weighted_cell_form (D₁ := 1 - M) (D₂ := 1) (g := g) (y := y)
    (m₁ := a₁ * z - x₁ * y) (x₁ := x₁) (m₂ := a₀ * z - x₀ * y) (x₂ := x₀)
    (w₁ := t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y))
    (w₂ := t * (1 - 2 * normSq x₁) * (1 - 2 * normSq y))
    (mul_nonneg (mul_nonneg ht (by linarith)) hσ) (mul_nonneg (mul_nonneg ht (by linarith)) hσ)
    ?_ ?_ ?_ α β
  · linarith
  · rw [hm₀, hm₁]
    exact (weighted_diag ht hσ (by linarith) n₀ n₁ (normSq_nonneg _) (normSq_nonneg _) hb).trans htM
  · exact (weighted_diag ht hσ (by linarith) n₀ n₁ n₁ n₀ (by linarith)).trans (by linarith)
  · rw [c₀, c₁, hm₀, hm₁]
    linarith

/-- A cell of the column of the pivot: the row is `(a₀, b₀, x₀)`, the other row is `(a₁, b₁, x₁)`
and the row of the pivot is `(y₀, y₁, _)`. -/
theorem weighted_col_cell {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : ℂ} {t g M c : ℝ} (ht : 0 ≤ t)
    (htM : t ≤ 1 - M) (hM : 0 ≤ M) (hx₀ : normSq x₀ ≤ 1 / 2)
    (hy₀ : normSq y₀ ≤ 1 / 2) (hy₁ : normSq y₁ ≤ 1 / 2)
    (hb : normSq a₁ + normSq b₁ ≤ 1)
    (hc₀ : normSq x₁ * normSq a₀ - normSq y₁ - normSq a₁ * normSq x₀ =
      normSq b₀ * c - normSq a₁ - normSq y₁ * normSq x₀)
    (hc₁ : normSq x₁ * normSq b₀ - normSq y₀ - normSq b₁ * normSq x₀ =
      normSq a₀ * c - normSq b₁ - normSq y₀ * normSq x₀)
    (hn₀ : normSq (x₁ * a₀ - a₁ * x₀) = normSq y₁) (hn₁ : normSq (x₁ * b₀ - b₁ * x₀) = normSq y₀)
    (h : g ^ 2 * normSq x₀ + t * (1 - 2 * normSq x₀) *
      ((1 - 2 * normSq y₀) * (normSq a₁ + (1 - M) * normSq y₁ -
        g * (normSq b₀ * c - normSq a₁ - normSq y₁ * normSq x₀)) +
      (1 - 2 * normSq y₁) * (normSq b₁ + (1 - M) * normSq y₀ -
        g * (normSq a₀ * c - normSq b₁ - normSq y₀ * normSq x₀))) ≤ 1 - M) (α β : ℂ) :
    0 ≤ normSq α + (1 - M) * normSq β + 2 * g * (conj α * x₀ * β).re -
      t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀) *
        normSq (conj a₁ * β + conj (x₁ * a₀ - a₁ * x₀) * α) -
      t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₁) *
        normSq (conj b₁ * β + conj (x₁ * b₀ - b₁ * x₀) * α) := by
  have n₀ := normSq_nonneg x₀
  have s₀ := normSq_nonneg y₀
  have s₁ := normSq_nonneg y₁
  have c₀ : 2 * (conj (conj x₀ * (x₁ * a₀ - a₁ * x₀)) * a₁).re =
      normSq b₀ * c - normSq a₁ - normSq y₁ * normSq x₀ := by
    have h := normSq_add (a₁ * x₀) (x₁ * a₀ - a₁ * x₀)
    rw [show a₁ * x₀ + (x₁ * a₀ - a₁ * x₀) = x₁ * a₀ by ring, hn₀, normSq_mul, normSq_mul,
      show a₁ * x₀ * conj (x₁ * a₀ - a₁ * x₀) = conj (conj x₀ * (x₁ * a₀ - a₁ * x₀)) * a₁ by
        rw [map_mul, conj_conj]; ring] at h
    linarith
  have c₁ : 2 * (conj (conj x₀ * (x₁ * b₀ - b₁ * x₀)) * b₁).re =
      normSq a₀ * c - normSq b₁ - normSq y₀ * normSq x₀ := by
    have h := normSq_add (b₁ * x₀) (x₁ * b₀ - b₁ * x₀)
    rw [show b₁ * x₀ + (x₁ * b₀ - b₁ * x₀) = x₁ * b₀ by ring, hn₁, normSq_mul, normSq_mul,
      show b₁ * x₀ * conj (x₁ * b₀ - b₁ * x₀) = conj (conj x₀ * (x₁ * b₀ - b₁ * x₀)) * b₁ by
        rw [map_mul, conj_conj]; ring] at h
    linarith
  have hρ : 0 ≤ 1 - 2 * normSq x₀ := by linarith
  have key := weighted_cell_form (D₁ := 1 - M) (D₂ := 1) (g := g) (y := conj x₀) (m₁ := a₁)
    (x₁ := x₁ * a₀ - a₁ * x₀) (m₂ := b₁) (x₂ := x₁ * b₀ - b₁ * x₀)
    (w₁ := t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀))
    (w₂ := t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₁))
    (mul_nonneg (mul_nonneg ht hρ) (by linarith)) (mul_nonneg (mul_nonneg ht hρ) (by linarith))
    ?_ ?_ ?_ β α
  · have e : (conj β * conj x₀ * α).re = (conj α * x₀ * β).re := by
      rw [← conj_re (conj β * conj x₀ * α)]
      simp only [map_mul, conj_conj]
      congr 1
      ring
    rw [e] at key
    linarith
  · have := weighted_diag ht hρ (by linarith) s₀ s₁ (normSq_nonneg a₁) (normSq_nonneg b₁) hb
    linarith
  · rw [hn₀, hn₁]
    have := weighted_diag ht hρ (by linarith) s₀ s₁ s₁ s₀ (by linarith)
    linarith
  · rw [c₀, c₁, hn₀, hn₁, normSq_conj]
    linarith

/-- The pivot cell with the weights of the correction. -/
theorem weighted_pivot_cell {x₀ x₁ y₀ y₁ z n₀ n₁ α β e₀₀ e₀₁ e₁₀ e₁₁ : ℂ} {u t g : ℝ}
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hz : normSq z = 1 - u) (hq : normSq x₀ + normSq x₁ = u)
    (hr : normSq y₀ + normSq y₁ = u) (hu : u ≤ 1 / 2) (hn₀ : normSq n₀ = normSq y₁)
    (hn₁ : normSq n₁ = normSq y₀) (hβ : x₀ = 0 → x₁ = 0 → β = conj z * α)
    (hΓ₀ : conj x₀ * e₀₀ - conj x₁ * e₁₀ = -(conj z * conj n₀ * α))
    (hΓ₁ : conj x₀ * e₀₁ - conj x₁ * e₁₁ = -(conj z * conj n₁ * α))
    (hΔ₀ : y₀ * e₀₀ + y₁ * e₀₁ = -(z * conj x₁ * β))
    (hΔ₁ : y₀ * e₁₀ + y₁ * e₁₁ = -(z * conj x₀ * β))
    (h : 0 < u → g ^ 2 * (1 - u) ≤
      (1 + t * (1 - u) * ((1 - 2 * normSq x₀) * (1 - 2 * normSq x₁)) *
        ((1 - 2 * normSq y₁) * normSq y₀ + (1 - 2 * normSq y₀) * normSq y₁) /
        ((1 - 2 * normSq x₁) * normSq x₀ + (1 - 2 * normSq x₀) * normSq x₁)) *
      (1 + t * (1 - u) * ((1 - 2 * normSq y₀) * (1 - 2 * normSq y₁)) *
        ((1 - 2 * normSq x₁) * normSq x₀ + (1 - 2 * normSq x₀) * normSq x₁) /
        ((1 - 2 * normSq y₁) * normSq y₀ + (1 - 2 * normSq y₀) * normSq y₁))) :
    0 ≤ normSq α + normSq β + 2 * g * (conj α * z * β).re +
      (t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀) * normSq e₀₀ +
        t * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₁) * normSq e₀₁ +
        (t * (1 - 2 * normSq x₁) * (1 - 2 * normSq y₀) * normSq e₁₀ +
        t * (1 - 2 * normSq x₁) * (1 - 2 * normSq y₁) * normSq e₁₁)) := by
  have p₀ := normSq_nonneg x₀
  have p₁ := normSq_nonneg x₁
  have s₀ := normSq_nonneg y₀
  have s₁ := normSq_nonneg y₁
  rcases eq_or_lt_of_le (show 0 ≤ u by linarith) with hu0 | hu0
  · have x0 : x₀ = 0 := normSq_eq_zero.1 (by linarith)
    have x1 : x₁ = 0 := normSq_eq_zero.1 (by linarith)
    have e : (conj α * z * β).re = normSq z * normSq α := by
      have : conj α * z * β = (z * conj z) * (α * conj α) := by
        rw [hβ x0 x1]; ring
      rw [this, mul_conj, mul_conj, ← ofReal_mul, ofReal_re]
    rw [e]
    have hρ₀ : 0 ≤ 1 - 2 * normSq x₀ := by linarith
    have hρ₁ : 0 ≤ 1 - 2 * normSq x₁ := by linarith
    have hσ₀ : 0 ≤ 1 - 2 * normSq y₀ := by linarith
    have hσ₁ : 0 ≤ 1 - 2 * normSq y₁ := by linarith
    have := normSq_nonneg α
    have := normSq_nonneg β
    have := normSq_nonneg z
    have := normSq_nonneg e₀₀
    have := normSq_nonneg e₀₁
    have := normSq_nonneg e₁₀
    have := normSq_nonneg e₁₁
    positivity
  have hR0 : 0 < (1 - 2 * normSq x₁) * normSq x₀ + (1 - 2 * normSq x₀) * normSq x₁ := by
    nlinarith [sq_nonneg (normSq x₀ - normSq x₁)]
  have hS0 : 0 < (1 - 2 * normSq y₁) * normSq y₀ + (1 - 2 * normSq y₀) * normSq y₁ := by
    nlinarith [sq_nonneg (normSq y₀ - normSq y₁)]
  have hb := h hu0
  rw [← hz] at hb
  have h := weighted_pivot_form (t := t) (g := g) ht (by linarith) (by linarith)
    (by linarith) (by linarith) rfl rfl hR0 hS0 hn₀ hn₁ hΓ₀ hΓ₁ hΔ₀ hΔ₁ hb
  linarith

end QubitMub
