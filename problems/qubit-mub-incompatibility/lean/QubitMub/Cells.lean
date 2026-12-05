import QubitMub.Numbers

/-!
# Positivity of the cells

All statements are about finitely many complex numbers: the overlaps `u_ij`, the coordinates
`α_i = ⟨a_i, x⟩`, `β_j = ⟨b_j, x⟩` of a vector, and the coordinates of the vectors of the planes.
-/

set_option autoImplicit false

open Complex ComplexConjugate

namespace QubitMub

/-- A Hermitian form in two variables. -/
theorem form_nonneg {D₁ D₂ : ℝ} {κ : ℂ} (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) (hκ : normSq κ ≤ D₁ * D₂)
    (α β : ℂ) : 0 ≤ D₁ * normSq α + D₂ * normSq β + 2 * (conj α * κ * β).re := by
  have h1 : |(conj α * κ * β).re| ≤ ‖α‖ * ‖κ‖ * ‖β‖ := by
    refine (abs_re_le_norm _).trans ?_
    simp
  have h2 := (abs_le.1 h1).1
  rw [normSq_eq_norm_sq] at hκ
  rw [normSq_eq_norm_sq α, normSq_eq_norm_sq β]
  have hs : 0 ≤ D₁ * ‖α‖ ^ 2 + D₂ * ‖β‖ ^ 2 := by positivity
  have h3 : 2 * (‖α‖ * ‖κ‖ * ‖β‖) ≤ D₁ * ‖α‖ ^ 2 + D₂ * ‖β‖ ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ hs |>.2
    have h4 : ‖κ‖ ^ 2 * (‖α‖ ^ 2 * ‖β‖ ^ 2) ≤ D₁ * D₂ * (‖α‖ ^ 2 * ‖β‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hκ (by positivity)
    nlinarith [sq_nonneg (D₁ * ‖α‖ ^ 2 - D₂ * ‖β‖ ^ 2)]
  linarith

/-- The form of a cell in the row or column of the large overlap: two rank-one terms are
subtracted. -/
theorem cell_form {y m₁ x₁ m₂ x₂ : ℂ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : w₁ * normSq m₁ + w₂ * normSq m₂ ≤ 1) (h₂ : w₁ * normSq x₁ + w₂ * normSq x₂ ≤ 1)
    (hdet : w₁ * (normSq m₁ + normSq x₁ - √2 * (2 * (conj (y * x₁) * m₁).re)) +
      w₂ * (normSq m₂ + normSq x₂ - √2 * (2 * (conj (y * x₂) * m₂).re)) ≤ 1 - 2 * normSq y)
    (α β : ℂ) :
    0 ≤ normSq α + normSq β + 2 * √2 * (conj α * y * β).re -
      w₁ * normSq (conj m₁ * α + conj x₁ * β) - w₂ * normSq (conj m₂ * α + conj x₂ * β) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  generalize √2 = s at *
  have hκ : normSq (s * y - w₁ * (m₁ * conj x₁) - w₂ * (m₂ * conj x₂)) ≤
      (1 - (w₁ * normSq m₁ + w₂ * normSq m₂)) * (1 - (w₁ * normSq x₁ + w₂ * normSq x₂)) := by
    have hn := mul_nonneg (mul_nonneg hw₁ hw₂) (normSq_nonneg (m₁ * x₂ - m₂ * x₁))
    have e : (1 - (w₁ * normSq m₁ + w₂ * normSq m₂)) * (1 - (w₁ * normSq x₁ + w₂ * normSq x₂)) -
        normSq (s * y - w₁ * (m₁ * conj x₁) - w₂ * (m₂ * conj x₂)) =
        (1 - s * s * normSq y) -
        (w₁ * (normSq m₁ + normSq x₁ - s * (2 * (conj (y * x₁) * m₁).re)) +
          w₂ * (normSq m₂ + normSq x₂ - s * (2 * (conj (y * x₂) * m₂).re))) +
        w₁ * w₂ * normSq (m₁ * x₂ - m₂ * x₁) := by
      simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
        ofReal_im, map_mul]
      ring
    rw [hs] at e
    linarith
  have h := form_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂) hκ α β
  refine h.trans_eq ?_
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
    ofReal_im, add_re, add_im]
  ring

/-- The Lagrange identity with weights. -/
theorem lagrange (ρ₀ ρ₁ : ℝ) (x₀ x₁ e₀ e₁ : ℂ) :
    ρ₀ * ρ₁ * normSq (conj x₀ * e₀ - conj x₁ * e₁) + normSq (ρ₀ * x₁ * e₀ + ρ₁ * x₀ * e₁) =
      (ρ₁ * normSq x₀ + ρ₀ * normSq x₁) * (ρ₀ * normSq e₀ + ρ₁ * normSq e₁) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
    ofReal_im, add_re, add_im]
  ring

/-- The form of the cell of the large overlap. -/
theorem pivot_form {x₀ x₁ y₀ y₁ z n₀ n₁ α β e₀₀ e₀₁ e₁₀ e₁₁ : ℂ} {t ρ₀ ρ₁ σ₀ σ₁ R S : ℝ}
    (ht : 0 ≤ t) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    (hR : R = ρ₁ * normSq x₀ + ρ₀ * normSq x₁) (hS : S = σ₁ * normSq y₀ + σ₀ * normSq y₁)
    (hR0 : 0 < R) (hS0 : 0 < S)
    (hn₀ : normSq n₀ = normSq y₁) (hn₁ : normSq n₁ = normSq y₀)
    (hΓ₀ : conj x₀ * e₀₀ - conj x₁ * e₁₀ = -(conj z * conj n₀ * α))
    (hΓ₁ : conj x₀ * e₀₁ - conj x₁ * e₁₁ = -(conj z * conj n₁ * α))
    (hΔ₀ : y₀ * e₀₀ + y₁ * e₀₁ = -(z * conj x₁ * β))
    (hΔ₁ : y₀ * e₁₀ + y₁ * e₁₁ = -(z * conj x₀ * β))
    (hz : 2 * normSq z ≤ (1 + t * normSq z * (ρ₀ * ρ₁) * S / R) *
      (1 + t * normSq z * (σ₀ * σ₁) * R / S)) :
    0 ≤ normSq α + normSq β + 2 * √2 * (conj α * z * β).re +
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
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hκ : normSq ((√2 : ℝ) * z) ≤ (1 + t * normSq z * (ρ₀ * ρ₁) * S / R) *
      (1 + t * normSq z * (σ₀ * σ₁) * R / S) := by
    rwa [normSq_mul, normSq_ofReal, hs]
  have hzn := normSq_nonneg z
  have h := form_nonneg (by positivity) (by positivity) hκ α β
  have e : (conj α * ((√2 : ℝ) * z) * β).re = √2 * (conj α * z * β).re := by
    rw [← re_ofReal_mul]; congr 1; ring
  rw [e] at h
  have h3 := mul_le_mul_of_nonneg_left key' ht
  have e2 : (1 + t * normSq z * (ρ₀ * ρ₁) * S / R) * normSq α +
      (1 + t * normSq z * (σ₀ * σ₁) * R / S) * normSq β = normSq α + normSq β +
      t * (normSq z * (ρ₀ * ρ₁) * S / R * normSq α +
      normSq z * (σ₀ * σ₁) * R / S * normSq β) := by ring
  rw [e2] at h
  linarith

/-- The triangle inequality for `A - B`, squared. -/
theorem phase_bound (A B : ℂ) :
    (normSq A + normSq B - normSq (A - B)) ^ 2 ≤ 4 * normSq A * normSq B := by
  have h : 4 * normSq A * normSq B - (normSq A + normSq B - normSq (A - B)) ^ 2 =
      (2 * (A.re * B.im - A.im * B.re)) ^ 2 := by
    simp only [normSq_apply, sub_re, sub_im]
    ring
  nlinarith [sq_nonneg (2 * (A.re * B.im - A.im * B.re))]

/-- The phase condition in the corner with `q ≤ u / 2`, `r ≤ u / 2`. -/
theorem corner {q q' r r' u P p : ℝ} (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hq : q + q' = u)
    (hr : r + r' = u) (hqq : q ≤ q') (hrr : r ≤ r') (hu : u ≤ 1) (hP : P ≤ 1 / 2)
    (hp : p = P + r + q - u)
    (h : (P * (1 - u) + q * r - p) ^ 2 ≤ 4 * (P * (1 - u)) * (q * r)) :
    u ^ 2 ≤ 4 * (q * q') + 4 * (r * r') := by
  obtain rfl : q' = u - q := by linarith
  obtain rfl : r' = u - r := by linarith
  have hqr := mul_nonneg hq0 hr0
  rcases le_total (u / 2) (q + r) with hS | hS
  · nlinarith
  · have hf : u / 2 - (q + r) ≤ P * (1 - u) + q * r - p := by nlinarith
    have h1 : (u / 2 - (q + r)) ^ 2 ≤ (P * (1 - u) + q * r - p) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hf 2
    have h2 : 4 * (P * (1 - u)) * (q * r) ≤ 2 * (q * r) := by
      refine mul_le_mul_of_nonneg_right ?_ hqr
      nlinarith
    nlinarith

/-- The number in the cell of the large overlap. -/
theorem pivot_bound {u q₀ q₁ r₀ r₁ ρ₀ ρ₁ σ₀ σ₁ R S : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hq : q₀ + q₁ = u) (hr : r₀ + r₁ = u) (hu : u ≤ 1 / 2)
    (hρ₀ : ρ₀ = 1 - 2 * q₀) (hρ₁ : ρ₁ = 1 - 2 * q₁) (hσ₀ : σ₀ = 1 - 2 * r₀)
    (hσ₁ : σ₁ = 1 - 2 * r₁) (hR0 : 0 < R) (hS0 : 0 < S)
    (hyz : u ^ 2 ≤ 4 * (q₀ * q₁) + 4 * (r₀ * r₁)) :
    2 * (1 - u) ≤ (1 + 3 / 8 * (2 - u) * (1 - u) * (ρ₀ * ρ₁) * S / R) *
      (1 + 3 / 8 * (2 - u) * (1 - u) * (σ₀ * σ₁) * R / S) := by
  have hv2 : √(2 * (1 - u)) ^ 2 = 2 * (1 - u) := Real.sq_sqrt (by linarith)
  have hv1 : 1 ≤ √(2 * (1 - u)) := by
    rw [Real.one_le_sqrt]; linarith
  have hs := sqrt_bound hv1
  generalize √(2 * (1 - u)) = v at *
  obtain rfl : u = 1 - v ^ 2 / 2 := by linarith
  have hA : 0 ≤ ρ₀ * ρ₁ := by
    rw [hρ₀, hρ₁]; exact mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ σ₀ * σ₁ := by
    rw [hσ₀, hσ₁]; exact mul_nonneg (by linarith) (by linarith)
  have hAB : (v ^ 2 - 1) * v ^ 4 ≤ 4 * (ρ₀ * ρ₁ * (σ₀ * σ₁)) := by
    have e1 : ρ₀ * ρ₁ = (v ^ 2 - 1) + 4 * (q₀ * q₁) := by rw [hρ₀, hρ₁]; linear_combination -2 * hq
    have e2 : σ₀ * σ₁ = (v ^ 2 - 1) + 4 * (r₀ * r₁) := by rw [hσ₀, hσ₁]; linear_combination -2 * hr
    rw [e1, e2]
    have h0 : 0 ≤ v ^ 2 - 1 := by nlinarith
    have h1 := mul_nonneg hq₀ hq₁
    have h2 := mul_nonneg hr₀ hr₁
    have h3 := mul_le_mul_of_nonneg_left hyz h0
    have h4 := mul_nonneg h1 h2
    nlinarith
  set X := 3 / 8 * (2 - (1 - v ^ 2 / 2)) * (1 - (1 - v ^ 2 / 2)) * (ρ₀ * ρ₁) * S / R with hX
  set Y := 3 / 8 * (2 - (1 - v ^ 2 / 2)) * (1 - (1 - v ^ 2 / 2)) * (σ₀ * σ₁) * R / S with hY
  have hX0 : 0 ≤ X := by
    rw [hX]
    have : 3 / 8 * (2 - (1 - v ^ 2 / 2)) * (1 - (1 - v ^ 2 / 2)) * (ρ₀ * ρ₁) * S / R =
      3 / 8 * (1 + v ^ 2 / 2) * (v ^ 2 / 2) * (ρ₀ * ρ₁) * S / R := by ring
    rw [this]; positivity
  have hY0 : 0 ≤ Y := by
    rw [hY]
    have : 3 / 8 * (2 - (1 - v ^ 2 / 2)) * (1 - (1 - v ^ 2 / 2)) * (σ₀ * σ₁) * R / S =
      3 / 8 * (1 + v ^ 2 / 2) * (v ^ 2 / 2) * (σ₀ * σ₁) * R / S := by ring
    rw [this]; positivity
  have hXY : X * Y = 9 / 1024 * (2 + v ^ 2) ^ 2 * v ^ 4 * (ρ₀ * ρ₁ * (σ₀ * σ₁)) := by
    rw [hX, hY]; field_simp; ring
  have hXY2 : (v - 1) ^ 2 ≤ X * Y := by
    have h1 := mul_le_mul_of_nonneg_left hAB
      (show 0 ≤ 9 / 4096 * (2 + v ^ 2) ^ 2 * v ^ 4 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ (v - 1) / 4096 by linarith)
    rw [hXY]
    nlinarith
  have hsum : 2 * (v - 1) ≤ X + Y := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg (X - Y)]
  nlinarith

/-- The number in the cells of the row of the large overlap. -/
theorem row_bound {u p₀₀ p₀₁ p₁₀ p₁₁ q₀ q₁ r₀ r₁ : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hq : q₀ + q₁ = u) (hr : r₀ + r₁ = u) (hu : u ≤ 1 / 2)
    (h₀₁ : p₀₁ ≤ 1 / 2) (h₁₁ : p₁₁ ≤ 1 / 2) (hR₀ : p₀₀ + p₀₁ + q₀ = 1) (hR₁ : p₁₀ + p₁₁ + q₁ = 1)
    (hC : p₀₁ + p₁₁ + r₁ = 1) (hyz : u ^ 2 ≤ 4 * (q₀ * q₁) + 4 * (r₀ * r₁)) :
    3 / 8 * (2 - u) * ((1 - 2 * q₀) * (p₀₁ + q₁ - √2 * (p₁₀ * (1 - u) - p₀₁ - q₁ * r₀)) +
      (1 - 2 * q₁) * (p₁₁ + q₀ - √2 * (p₀₀ * (1 - u) - p₁₁ - q₀ * r₀))) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) (cell_bound hr₀ hr₁ hr hu)
  have hs : 0 ≤ √2 := Real.sqrt_nonneg 2
  generalize √2 = s at *
  have e : (1 - 2 * q₀) * (p₀₁ + q₁ - s * (p₁₀ * (1 - u) - p₀₁ - q₁ * r₀)) +
      (1 - 2 * q₁) * (p₁₁ + q₀ - s * (p₀₀ * (1 - u) - p₁₁ - q₀ * r₀)) =
      (1 + s * u) * ((1 - 2 * q₀) * p₀₁ + (1 - 2 * q₁) * p₁₁) +
      (1 + s * ((1 - u) + r₀)) * (u - 4 * (q₀ * q₁)) - 2 * s * (1 - u) ^ 2 * r₁ := by
    obtain rfl : u = q₀ + q₁ := hq.symm
    obtain rfl : p₀₀ = 1 - q₀ - p₀₁ := by linarith
    obtain rfl : p₁₀ = 1 - q₁ - p₁₁ := by linarith
    obtain rfl : p₁₁ = 1 - r₁ - p₀₁ := by linarith
    ring
  rw [e]
  have h1 : (1 - 2 * q₀) * p₀₁ + (1 - 2 * q₁) * p₁₁ ≤ 1 - u := by
    have := mul_le_mul_of_nonneg_left h₀₁ (show 0 ≤ 1 - 2 * q₀ by linarith)
    have := mul_le_mul_of_nonneg_left h₁₁ (show 0 ≤ 1 - 2 * q₁ by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + s * u by
    have := mul_nonneg hs (show 0 ≤ u by linarith); linarith)
  have h3 : u - 4 * (q₀ * q₁) ≤ u - u ^ 2 + 4 * r₀ * r₁ := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + s * ((1 - u) + r₀) by
    have := mul_nonneg hs (show 0 ≤ (1 - u) + r₀ by linarith); linarith)
  linarith

/-- The diagonal entries of the cells of the row of the large overlap. -/
theorem diag_bound {u k q₀ q₁ p₀ p₁ : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (hk0 : 0 ≤ k) (hk : k ≤ 1) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp : p₀ + p₁ ≤ 1) :
    3 / 8 * (2 - u) * (1 - 2 * q₀) * k * p₀ + 3 / 8 * (2 - u) * (1 - 2 * q₁) * k * p₁ ≤ 1 := by
  have hc : 0 ≤ 3 / 8 * (2 - u) * k := mul_nonneg (by linarith) hk0
  have hc1 : 3 / 8 * (2 - u) * k ≤ 1 := by nlinarith
  have h1 : (1 - 2 * q₀) * p₀ + (1 - 2 * q₁) * p₁ ≤ 1 := by
    nlinarith [mul_nonneg hq₀ hp₀, mul_nonneg hq₁ hp₁]
  calc _ = 3 / 8 * (2 - u) * k * ((1 - 2 * q₀) * p₀ + (1 - 2 * q₁) * p₁) := by ring
    _ ≤ 3 / 8 * (2 - u) * k * 1 := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ 1 := by linarith

/-- The form of a cell `(3, j)`: the column `j` is `(a₀, a₁, y₀)`, the other small column is
`(b₀, b₁, y₁)` and the column of the large overlap is `(x₀, x₁, z)`. -/
theorem row_cell {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ z : ℂ} {u : ℝ}
    (hz : normSq z = 1 - u) (hq : normSq x₀ + normSq x₁ = u) (hr : normSq y₀ + normSq y₁ = u)
    (hu : u ≤ 1 / 2) (hb₀ : normSq b₀ ≤ 1 / 2) (hb₁ : normSq b₁ ≤ 1 / 2)
    (hR₀ : normSq a₀ + normSq b₀ + normSq x₀ = 1) (hR₁ : normSq a₁ + normSq b₁ + normSq x₁ = 1)
    (hC : normSq b₀ + normSq b₁ + normSq y₁ = 1)
    (hm₀ : normSq (a₁ * z - x₁ * y₀) = normSq b₀) (hm₁ : normSq (a₀ * z - x₀ * y₀) = normSq b₁)
    (hyz : u ^ 2 ≤ 4 * (normSq x₀ * normSq x₁) + 4 * (normSq y₀ * normSq y₁)) (α β : ℂ) :
    0 ≤ normSq α + normSq β + 2 * √2 * (conj α * y₀ * β).re -
      3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀) *
        normSq (conj (a₁ * z - x₁ * y₀) * α + conj x₁ * β) -
      3 / 8 * (2 - u) * (1 - 2 * normSq x₁) * (1 - 2 * normSq y₀) *
        normSq (conj (a₀ * z - x₀ * y₀) * α + conj x₀ * β) := by
  have hx₀ := normSq_nonneg x₀
  have hx₁ := normSq_nonneg x₁
  have hy₀ := normSq_nonneg y₀
  have hy₁ := normSq_nonneg y₁
  have hu0 : 0 ≤ u := by linarith
  have c₀ : 2 * (conj (y₀ * x₁) * (a₁ * z - x₁ * y₀)).re =
      normSq a₁ * (1 - u) - normSq b₀ - normSq x₁ * normSq y₀ := by
    have h := normSq_add (a₁ * z - x₁ * y₀) (y₀ * x₁)
    rw [show a₁ * z - x₁ * y₀ + y₀ * x₁ = a₁ * z by ring, hm₀, normSq_mul, normSq_mul, hz,
      mul_comm (a₁ * z - x₁ * y₀)] at h
    linarith
  have c₁ : 2 * (conj (y₀ * x₀) * (a₀ * z - x₀ * y₀)).re =
      normSq a₀ * (1 - u) - normSq b₁ - normSq x₀ * normSq y₀ := by
    have h := normSq_add (a₀ * z - x₀ * y₀) (y₀ * x₀)
    rw [show a₀ * z - x₀ * y₀ + y₀ * x₀ = a₀ * z by ring, hm₁, normSq_mul, normSq_mul, hz,
      mul_comm (a₀ * z - x₀ * y₀)] at h
    linarith
  have hσ : 0 ≤ 1 - 2 * normSq y₀ := by linarith
  have ht : 0 ≤ 3 / 8 * (2 - u) := by linarith
  refine cell_form (mul_nonneg (mul_nonneg ht (by linarith)) hσ)
    (mul_nonneg (mul_nonneg ht (by linarith)) hσ) ?_ ?_ ?_ α β
  · rw [hm₀, hm₁]
    exact diag_bound hx₀ hx₁ hu0 hu hσ (by linarith) (normSq_nonneg _) (normSq_nonneg _)
      (by linarith)
  · exact diag_bound hx₀ hx₁ hu0 hu hσ (by linarith) hx₁ hx₀ (by linarith)
  · have h := mul_le_mul_of_nonneg_left
      (row_bound hx₀ hx₁ hy₀ hy₁ hq hr hu hb₀ hb₁ hR₀ hR₁ hC hyz) hσ
    rw [c₀, c₁, hm₀, hm₁]
    linarith

/-- The form of a cell `(i, 3)`: the row `i` is `(a₀, b₀, x₀)`, the other small row is
`(a₁, b₁, x₁)` and the row of the large overlap is `(y₀, y₁, z)`. -/
theorem col_cell {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ z : ℂ} {u : ℝ}
    (hz : normSq z = 1 - u) (hq : normSq x₀ + normSq x₁ = u) (hr : normSq y₀ + normSq y₁ = u)
    (hu : u ≤ 1 / 2) (ha₁ : normSq a₁ ≤ 1 / 2) (hb₁ : normSq b₁ ≤ 1 / 2)
    (hR₀ : normSq a₀ + normSq b₀ + normSq x₀ = 1) (hR₁ : normSq a₁ + normSq b₁ + normSq x₁ = 1)
    (hCa : normSq a₀ + normSq a₁ + normSq y₀ = 1) (hCb : normSq b₀ + normSq b₁ + normSq y₁ = 1)
    (hn₀ : normSq (x₁ * a₀ - a₁ * x₀) = normSq y₁) (hn₁ : normSq (x₁ * b₀ - b₁ * x₀) = normSq y₀)
    (hyz : u ^ 2 ≤ 4 * (normSq x₀ * normSq x₁) + 4 * (normSq y₀ * normSq y₁)) (α β : ℂ) :
    0 ≤ normSq α + normSq β + 2 * √2 * (conj α * x₀ * β).re -
      3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀) *
        normSq (conj a₁ * β + conj (x₁ * a₀ - a₁ * x₀) * α) -
      3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₁) *
        normSq (conj b₁ * β + conj (x₁ * b₀ - b₁ * x₀) * α) := by
  have hx₀ := normSq_nonneg x₀
  have hx₁ := normSq_nonneg x₁
  have hy₀ := normSq_nonneg y₀
  have hy₁ := normSq_nonneg y₁
  have hu0 : 0 ≤ u := by linarith
  have c₀ : 2 * (conj (conj x₀ * (x₁ * a₀ - a₁ * x₀)) * a₁).re =
      normSq b₀ * (1 - u) - normSq a₁ - normSq y₁ * normSq x₀ := by
    have h := normSq_add (a₁ * x₀) (x₁ * a₀ - a₁ * x₀)
    rw [show a₁ * x₀ + (x₁ * a₀ - a₁ * x₀) = x₁ * a₀ by ring, hn₀, normSq_mul, normSq_mul,
      show a₁ * x₀ * conj (x₁ * a₀ - a₁ * x₀) = conj (conj x₀ * (x₁ * a₀ - a₁ * x₀)) * a₁ by
        rw [map_mul, conj_conj]; ring] at h
    obtain rfl : u = normSq x₀ + normSq x₁ := hq.symm
    have e1 : normSq y₁ = normSq x₀ + normSq x₁ - normSq y₀ := by linarith
    have e2 : normSq b₀ = 1 - normSq x₀ - normSq a₀ := by linarith
    have e3 : normSq a₁ = 1 - normSq y₀ - normSq a₀ := by linarith
    rw [e1, e2, e3] at *
    nlinarith
  have c₁ : 2 * (conj (conj x₀ * (x₁ * b₀ - b₁ * x₀)) * b₁).re =
      normSq a₀ * (1 - u) - normSq b₁ - normSq y₀ * normSq x₀ := by
    have h := normSq_add (b₁ * x₀) (x₁ * b₀ - b₁ * x₀)
    rw [show b₁ * x₀ + (x₁ * b₀ - b₁ * x₀) = x₁ * b₀ by ring, hn₁, normSq_mul, normSq_mul,
      show b₁ * x₀ * conj (x₁ * b₀ - b₁ * x₀) = conj (conj x₀ * (x₁ * b₀ - b₁ * x₀)) * b₁ by
        rw [map_mul, conj_conj]; ring] at h
    obtain rfl : u = normSq x₀ + normSq x₁ := hq.symm
    have e1 : normSq y₀ = normSq x₀ + normSq x₁ - normSq y₁ := by linarith
    have e2 : normSq a₀ = 1 - normSq x₀ - normSq b₀ := by linarith
    have e3 : normSq b₁ = 1 - normSq y₁ - normSq b₀ := by linarith
    rw [e1, e2, e3] at *
    nlinarith
  have hρ : 0 ≤ 1 - 2 * normSq x₀ := by linarith
  have ht : 0 ≤ 3 / 8 * (2 - u) := by linarith
  have key := cell_form (y := conj x₀) (m₁ := a₁) (x₁ := x₁ * a₀ - a₁ * x₀) (m₂ := b₁)
    (x₂ := x₁ * b₀ - b₁ * x₀)
    (w₁ := 3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀))
    (w₂ := 3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₁))
    (mul_nonneg (mul_nonneg ht hρ) (by linarith)) (mul_nonneg (mul_nonneg ht hρ) (by linarith))
    ?_ ?_ ?_ β α
  · have e : (conj β * conj x₀ * α).re = (conj α * x₀ * β).re := by
      rw [← conj_re (conj β * conj x₀ * α)]
      simp only [map_mul, conj_conj]
      congr 1
      ring
    rw [e] at key
    linarith
  · have := diag_bound hy₀ hy₁ hu0 hu hρ (by linarith) (normSq_nonneg a₁) (normSq_nonneg b₁)
      (by linarith)
    linarith
  · rw [hn₀, hn₁]
    have := diag_bound hy₀ hy₁ hu0 hu hρ (by linarith) hy₁ hy₀ (by linarith)
    linarith
  · have h := mul_le_mul_of_nonneg_left
      (row_bound hy₀ hy₁ hx₀ hx₁ hr hq hu ha₁ hb₁ hCa hCb hR₁ (by linarith)) hρ
    rw [c₀, c₁, hn₀, hn₁, normSq_conj]
    linarith

/-- The form of the cell of the large overlap with the weights of the correction. -/
theorem pivot_cell {x₀ x₁ y₀ y₁ z n₀ n₁ α β e₀₀ e₀₁ e₁₀ e₁₁ : ℂ} {u : ℝ}
    (hz : normSq z = 1 - u) (hq : normSq x₀ + normSq x₁ = u) (hr : normSq y₀ + normSq y₁ = u)
    (hu : u ≤ 1 / 2) (hn₀ : normSq n₀ = normSq y₁) (hn₁ : normSq n₁ = normSq y₀)
    (hβ : x₀ = 0 → x₁ = 0 → β = conj z * α)
    (hΓ₀ : conj x₀ * e₀₀ - conj x₁ * e₁₀ = -(conj z * conj n₀ * α))
    (hΓ₁ : conj x₀ * e₀₁ - conj x₁ * e₁₁ = -(conj z * conj n₁ * α))
    (hΔ₀ : y₀ * e₀₀ + y₁ * e₀₁ = -(z * conj x₁ * β))
    (hΔ₁ : y₀ * e₁₀ + y₁ * e₁₁ = -(z * conj x₀ * β))
    (hyz : u ^ 2 ≤ 4 * (normSq x₀ * normSq x₁) + 4 * (normSq y₀ * normSq y₁)) :
    0 ≤ normSq α + normSq β + 2 * √2 * (conj α * z * β).re +
      (3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₀) * normSq e₀₀ +
        3 / 8 * (2 - u) * (1 - 2 * normSq x₀) * (1 - 2 * normSq y₁) * normSq e₀₁ +
        (3 / 8 * (2 - u) * (1 - 2 * normSq x₁) * (1 - 2 * normSq y₀) * normSq e₁₀ +
        3 / 8 * (2 - u) * (1 - 2 * normSq x₁) * (1 - 2 * normSq y₁) * normSq e₁₁)) := by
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
    have ht : 0 ≤ 2 - u := by linarith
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
  have hb := pivot_bound p₀ p₁ s₀ s₁ hq hr hu rfl rfl rfl rfl hR0 hS0 hyz
  rw [← hz] at hb
  have h := pivot_form (t := 3 / 8 * (2 - u)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) rfl rfl hR0 hS0 hn₀ hn₁ hΓ₀ hΓ₁ hΔ₀ hΔ₁ hb
  linarith

end QubitMub
