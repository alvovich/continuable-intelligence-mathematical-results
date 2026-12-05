import Mathlib

/-!
# The choice of the scale

Inequalities between real numbers: the scale and the height of the table are chosen.
-/

set_option autoImplicit false

namespace GolombRuler

/-- The scale of the table. -/
noncomputable def scale (γ μ β k r : ℝ) : ℝ := γ * μ / (β * (k * r))

section Scale

variable {γ μ β k r : ℝ}

theorem scale_pos (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    0 < scale γ μ β k r := by
  unfold scale
  positivity

theorem scale_mul (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β) (hk : 1 ≤ k) (hr : 1 ≤ r) {c : ℝ} :
    scale γ μ β k r * (c * β / μ * (k * r) / γ) = c := by
  unfold scale
  field_simp

theorem gain_le (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (k - γ) * (scale γ μ β k r * β) + γ ≤ γ * (1 + μ / r) := by
  have h1 : scale γ μ β k r * β = γ * μ / (k * r) := by
    unfold scale
    field_simp
  rw [h1]
  have h2 : (k - γ) * (γ * μ / (k * r)) ≤ k * (γ * μ / (k * r)) := by
    gcongr
    linarith
  have h3 : k * (γ * μ / (k * r)) = γ * (μ / r) := by
    field_simp
  rw [h3] at h2
  linarith

theorem le_gain (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β) (hk : γ ≤ k) (hr : 1 ≤ r) :
    γ ≤ (k - γ) * (scale γ μ β k r * β) + γ := by
  have h1 := scale_pos hγ hμ hβ (hγ.trans hk) hr
  have h2 : 0 ≤ (k - γ) * (scale γ μ β k r * β) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

end Scale

/-- The gap: from the inequality of a gap to the bound. -/
theorem gap_real {γ μ β k r Y b c D g : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β) (hk : γ ≤ k)
    (hr : 1 ≤ r) (hrk : r ^ 2 = k) (hc : 0 < c) (hμ2 : μ ^ 2 = β * c) (hY : 0 ≤ Y)
    (hD : D ≤ (k ^ 2 - b * (k * r)) / γ) (hYg : Y = D + 2 - g)
    (key : scale γ μ β k r * k ^ 2 ≤
      ((k - γ) * (scale γ μ β k r * β) + γ) * (Y * scale γ μ β k r + c)) :
    g ≤ (2 * μ - b) * (k * r) / γ + 2 := by
  have hk1 : 1 ≤ k := hγ.trans hk
  have hs := scale_pos hγ hμ hβ hk1 hr
  have hgain := gain_le hγ hμ hβ hk1 hr
  have hγ0 : 0 < γ := by linarith
  have hK : 0 < k * r := by positivity
  have hcs : scale γ μ β k r * (μ * (k * r) / γ) = c := by
    have := scale_mul (c := c) hγ hμ hβ hk1 hr
    have e : c * β / μ = μ := by
      rw [div_eq_iff hμ.ne']
      linarith
    rwa [e] at this
  set s := scale γ μ β k r
  have h1 : s * k ^ 2 ≤ s * (γ * (1 + μ / r) * (Y + μ * (k * r) / γ)) := by
    calc s * k ^ 2 ≤ ((k - γ) * (s * β) + γ) * (Y * s + c) := key
      _ ≤ γ * (1 + μ / r) * (Y * s + c) := by gcongr
      _ = s * (γ * (1 + μ / r) * (Y + μ * (k * r) / γ)) := by
          rw [← hcs]
          ring
  have h2 : k ^ 2 ≤ γ * (1 + μ / r) * (Y + μ * (k * r) / γ) := le_of_mul_le_mul_left h1 hs
  have h3 : γ * (1 + μ / r) * (Y + μ * (k * r) / γ) = (1 + μ / r) * (γ * Y + μ * (k * r)) := by
    field_simp
  rw [h3] at h2
  have hu : 0 < μ / r := by positivity
  have hZ : 0 ≤ γ * Y + μ * (k * r) := by positivity
  have h4 : k ^ 2 * (1 - μ / r) ≤ γ * Y + μ * (k * r) := by
    rcases le_total (μ / r) 1 with hle | hle
    · calc k ^ 2 * (1 - μ / r) ≤ (1 + μ / r) * (γ * Y + μ * (k * r)) * (1 - μ / r) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = (γ * Y + μ * (k * r)) - (μ / r) ^ 2 * (γ * Y + μ * (k * r)) := by ring
        _ ≤ _ := by
            have : 0 ≤ (μ / r) ^ 2 * (γ * Y + μ * (k * r)) := by positivity
            linarith
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hZ
  have h5 : k ^ 2 * (μ / r) = μ * (k * r) := by
    rw [← hrk]
    field_simp
  have h6 : γ * D ≤ k ^ 2 - b * (k * r) := by
    rw [le_div_iff₀ hγ0] at hD
    linarith
  have h7 : γ * g ≤ (2 * μ - b) * (k * r) + γ * 2 := by
    rw [hYg] at h4
    nlinarith
  have h8 : g * γ ≤ ((2 * μ - b) * (k * r) / γ + 2) * γ := by
    rw [add_mul, div_mul_cancel₀ _ hγ0.ne']
    linarith
  exact le_of_mul_le_mul_right h8 hγ0

/-- A short interval contains few elements. -/
theorem short_real {γ μ β k r Z c : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β) (hk : γ ≤ k)
    (hr : 1 ≤ r) (hrk : r ^ 2 = k) (hZ : 0 ≤ Z) (hZc : Z ≤ c)
    (key : scale γ μ β k r * k ^ 2 ≤ ((k - γ) * (scale γ μ β k r * β) + γ) * Z) :
    r ≤ β / μ * (1 + μ) * c := by
  have hk1 : 1 ≤ k := hγ.trans hk
  have hgain := gain_le hγ hμ hβ hk1 hr
  have hγ0 : 0 < γ := by linarith
  have h1 : scale γ μ β k r * k ^ 2 ≤ γ * (1 + μ) * c := by
    refine key.trans ?_
    have h2 : μ / r ≤ μ := div_le_self hμ.le hr
    calc ((k - γ) * (scale γ μ β k r * β) + γ) * Z ≤ γ * (1 + μ / r) * Z := by gcongr
      _ ≤ γ * (1 + μ) * c := by gcongr
  have h3 : scale γ μ β k r * k ^ 2 = γ * (r * μ / β) := by
    unfold scale
    rw [← hrk]
    field_simp
  rw [h3, mul_assoc] at h1
  have h4 : r * μ / β ≤ (1 + μ) * c := le_of_mul_le_mul_left h1 hγ0
  rw [div_le_iff₀ hβ] at h4
  have h5 : r * μ ≤ β / μ * (1 + μ) * c * μ := by
    have : β / μ * (1 + μ) * c * μ = (1 + μ) * c * β := by field_simp
    rw [this]
    exact h4
  exact le_of_mul_le_mul_right h5 hμ

/-- The scale is removed from the inequality of a cut. -/
theorem cut_scale {γ μ k ℓ N D b K q u Q ε θ G : ℝ} (hγ0 : 0 < γ) (hμ : 0 < μ) (hε0 : 0 < ε)
    (hK0 : 0 < K) (hq0 : 0 ≤ q) (hu0 : 0 < u) (hQ0 : 0 ≤ Q) (hD : 0 ≤ D) (hN0 : 0 ≤ N)
    (hN : γ * N ≤ k ^ 2 - b * K + γ) (hgain : G ≤ γ * (1 + u)) (hgain' : γ ≤ G)
    (h2 : (k + θ * ℓ) ^ 2 ≤ G * (N + μ * K / γ + Q * (q * N - D + ε * K / γ))) :
    (k + θ * ℓ) ^ 2 + Q * (γ * D) ≤
      (1 + u) * ((k ^ 2 - b * K + γ) + μ * K + Q * (q * (k ^ 2 - b * K + γ) + ε * K)) := by
  have h3 : γ * (k + θ * ℓ) ^ 2 ≤
      G * (γ * N + μ * K + Q * (q * (γ * N) + ε * K)) - G * (Q * (γ * D)) := by
    have h3a := mul_le_mul_of_nonneg_left h2 hγ0.le
    refine h3a.trans (le_of_eq ?_)
    have e1 : γ * (μ * K / γ) = μ * K := mul_div_cancel₀ _ hγ0.ne'
    have e2 : γ * (ε * K / γ) = ε * K := mul_div_cancel₀ _ hγ0.ne'
    linear_combination G * e1 + G * Q * e2
  have hP1 : 0 ≤ γ * N + μ * K + Q * (q * (γ * N) + ε * K) := by positivity
  have hP2 : γ * N + μ * K + Q * (q * (γ * N) + ε * K) ≤
      (k ^ 2 - b * K + γ) + μ * K + Q * (q * (k ^ 2 - b * K + γ) + ε * K) := by
    have e1 := mul_le_mul_of_nonneg_left hN hq0
    have e2 : Q * (q * (γ * N) + ε * K) ≤ Q * (q * (k ^ 2 - b * K + γ) + ε * K) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ0
    linarith
  have h4 : G * (γ * N + μ * K + Q * (q * (γ * N) + ε * K)) ≤
      γ * (1 + u) * ((k ^ 2 - b * K + γ) + μ * K + Q * (q * (k ^ 2 - b * K + γ) + ε * K)) :=
    (mul_le_mul_of_nonneg_right hgain hP1).trans
      (mul_le_mul_of_nonneg_left hP2 (by positivity))
  have h5 : γ * (Q * (γ * D)) ≤ G * (Q * (γ * D)) :=
    mul_le_mul_of_nonneg_right hgain' (by positivity)
  have h6 : γ * ((k + θ * ℓ) ^ 2 + Q * (γ * D)) ≤ γ * ((1 + u) *
      ((k ^ 2 - b * K + γ) + μ * K + Q * (q * (k ^ 2 - b * K + γ) + ε * K))) := by
    linarith
  exact le_of_mul_le_mul_left h6 hγ0

/-- The main term of the inequality of a cut. -/
theorem cut_main {γ μ k b K u : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (hk1 : 1 ≤ k) (hu1 : u ≤ μ)
    (huK : u * K = μ * k) (hukk : u * k ^ 2 = μ * K) :
    (1 + u) * ((k ^ 2 - b * K + γ) + μ * K) ≤
      k ^ 2 + ((2 * μ - b) * K + (γ + μ * (μ + |b|) + μ * γ) * k) := by
  have hb := neg_abs_le b
  have e : (1 + u) * ((k ^ 2 - b * K + γ) + μ * K) =
      k ^ 2 + (2 * μ - b) * K + (μ - b) * (μ * k) + γ + u * γ := by
    linear_combination hukk + (μ - b) * huK
  rw [e]
  have hμk : 0 ≤ μ * k := by positivity
  have e1 : (μ - b) * (μ * k) ≤ (μ + |b|) * (μ * k) :=
    mul_le_mul_of_nonneg_right (by linarith) hμk
  have e2 : γ ≤ γ * k := le_mul_of_one_le_right (by linarith) hk1
  have e3 : u * γ ≤ μ * (γ * k) :=
    (mul_le_mul_of_nonneg_right hu1 (by linarith)).trans (mul_le_mul_of_nonneg_left e2 hμ.le)
  linarith

/-- The secondary term of the inequality of a cut. -/
theorem cut_second {γ μ k ℓ b K q u ε : ℝ} (hγ : 1 ≤ γ) (hε0 : 0 < ε) (hk1 : 1 ≤ k)
    (hkK : k ≤ K) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqk : q * k = ℓ) (hu0 : 0 < u) (hu1 : u ≤ μ)
    (hukk : u * k ^ 2 = μ * K) :
    (1 + u) * (q * (k ^ 2 - b * K + γ) + ε * K) ≤
      ℓ * k + (μ + (1 + μ) * (|b| + γ + ε)) * K := by
  have hK0 : 0 ≤ K := by linarith
  have hb0 := abs_nonneg b
  have e1 : q * (k ^ 2 - b * K + γ) ≤ ℓ * k + (|b| + γ) * K := by
    have h9 : -b * K ≤ |b| * K := mul_le_mul_of_nonneg_right (neg_le_abs b) hK0
    have h10 : γ ≤ γ * K := le_mul_of_one_le_right (by linarith) (by linarith)
    have h11 : 0 ≤ |b| * K + γ * K := by positivity
    have e2 : q * (-b * K + γ) ≤ 1 * (|b| * K + γ * K) :=
      (mul_le_mul_of_nonneg_left (by linarith) hq0).trans
        (mul_le_mul_of_nonneg_right hq1 h11)
    have e3 : q * k ^ 2 = ℓ * k := by rw [← hqk]; ring
    linarith
  have e2 : u * (ℓ * k) ≤ μ * K := by
    rw [← hukk, ← hqk]
    have : q * k * k ≤ k ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq1 (sq_nonneg k)
      linarith
    exact mul_le_mul_of_nonneg_left this hu0.le
  have h12 : 0 ≤ (|b| + γ + ε) * K := by positivity
  have e3 : u * ((|b| + γ + ε) * K) ≤ μ * ((|b| + γ + ε) * K) :=
    mul_le_mul_of_nonneg_right hu1 h12
  calc (1 + u) * (q * (k ^ 2 - b * K + γ) + ε * K)
      ≤ (1 + u) * ((ℓ * k + (|b| + γ) * K) + ε * K) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = ℓ * k + (|b| + γ + ε) * K + (u * (ℓ * k) + u * ((|b| + γ + ε) * K)) := by ring
    _ ≤ _ := by linarith

/-- The terms of the inequality of a cut are collected. -/
theorem cut_finish {k ℓ θ Q x u a b E F : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hQ : Q = 2 * θ + θ ^ 2) (hx : 0 ≤ x) (hF : 0 ≤ F)
    (h6 : (k + θ * ℓ) ^ 2 + Q * x ≤ (1 + u) * (a + Q * b))
    (h7 : (1 + u) * a ≤ k ^ 2 + E) (h8 : (1 + u) * b ≤ ℓ * k + F) :
    2 * θ * x ≤ E + θ ^ 2 * (ℓ * (k - ℓ)) + 3 * θ * F := by
  have hθ2 : θ ^ 2 ≤ θ := by
    rw [sq]
    exact mul_le_of_le_one_left hθ0 hθ1
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have h8' := mul_le_mul_of_nonneg_left h8 hQ0
  have e : (k + θ * ℓ) ^ 2 = k ^ 2 + Q * (ℓ * k) - θ ^ 2 * (ℓ * (k - ℓ)) := by
    rw [hQ]
    ring
  have h9 : Q * x ≤ E + θ ^ 2 * (ℓ * (k - ℓ)) + Q * F := by
    rw [e] at h6
    linarith
  have h10 : 2 * θ * x ≤ Q * x :=
    mul_le_mul_of_nonneg_right (by rw [hQ]; linarith [sq_nonneg θ]) hx
  have h11 : Q * F ≤ 3 * θ * F := mul_le_mul_of_nonneg_right (by rw [hQ]; linarith) hF
  linarith

/-- The cut: from the inequality of a cut to a bound with a free parameter. -/
theorem cut_real {γ μ β α υ k r ℓ N N₀ b θ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (hβ : 0 < β)
    (hα : 0 < α) (hυ : 0 < υ) (hk : γ ≤ k) (hr : 1 ≤ r) (hrk : r ^ 2 = k) (hμ2 : μ ^ 2 = α * β)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ k) (hN0 : 0 ≤ N) (hN : γ * N ≤ k ^ 2 - b * (k * r) + γ)
    (hD : 0 ≤ ℓ / k * N - N₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (key : scale γ μ β k r * (k + θ * ℓ) ^ 2 ≤ ((k - γ) * (scale γ μ β k r * β) + γ) *
      (N * scale γ μ β k r + α +
        (2 * θ + θ ^ 2) * (N₀ * scale γ μ β k r + α + υ))) :
    2 * θ * (γ * (ℓ / k * N - N₀)) ≤ (2 * μ - b) * (k * r) +
      (γ + μ * (μ + |b|) + μ * γ) * k + θ ^ 2 * (ℓ * (k - ℓ)) +
        3 * θ * ((μ + (1 + μ) * (|b| + γ + (α + υ) * β / μ)) * (k * r)) := by
  have hk1 : 1 ≤ k := hγ.trans hk
  have hk0 : 0 < k := by linarith
  have hr0 : 0 < r := by linarith
  have hs := scale_pos hγ hμ hβ hk1 hr
  have hgain := gain_le hγ hμ hβ hk1 hr
  have hgain' := le_gain hγ hμ hβ hk hr
  have hγ0 : 0 < γ := by linarith
  have hαs : scale γ μ β k r * (μ * (k * r) / γ) = α := by
    have := scale_mul (c := α) hγ hμ hβ hk1 hr
    have e : α * β / μ = μ := by
      rw [div_eq_iff hμ.ne']
      linarith
    rwa [e] at this
  have hεs := scale_mul (c := α + υ) hγ hμ hβ hk1 hr
  have hε0 : 0 < (α + υ) * β / μ := by positivity
  have hq0 : 0 ≤ ℓ / k := by positivity
  have hq1 : ℓ / k ≤ 1 := (div_le_one hk0).2 hℓ
  have hqk : ℓ / k * k = ℓ := div_mul_cancel₀ ℓ hk0.ne'
  have hu0 : 0 < μ / r := by positivity
  have hu1 : μ / r ≤ μ := div_le_self hμ.le hr
  have hur : μ / r * r = μ := div_mul_cancel₀ μ hr0.ne'
  have hkK : k ≤ k * r := le_mul_of_one_le_right hk0.le hr
  have hQ0 : 0 ≤ 2 * θ + θ ^ 2 := by positivity
  generalize scale γ μ β k r = s at *
  generalize (α + υ) * β / μ = ε at *
  generalize (k - γ) * (s * β) + γ = G at *
  generalize ℓ / k = q at *
  generalize μ / r = u at *
  have huK : u * (k * r) = μ * k := by rw [← hur]; ring
  have hukk : u * k ^ 2 = μ * (k * r) := by rw [← hur, ← hrk]; ring
  have hK0 : 0 < k * r := by positivity
  generalize k * r = K at *
  obtain ⟨D, hDe⟩ : ∃ D, D = q * N - N₀ := ⟨_, rfl⟩
  have hN₀ : N₀ = q * N - D := by rw [hDe]; ring
  rw [← hDe] at hD ⊢
  have hQ : ∃ Q, Q = 2 * θ + θ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ := hQ
  rw [← hQ] at key hQ0
  have h2 : (k + θ * ℓ) ^ 2 ≤ G * (N + μ * K / γ + Q * (q * N - D + ε * K / γ)) := by
    refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) hs
    have e1 : N * s + α + Q * (N₀ * s + α + υ) =
        s * (N + μ * K / γ + Q * (N₀ + ε * K / γ)) := by
      linear_combination (-1 : ℝ) * hαs - Q * hεs
    rw [e1, hN₀]
    ring
  have h6 := cut_scale hγ0 hμ hε0 hK0 hq0 hu0 hQ0 hD hN0 hN hgain hgain' h2
  have h7 := cut_main (b := b) hγ hμ hk1 hu1 huK hukk
  have h8 := cut_second (b := b) hγ hε0 hk1 hkK hq0 hq1 hqk hu0 hu1 hukk
  have hb0 := abs_nonneg b
  have hF : 0 ≤ (μ + (1 + μ) * (|b| + γ + ε)) * K := by positivity
  have hx : 0 ≤ γ * D := by positivity
  exact cut_finish hθ0 hθ1 hQ hx hF h6 h7 h8

/-- The choice of the parameter. -/
theorem choose_parameter {x M S C : ℝ} (hM : 0 < M)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 2 * θ * x ≤ M + θ ^ 2 * S + 3 * θ * C) :
    x ≤ √(M * S) + M + 3 / 2 * C := by
  rcases le_or_gt M S with hMS | hMS
  · have hS0 : 0 < S := hM.trans_le hMS
    have hθ := h (√(M / S)) (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.2 ((div_le_one hS0).2 hMS))
    have hpos : 0 < √(M / S) := Real.sqrt_pos.2 (by positivity)
    have e1 : √(M / S) ^ 2 * S = M := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have e2 : √(M / S) * √(M * S) = M := by
      rw [← Real.sqrt_mul (by positivity)]
      have : M / S * (M * S) = M ^ 2 := by field_simp
      rw [this, Real.sqrt_sq hM.le]
    have h1 : √(M / S) * x ≤ √(M / S) * (√(M * S) + 3 / 2 * C) := by
      rw [mul_add, e2]
      linarith
    have h2 := le_of_mul_le_mul_left h1 hpos
    linarith
  · have h1 := h 1 zero_le_one le_rfl
    have h2 := Real.sqrt_nonneg (M * S)
    linarith

/-- The product `ℓ (k - ℓ)` for an index near one of the ends. -/
theorem product_le {k ℓ δ : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ k) (h : min ℓ (k - ℓ) ≤ δ * (k + 1)) :
    ℓ * (k - ℓ) ≤ δ * (1 - δ) * k ^ 2 + k := by
  have main : ∀ m : ℝ, 0 ≤ m → 2 * m ≤ k → m ≤ δ * (k + 1) →
      m * (k - m) ≤ δ * (1 - δ) * k ^ 2 + k := by
    intro m hm0 hm hmδ
    have e : m * (k - m) = δ * (1 - δ) * k ^ 2 + (m - δ * k) * (k - m - δ * k) := by ring
    rw [e]
    have hδk : δ * k ≤ 1 / 2 * k := by gcongr
    have h2 : 0 ≤ k - m - δ * k := by linarith
    have h3 : k - m - δ * k ≤ k := by nlinarith
    have h4 : (m - δ * k) * (k - m - δ * k) ≤ 1 * (k - m - δ * k) := by
      gcongr
      linarith
    linarith
  rcases le_total ℓ (k - ℓ) with h1 | h1
  · rw [min_eq_left h1] at h
    exact main ℓ hℓ0 (by linarith) h
  · rw [min_eq_right h1] at h
    have := main (k - ℓ) (by linarith) (by linarith) h
    rw [sub_sub_cancel] at this
    linarith

/-- The bound for the deficit in terms of the square roots. -/
theorem sqrt_bound {k r κ c δ ℓ F : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hrk : r ^ 2 = k) (hc : 0 ≤ c)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ k) (hF0 : 0 ≤ F)
    (hF : F ^ 2 = k ^ 2 * (k * r)) (hS : ℓ * (k - ℓ) ≤ δ * (1 - δ) * k ^ 2 + k) :
    √((max κ 0 * (k * r) + c * k) * (ℓ * (k - ℓ))) ≤
      F * √(δ * (1 - δ)) * √κ + (√κ + √c) * (k * r) := by
  have hk0 : 0 < k := by linarith
  have hr0 : 0 < r := by linarith
  have hκ : √κ = √(max κ 0) := by
    rcases le_total κ 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
    · rw [max_eq_left h]
  rw [hκ]
  set m := max κ 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hδ1 : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0.le (by linarith)
  set e := δ * (1 - δ)
  have hK : k ≤ k * r := by nlinarith
  have hS0 : 0 ≤ ℓ * (k - ℓ) := mul_nonneg hℓ0 (by linarith)
  have hSk : ℓ * (k - ℓ) ≤ k ^ 2 := by nlinarith
  have h1 : (m * (k * r) + c * k) * (ℓ * (k - ℓ)) ≤
      (F * √e * √m) ^ 2 + (√m * (k * r)) ^ 2 + (√c * (k * r)) ^ 2 := by
    have e1 : (F * √e * √m) ^ 2 = k ^ 2 * (k * r) * e * m := by
      rw [mul_pow, mul_pow, hF, Real.sq_sqrt hδ1, Real.sq_sqrt hm0]
    have e2 : (√m * (k * r)) ^ 2 = m * (k * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm0]
    have e3 : (√c * (k * r)) ^ 2 = c * (k * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
    rw [e1, e2, e3]
    have h2 : m * (k * r) * (ℓ * (k - ℓ)) ≤ m * (k * r) * (e * k ^ 2 + k) := by gcongr
    have h3 : m * (k * r) * k ≤ m * (k * r) * (k * r) := by gcongr
    have h4 : c * k * (ℓ * (k - ℓ)) ≤ c * k * k ^ 2 := by gcongr
    have h5 : c * k * k ^ 2 = c * (k * r) ^ 2 := by
      rw [← hrk]
      ring
    nlinarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
  have p1 : 0 ≤ F * √e * √m := by positivity
  have p2 : 0 ≤ √m * (k * r) := by positivity
  have p3 : 0 ≤ √c * (k * r) := by positivity
  nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p2 p3]

/-- The two bounds for the deficits are combined. -/
theorem two_sided {γ F C K q M x : ℝ} (hγ : 1 ≤ γ) (hC : 0 ≤ C) (hK : 1 ≤ K) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (h1 : γ * (q * (M + 1) - (x + 1)) ≤ F + C * K)
    (h2 : γ * ((1 - q) * (M + 1) - (M - x)) ≤ F + C * K) :
    |x - q * M| < F / γ + (C + 2) * K := by
  have hγ0 : 0 < γ := by linarith
  have hCK : 0 ≤ C * K := by positivity
  have up : ∀ y : ℝ, γ * y ≤ F + C * K → y ≤ F / γ + C * K := by
    intro y hy
    have h3 : y ≤ (F + C * K) / γ := by
      rw [le_div_iff₀ hγ0]
      linarith
    have h4 : C * K / γ ≤ C * K := div_le_self hCK hγ
    rw [add_div] at h3
    linarith
  have u1 := up _ h1
  have u2 := up _ h2
  rw [abs_lt]
  constructor <;> linarith

end GolombRuler
