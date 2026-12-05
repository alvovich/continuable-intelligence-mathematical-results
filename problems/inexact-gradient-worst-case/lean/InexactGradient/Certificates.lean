import Mathlib

set_option autoImplicit false

/-!
# Three upper-bound certificates

Purely inner-product form of one step. For vectors `g₀`, `g₁` (gradients) and `d` (direction) and
a real number `Δ` (the scaled decrease `L (f x₀ - f x₁)`), the hypotheses `Step` are the two
interpolation inequalities and the relative error bound. Each certificate gives `ρ ‖g₁‖² ≤ Δ` and,
in the equality case, the vector `g₁` and the inner products.

The certificate of the middle regime is, after a change of the parameter, the one of J. Zhao,
arXiv:2610.00156, Section 4; the multipliers of the outer regimes are those of P. Vernimmen and
F. Glineur, arXiv:2506.17145, Section 2.
-/

namespace InexactGradient

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inequalities satisfied by one step of normalized length `h`. -/
structure Step (δ h : ℝ) (g₀ g₁ d : E) (Δ : ℝ) : Prop where
  fwd : h * ⟪g₁, d⟫ + ‖g₀ - g₁‖ ^ 2 / 2 ≤ Δ
  bwd : -(h * ⟪g₀, d⟫) + ‖g₀ - g₁‖ ^ 2 / 2 ≤ -Δ
  err : ‖d - g₀‖ ^ 2 ≤ δ ^ 2 * ‖g₀‖ ^ 2

/-- The worst-case geometry: `g₁` is a combination of `g₀` and the error, the error is maximal, and
its inner product with `g₀` is prescribed. -/
structure Shape (δ α β ξ : ℝ) (g₀ g₁ d : E) : Prop where
  final : g₁ = α • g₀ + β • (d - g₀)
  err : ‖d - g₀‖ ^ 2 = δ ^ 2 * ‖g₀‖ ^ 2
  inner : ⟪g₀, d - g₀⟫ = ξ * ‖g₀‖ ^ 2

section Scalars

variable (g₀ g₁ e : E)

theorem norm_sub_sq_expand : ‖g₀ - g₁‖ ^ 2 = ‖g₀‖ ^ 2 - 2 * ⟪g₀, g₁⟫ + ‖g₁‖ ^ 2 := by
  rw [norm_sub_sq_real]

theorem norm_comb_sq (a b c : ℝ) :
    ‖a • g₁ + b • g₀ + c • e‖ ^ 2 = a ^ 2 * ‖g₁‖ ^ 2 + b ^ 2 * ‖g₀‖ ^ 2 + c ^ 2 * ‖e‖ ^ 2 +
      2 * a * b * ⟪g₀, g₁⟫ + 2 * a * c * ⟪g₁, e⟫ + 2 * b * c * ⟪g₀, e⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq g₁,
    ← real_inner_self_eq_norm_sq g₀, ← real_inner_self_eq_norm_sq e]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm g₀ g₁, real_inner_comm g₁ e, real_inner_comm g₀ e]
  ring

end Scalars

/-- Left regime: `h (1 + δ) ≤ 3 / 2`. -/
theorem left_bound {δ h Δ : ℝ} {g₀ g₁ d : E} (hδ : 0 < δ) (hh : 0 < h)
    (hl : h * (1 + δ) ≤ 3 / 2) (H : Step δ h g₀ g₁ d Δ) : h * (1 - δ) * ‖g₁‖ ^ 2 ≤ Δ ∧
      (h * (1 + δ) < 3 / 2 → Δ = h * (1 - δ) * ‖g₁‖ ^ 2 → Shape δ 1 0 (-δ) g₀ g₁ d) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = g₀ + e := ⟨d - g₀, by abel⟩
  obtain ⟨p, rfl⟩ : ∃ p, g₁ = g₀ + p := ⟨g₁ - g₀, by abel⟩
  obtain ⟨h1, h2, h3⟩ := H
  have e1 : g₀ - (g₀ + p) = -p := by abel
  have e2 : g₀ + e - g₀ = e := by abel
  rw [e1, norm_neg] at h1 h2
  rw [e2] at h3
  have key : Δ - h * (1 - δ) * ‖g₀ + p‖ ^ 2 =
      2 * (Δ - h * ⟪g₀ + p, g₀ + e⟫ - ‖p‖ ^ 2 / 2) + (-Δ + h * ⟪g₀, g₀ + e⟫ - ‖p‖ ^ 2 / 2) +
      h / (2 * δ) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖e‖ ^ 2) +
      h / (2 * δ) * ‖(2 * δ) • p + δ • g₀ + (1 : ℝ) • e‖ ^ 2 +
      (3 / 2 - h * (1 + δ)) * ‖p‖ ^ 2 := by
    rw [norm_comb_sq, norm_add_sq_real]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm g₀ p]
    field_simp
    ring
  have hc : 0 < h / (2 * δ) := by positivity
  have p1 := mul_nonneg hc.le (sub_nonneg.2 h3)
  have p2 : 0 ≤ h / (2 * δ) * ‖(2 * δ) • p + δ • g₀ + (1 : ℝ) • e‖ ^ 2 := by positivity
  have p3 : 0 ≤ (3 / 2 - h * (1 + δ)) * ‖p‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
  refine ⟨by linarith, fun hlt heq => ?_⟩
  have q1 : h / (2 * δ) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖e‖ ^ 2) = 0 := by linarith
  have q2 : h / (2 * δ) * ‖(2 * δ) • p + δ • g₀ + (1 : ℝ) • e‖ ^ 2 = 0 := by linarith
  have q3 : (3 / 2 - h * (1 + δ)) * ‖p‖ ^ 2 = 0 := by linarith
  have hp : p = 0 := by
    rcases mul_eq_zero.1 q3 with h' | h'
    · linarith
    · simpa using h'
  subst hp
  have he : e = -(δ • g₀) := by
    rcases mul_eq_zero.1 q2 with h' | h'
    · exact absurd h' hc.ne'
    · have h'' : δ • g₀ + e = 0 := by simpa using h'
      exact eq_neg_of_add_eq_zero_right h''
  refine ⟨by simp, ?_, ?_⟩
  · rw [e2]
    rcases mul_eq_zero.1 q1 with h' | h'
    · exact absurd h' hc.ne'
    · linarith
  · rw [e2, he, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring

/-- Right regime: `τ = h (1 + δ) - 1` with `1 + h δ τ ≤ 2 τ`. -/
theorem right_bound {δ h τ Δ : ℝ} {g₀ g₁ d : E} (hδ : 0 < δ) (hh : 0 < h) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτh : τ = h * (1 + δ) - 1) (hr : 1 + h * δ * τ ≤ 2 * τ) (H : Step δ h g₀ g₁ d Δ) :
    (1 - τ ^ 2) / (2 * τ ^ 2) * ‖g₁‖ ^ 2 ≤ Δ ∧
      (1 + h * δ * τ < 2 * τ → Δ = (1 - τ ^ 2) / (2 * τ ^ 2) * ‖g₁‖ ^ 2 →
        Shape δ (-τ) 0 δ g₀ g₁ d) := by
  obtain ⟨q, rfl⟩ : ∃ q, d = g₀ + (δ • g₀ + q) := ⟨d - g₀ - δ • g₀, by abel⟩
  obtain ⟨p, rfl⟩ : ∃ p, g₁ = -(τ • g₀) + p := ⟨g₁ + τ • g₀, by abel⟩
  obtain ⟨h1, h2, h3⟩ := H
  have e2 : g₀ + (δ • g₀ + q) - g₀ = δ • g₀ + q := by abel
  rw [e2] at h3
  have key : Δ - (1 - τ ^ 2) / (2 * τ ^ 2) * ‖-(τ • g₀) + p‖ ^ 2 =
      (1 / τ) * (Δ - h * ⟪-(τ • g₀) + p, g₀ + (δ • g₀ + q)⟫ - ‖g₀ - (-(τ • g₀) + p)‖ ^ 2 / 2) +
      ((1 - τ) / τ) * (-Δ + h * ⟪g₀, g₀ + (δ • g₀ + q)⟫ - ‖g₀ - (-(τ • g₀) + p)‖ ^ 2 / 2) +
      h / (2 * δ * τ) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖δ • g₀ + q‖ ^ 2) +
      h / (2 * δ * τ) * ‖q + δ • p‖ ^ 2 +
      (2 * τ - 1 - h * δ * τ) / (2 * τ ^ 2) * ‖p‖ ^ 2 := by
    have n1 : ‖-(τ • g₀) + p‖ ^ 2 = τ ^ 2 * ‖g₀‖ ^ 2 - 2 * τ * ⟪g₀, p⟫ + ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, norm_neg, norm_smul, inner_neg_left, real_inner_smul_left, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    have n2 : ‖g₀ - (-(τ • g₀) + p)‖ ^ 2 =
        (1 + τ) ^ 2 * ‖g₀‖ ^ 2 - 2 * (1 + τ) * ⟪g₀, p⟫ + ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real, n1, inner_add_right, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have n3 : ‖δ • g₀ + q‖ ^ 2 = δ ^ 2 * ‖g₀‖ ^ 2 + 2 * δ * ⟪g₀, q⟫ + ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have n4 : ‖q + δ • p‖ ^ 2 = ‖q‖ ^ 2 + 2 * δ * ⟪p, q⟫ + δ ^ 2 * ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm p q]
      ring
    rw [n1, n2, n3, n4]
    simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm g₀ p]
    subst hτh
    field_simp
    ring
  have hc : 0 < h / (2 * δ * τ) := by positivity
  have k1 : 0 ≤ (1 / τ) * (Δ - h * ⟪-(τ • g₀) + p, g₀ + (δ • g₀ + q)⟫ -
      ‖g₀ - (-(τ • g₀) + p)‖ ^ 2 / 2) := mul_nonneg (by positivity) (by linarith)
  have k2 : 0 ≤ ((1 - τ) / τ) * (-Δ + h * ⟪g₀, g₀ + (δ • g₀ + q)⟫ -
      ‖g₀ - (-(τ • g₀) + p)‖ ^ 2 / 2) :=
    mul_nonneg (div_nonneg (by linarith) hτ.le) (by linarith)
  have p1 := mul_nonneg hc.le (sub_nonneg.2 h3)
  have p2 : 0 ≤ h / (2 * δ * τ) * ‖q + δ • p‖ ^ 2 := by positivity
  have p3 : 0 ≤ (2 * τ - 1 - h * δ * τ) / (2 * τ ^ 2) * ‖p‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)
  refine ⟨by linarith, fun hlt heq => ?_⟩
  have q1 : h / (2 * δ * τ) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖δ • g₀ + q‖ ^ 2) = 0 := by linarith
  have q2 : h / (2 * δ * τ) * ‖q + δ • p‖ ^ 2 = 0 := by linarith
  have q3 : (2 * τ - 1 - h * δ * τ) / (2 * τ ^ 2) * ‖p‖ ^ 2 = 0 := by linarith
  have hp : p = 0 := by
    rcases mul_eq_zero.1 q3 with h' | h'
    · have : 0 < (2 * τ - 1 - h * δ * τ) / (2 * τ ^ 2) := div_pos (by linarith) (by positivity)
      exact absurd h' this.ne'
    · simpa using h'
  subst hp
  have hq : q = 0 := by
    rcases mul_eq_zero.1 q2 with h' | h'
    · exact absurd h' hc.ne'
    · simpa using h'
  subst hq
  refine ⟨by simp, ?_, ?_⟩
  · simp [norm_smul, mul_pow]
  · simp [real_inner_smul_right]

/-- The middle regime in the parameter `u`: the final objective is
`ρ = c u (2 - u - c u²) / (2 (1 - c u))` with `c = 1 - δ²`, at the stepsize
`h = u (2 - u - c u²) / (1 - c u²)`. -/
theorem middle_bound {δ u c h Δ : ℝ} {g₀ g₁ d : E} (hc : c = 1 - δ ^ 2) (hu : 0 < u) (hu1 : u < 1)
    (hcu : c * u < 1)
    (hh : h * (1 - c * u ^ 2) = u * (2 - u - c * u ^ 2)) (H : Step δ h g₀ g₁ d Δ) :
    c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u)) * ‖g₁‖ ^ 2 ≤ Δ ∧
      (Δ = c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u)) * ‖g₁‖ ^ 2 →
        (1 - c * u ^ 2) • g₁ = (1 - u) • g₀ - u • (d - g₀) ∧
        ‖d - g₀‖ ^ 2 = δ ^ 2 * ‖g₀‖ ^ 2 ∧
        (⟪g₀, d - g₀⟫ + δ ^ 2 * ‖g₀‖ ^ 2) *
            ((1 - u - c * u ^ 2 * (1 - c * u)) + (1 - u)) =
          -(c * (1 - u - c * u ^ 2 * (1 - c * u)) * ‖g₀‖ ^ 2)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = g₀ + e := ⟨d - g₀, by abel⟩
  obtain ⟨h1, h2, h3⟩ := H
  have e2 : g₀ + e - g₀ = e := by abel
  rw [e2] at h3 ⊢
  have hs : 0 < 1 - c * u ^ 2 := by nlinarith
  have hm : 0 < 2 - u - c * u ^ 2 := by linarith
  have hd : 0 < 1 - c * u := by linarith
  have hne := norm_comb_sq g₀ g₁ e (1 - c * u ^ 2) (-(1 - u)) u
  have key : 2 * u * (1 - c * u) * (1 - c * u ^ 2) * Δ -
        c * u ^ 2 * (2 - u - c * u ^ 2) * (1 - c * u ^ 2) * ‖g₁‖ ^ 2 =
      2 * (1 - c * u ^ 2) ^ 2 * (Δ - h * ⟪g₁, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2) +
      2 * (1 - u) * (1 - c * u ^ 2) * (-Δ + h * ⟪g₀, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2) +
      u ^ 2 * (2 - u - c * u ^ 2) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖e‖ ^ 2) +
      (2 - u - c * u ^ 2) *
        ‖(1 - c * u ^ 2) • g₁ + (-(1 - u)) • g₀ + u • e‖ ^ 2 := by
    rw [hne, norm_sub_sq_expand, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm g₀ g₁]
    have hcc : δ ^ 2 = 1 - c := by linarith
    rw [hcc]
    linear_combination (2 * (1 - c * u ^ 2) * (⟪g₀, g₁⟫ + ⟪g₁, e⟫) -
      2 * (1 - u) * (‖g₀‖ ^ 2 + ⟪g₀, e⟫)) * hh
  have p0 : 0 ≤ 2 * (1 - c * u ^ 2) ^ 2 * (Δ - h * ⟪g₁, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2) :=
    mul_nonneg (by positivity) (by linarith)
  have p1 : 0 ≤ 2 * (1 - u) * (1 - c * u ^ 2) *
      (-Δ + h * ⟪g₀, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2) :=
    mul_nonneg (mul_nonneg (by linarith) hs.le) (by linarith)
  have p2 : 0 ≤ u ^ 2 * (2 - u - c * u ^ 2) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖e‖ ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have p3 : 0 ≤ (2 - u - c * u ^ 2) *
      ‖(1 - c * u ^ 2) • g₁ + (-(1 - u)) • g₀ + u • e‖ ^ 2 := by positivity
  have hK : 0 < 2 * u * (1 - c * u) * (1 - c * u ^ 2) := by positivity
  have hfac : 2 * u * (1 - c * u) * (1 - c * u ^ 2) *
      (Δ - c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u)) * ‖g₁‖ ^ 2) =
      2 * u * (1 - c * u) * (1 - c * u ^ 2) * Δ -
        c * u ^ 2 * (2 - u - c * u ^ 2) * (1 - c * u ^ 2) * ‖g₁‖ ^ 2 := by
    have hcan : 2 * (1 - c * u) * (c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u))) =
        c * u * (2 - u - c * u ^ 2) := mul_div_cancel₀ _ (by positivity)
    linear_combination (-(u * (1 - c * u ^ 2) * ‖g₁‖ ^ 2)) * hcan
  refine ⟨?_, fun heq => ?_⟩
  · have : 0 ≤ 2 * u * (1 - c * u) * (1 - c * u ^ 2) *
        (Δ - c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u)) * ‖g₁‖ ^ 2) := by
      rw [hfac]; linarith
    have := (mul_nonneg_iff_of_pos_left hK).1 this
    linarith
  · have h0 : 2 * u * (1 - c * u) * (1 - c * u ^ 2) * Δ -
        c * u ^ 2 * (2 - u - c * u ^ 2) * (1 - c * u ^ 2) * ‖g₁‖ ^ 2 = 0 := by
      rw [← hfac, heq]; ring
    have z0 : Δ - h * ⟪g₁, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2 = 0 := by
      have : 2 * (1 - c * u ^ 2) ^ 2 * (Δ - h * ⟪g₁, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have z1 : -Δ + h * ⟪g₀, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2 = 0 := by
      have : 2 * (1 - u) * (1 - c * u ^ 2) *
          (-Δ + h * ⟪g₀, g₀ + e⟫ - ‖g₀ - g₁‖ ^ 2 / 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left
        (mul_pos (mul_pos two_pos (by linarith)) hs).ne'
    have z2 : δ ^ 2 * ‖g₀‖ ^ 2 - ‖e‖ ^ 2 = 0 := by
      have : u ^ 2 * (2 - u - c * u ^ 2) * (δ ^ 2 * ‖g₀‖ ^ 2 - ‖e‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have z3 : (1 - c * u ^ 2) • g₁ + (-(1 - u)) • g₀ + u • e = 0 := by
      have : (2 - u - c * u ^ 2) *
          ‖(1 - c * u ^ 2) • g₁ + (-(1 - u)) • g₀ + u • e‖ ^ 2 = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hm.ne'
      simpa using this
    have hg : (1 - c * u ^ 2) • g₁ = (1 - u) • g₀ - u • e := by
      rw [← sub_eq_zero, ← z3, neg_smul]
      abel
    refine ⟨hg, by linarith, ?_⟩
    have hC : (1 - c * u ^ 2) * ⟪g₀, g₁⟫ = (1 - u) * ‖g₀‖ ^ 2 - u * ⟪g₀, e⟫ := by
      rw [← real_inner_smul_right, hg, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hV : (1 - c * u ^ 2) * ⟪g₁, e⟫ = (1 - u) * ⟪g₀, e⟫ - u * ‖e‖ ^ 2 := by
      rw [← real_inner_smul_left, hg, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hJ : (1 - c * u ^ 2) ^ 2 * ‖g₁‖ ^ 2 =
        (1 - u) ^ 2 * ‖g₀‖ ^ 2 - 2 * u * (1 - u) * ⟪g₀, e⟫ + u ^ 2 * ‖e‖ ^ 2 := by
      have := norm_sub_sq_real ((1 - u) • g₀) (u • e)
      rw [← hg, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right] at this
      rw [this]; ring
    have hE : ‖e‖ ^ 2 = δ ^ 2 * ‖g₀‖ ^ 2 := by linarith
    have hsum : h * (‖g₀‖ ^ 2 + ⟪g₀, e⟫ - ⟪g₀, g₁⟫ - ⟪g₁, e⟫) =
        ‖g₀‖ ^ 2 - 2 * ⟪g₀, g₁⟫ + ‖g₁‖ ^ 2 := by
      rw [inner_add_right, norm_sub_sq_expand, real_inner_comm g₀ g₁] at z0
      rw [inner_add_right, norm_sub_sq_expand, real_inner_self_eq_norm_sq] at z1
      linarith
    have hmul : (1 - c * u ^ 2) ^ 2 * (h * (‖g₀‖ ^ 2 + ⟪g₀, e⟫ - ⟪g₀, g₁⟫ - ⟪g₁, e⟫)) =
        (1 - c * u ^ 2) ^ 2 * (‖g₀‖ ^ 2 - 2 * ⟪g₀, g₁⟫ + ‖g₁‖ ^ 2) := by rw [hsum]
    have hcc : δ ^ 2 = 1 - c := by linarith
    rw [hE] at hV hJ
    rw [hcc] at hV hJ ⊢
    have hfin : u ^ 2 * ((⟪g₀, e⟫ + (1 - c) * ‖g₀‖ ^ 2) *
            ((1 - u - c * u ^ 2 * (1 - c * u)) + (1 - u)) +
          c * (1 - u - c * u ^ 2 * (1 - c * u)) * ‖g₀‖ ^ 2) = 0 := by
      linear_combination hmul -
        (1 - c * u ^ 2) * (‖g₀‖ ^ 2 + ⟪g₀, e⟫ - ⟪g₀, g₁⟫ - ⟪g₁, e⟫) * hh -
        (2 * (1 - c * u ^ 2) - u * (2 - u - c * u ^ 2)) * hC +
        u * (2 - u - c * u ^ 2) * hV + hJ
    have := (mul_eq_zero.1 hfin).resolve_left (by positivity)
    linarith

end InexactGradient
