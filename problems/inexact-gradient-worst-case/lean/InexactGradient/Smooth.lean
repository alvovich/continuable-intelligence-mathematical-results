import InexactGradient.Statement
import InexactGradient.Certificates

set_option autoImplicit false

/-!
# Interpolation inequalities of the class

The two-point inequality of convex functions with a Lipschitz gradient, the inequality
`‖∇f(x)‖² ≤ 2 L (f(x) - min f)`, and the passage from an instance to the inequalities `Step`.
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

variable {n : ℕ} {L : ℝ} {f : Space n → ℝ}

/-- The quadratic upper bound of a function with a Lipschitz gradient. -/
theorem SmoothConvex.upper (hf : SmoothConvex L f) (x w : Space n) :
    f (x + w) ≤ f x + ⟪∇ f x, w⟫ + L / 2 * ‖w‖ ^ 2 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • w)) ⟪∇ f (x + t • w), w⟫ t := fun t => by
    have h1 := (hf.differentiable (x + t • w)).hasGradientAt.hasFDerivAt
    exact h1.comp_hasDerivAt t (hline t)
  let g : ℝ → ℝ := fun t => f (x + t • w) - t * ⟪∇ f x, w⟫ - L / 2 * t ^ 2 * ‖w‖ ^ 2
  have hg : ∀ t : ℝ, HasDerivAt g
      (⟪∇ f (x + t • w), w⟫ - ⟪∇ f x, w⟫ - L * t * ‖w‖ ^ 2) t := fun t => by
    have h2 := (((hder t).sub ((hasDerivAt_id t).mul_const ⟪∇ f x, w⟫)).sub
      ((((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const (‖w‖ ^ 2)))
    refine h2.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, one_mul]
    ring
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hg t).deriv, ← inner_sub_left]
    have h3 := real_inner_le_norm (∇ f (x + t • w) - ∇ f x) w
    have h4 := hf.lipschitz (x + t • w) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h4
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_right h4 (norm_nonneg w)]
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, one_smul, zero_smul, add_zero] at h01
  linarith

/-- Convexity along the gradient. -/
theorem SmoothConvex.lower (hf : SmoothConvex L f) (x y : Space n) :
    f y + ⟪∇ f y, x - y⟫ ≤ f x := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hder : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) ⟪∇ f y, x - y⟫ 0 := by
    have h1 := (hf.differentiable (y + (0 : ℝ) • (x - y))).hasGradientAt.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (hline 0)
    rw [zero_smul, add_zero] at h2
    exact h2
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => f (y + t • (x - y))) := by
    have := hf.convex.comp_affineMap (AffineMap.lineMap y x)
    refine (this.congr fun t _ => ?_)
    simp [AffineMap.lineMap_apply, add_comm]
  have := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hder
  rw [slope_def_field, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at this
  linarith

/-- The two-point inequality. -/
theorem SmoothConvex.two_point (hL : 0 < L) (hf : SmoothConvex L f) (x y : Space n) :
    ⟪∇ f y, x - y⟫ + ‖∇ f x - ∇ f y‖ ^ 2 / (2 * L) ≤ f x - f y := by
  set w : Space n := -(L⁻¹ • (∇ f x - ∇ f y)) with hw
  have h1 := hf.upper x w
  have h2 := hf.lower (x + w) y
  have e1 : x + w - y = (x - y) + w := by abel
  rw [e1, inner_add_right] at h2
  have e2 : ⟪∇ f x, w⟫ - ⟪∇ f y, w⟫ = -(L⁻¹ * ‖∇ f x - ∇ f y‖ ^ 2) := by
    rw [← inner_sub_left, hw, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e3 : ‖w‖ ^ 2 = L⁻¹ ^ 2 * ‖∇ f x - ∇ f y‖ ^ 2 := by
    rw [hw, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e3] at h1
  have e4 : L / 2 * (L⁻¹ ^ 2 * ‖∇ f x - ∇ f y‖ ^ 2) - L⁻¹ * ‖∇ f x - ∇ f y‖ ^ 2 =
      -(‖∇ f x - ∇ f y‖ ^ 2 / (2 * L)) := by
    field_simp
    ring
  linarith

/-- The minimal value is attained and is a lower bound. -/
theorem SmoothConvex.exists_min (hf : SmoothConvex L f) :
    ∃ y, f y = ⨅ z, f z ∧ ∀ z, f y ≤ f z := by
  obtain ⟨y, hy⟩ := hf.attained
  have hy' : ∀ z, f y ≤ f z := fun z => hy (Set.mem_univ z)
  exact ⟨y, le_antisymm (le_ciInf hy') (ciInf_le ⟨f y, by rintro _ ⟨z, rfl⟩; exact hy' z⟩ y), hy'⟩

/-- The gradient is controlled by the objective gap. -/
theorem SmoothConvex.gap (hL : 0 < L) (hf : SmoothConvex L f) (x : Space n) :
    ‖∇ f x‖ ^ 2 / (2 * L) ≤ f x - ⨅ z, f z := by
  obtain ⟨y, hy, hmin⟩ := hf.exists_min
  have h1 := hf.upper x (-(L⁻¹ • ∇ f x))
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs] at h1
  have h2 := hmin (x + -(L⁻¹ • ∇ f x))
  have e4 : L / 2 * (L⁻¹ ^ 2 * ‖∇ f x‖ ^ 2) - L⁻¹ * ‖∇ f x‖ ^ 2 =
      -(‖∇ f x‖ ^ 2 / (2 * L)) := by
    field_simp
    ring
  rw [← hy]
  linarith

/-- An instance satisfies the inequalities of one step. -/
theorem step_of_instance {δ h : ℝ} {x d : Space n} (hL : 0 < L)
    (H : IsInstance L δ f x d) :
    Step δ h (∇ f x) (∇ f (next L h x d)) d (L * (f x - f (next L h x d))) := by
  obtain ⟨hf, hd⟩ := H
  have e1 : x - next L h x d = (h / L) • d := by simp [next]
  have e2 : next L h x d - x = -((h / L) • d) := by simp [next]
  have h1 := hf.two_point hL x (next L h x d)
  have h2 := hf.two_point hL (next L h x d) x
  rw [e1, real_inner_smul_right] at h1
  rw [e2, inner_neg_right, real_inner_smul_right, norm_sub_rev] at h2
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1 hL.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  · have := mul_le_mul_of_nonneg_left h2 hL.le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · field_simp
    · ring
  · have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rwa [mul_pow] at this

end InexactGradient
