import InexactGradient.Smooth

set_option autoImplicit false

/-!
# One function that is extremal at every stepsize

`model L (a, b) = L (a² / 2 + hub b)` on the plane, where `hub b = b² / 2` for `b ≤ 1` and
`hub b = b - 1 / 2` for `b ≥ 1`. The sum of a quadratic and a Huber function is the extremizer of
J. Zhao, arXiv:2610.00156, Section 2, normalized.
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

/-- The one-sided Huber function. -/
noncomputable def hub (y : ℝ) : ℝ := y ^ 2 / 2 - (max (y - 1) 0) ^ 2 / 2

theorem hub_of_le {y : ℝ} (h : y ≤ 1) : hub y = y ^ 2 / 2 := by
  simp [hub, max_eq_right (by linarith : y - 1 ≤ 0)]

theorem hub_of_ge {y : ℝ} (h : 1 ≤ y) : hub y = y - 1 / 2 := by
  rw [hub, max_eq_left (by linarith : 0 ≤ y - 1)]
  ring

theorem hasDerivAt_hub (y : ℝ) : HasDerivAt hub (min y 1) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
    simpa using (hasDerivAt_pow 2 y).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 y := (hasDerivAt_id y).sub_const _
  rcases lt_trichotomy y 1 with h | rfl | h
  · rw [min_eq_left h.le]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with t ht using hub_of_le ht.le
  · rw [min_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact h1.hasDerivWithinAt.congr (fun t ht => hub_of_le ht) (hub_of_le le_rfl)
    · exact h2.hasDerivWithinAt.congr (fun t ht => hub_of_ge ht) (hub_of_ge le_rfl)
  · rw [min_eq_right h.le]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with t ht using hub_of_ge ht.le

theorem hub_nonneg (y : ℝ) : 0 ≤ hub y := by
  rcases le_total y 1 with h | h
  · rw [hub_of_le h]; positivity
  · rw [hub_of_ge h]; linarith

theorem convexOn_hub : ConvexOn ℝ Set.univ hub := by
  refine Monotone.convexOn_univ_of_deriv (fun y => (hasDerivAt_hub y).differentiableAt) ?_
  have : deriv hub = fun y => min y 1 := funext fun y => (hasDerivAt_hub y).deriv
  rw [this]
  exact fun a b hab => min_le_min_right 1 hab

/-- A point of the plane. -/
noncomputable def pt (a b : ℝ) : Space 2 := !₂[a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem norm_pt_sq (a b : ℝ) : ‖pt a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

theorem inner_pt (a b : ℝ) (w : Space 2) : ⟪pt a b, w⟫ = a * w 0 + b * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem pt_sub (a b c d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [pt]

theorem smul_pt (r a b : ℝ) : r • pt a b = pt (r * a) (r * b) := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_eta (x : Space 2) : pt (x 0) (x 1) = x := by
  ext i; fin_cases i <;> simp [pt]

/-- The extremal function. -/
noncomputable def model (L : ℝ) (x : Space 2) : ℝ := L * ((x 0) ^ 2 / 2 + hub (x 1))

theorem hasGradientAt_model (L : ℝ) (x : Space 2) :
    HasGradientAt (model L) (L • pt (x 0) (min (x 1) 1)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have p0 : HasFDerivAt (fun x : Space 2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have p1 : HasFDerivAt (fun x : Space 2 => x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have q0 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (x 0) (x 0) := by
    simpa using (hasDerivAt_pow 2 (x 0)).div_const 2
  have h := ((q0.comp_hasFDerivAt x p0).add
    ((hasDerivAt_hub (x 1)).comp_hasFDerivAt x p1)).const_mul L
  refine h.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply, inner_pt]
  ring

theorem gradient_model (L : ℝ) (x : Space 2) :
    ∇ (model L) x = L • pt (x 0) (min (x 1) 1) := (hasGradientAt_model L x).gradient

theorem model_nonneg {L : ℝ} (hL : 0 ≤ L) (x : Space 2) : 0 ≤ model L x :=
  mul_nonneg hL (add_nonneg (by positivity) (hub_nonneg _))

theorem model_zero (L : ℝ) : model L (pt 0 0) = 0 := by
  simp [model, hub_of_le zero_le_one]

theorem smoothConvex_model {L : ℝ} (hL : 0 < L) : SmoothConvex L (model L) where
  convex := by
    have c0 : ConvexOn ℝ Set.univ (fun x : Space 2 => (x 0) ^ 2 / 2) := by
      have h := ((even_two.convexOn_pow (𝕜 := ℝ)).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp_linearMap
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
      refine h.congr fun x _ => ?_
      simp
      ring
    have c1 : ConvexOn ℝ Set.univ (fun x : Space 2 => hub (x 1)) :=
      convexOn_hub.comp_linearMap (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    exact (c0.add c1).smul hL.le
  differentiable := fun x => (hasGradientAt_model L x).differentiableAt
  lipschitz := fun x y => by
    rw [gradient_model, gradient_model, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL,
      pt_sub]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_pt_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have : |min (x 1) 1 - min (y 1) 1| ≤ |x 1 - y 1| := by
      have := abs_min_sub_min_le_max (x 1) 1 (y 1) 1
      simpa using this
    have := sq_le_sq.2 this
    linarith
  attained := ⟨pt 0 0, fun y _ => by
    simp only [Set.mem_ofPred_eq, model_zero]
    exact model_nonneg hL.le y⟩

theorem iInf_model {L : ℝ} (hL : 0 < L) : ⨅ y, model L y = 0 := by
  refine le_antisymm ?_ (le_ciInf fun y => model_nonneg hL.le y)
  rw [← model_zero L]
  exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact model_nonneg hL.le y⟩ _

/-- Coordinates of a plane instance of the extremal function: the points are `(a, b)` and `(p, q)`,
`q ≤ 1`; the error bound holds, and the decrease equals `ρ ‖∇f(x₁)‖²` for `L = 1`. -/
def Attains (δ h ρ : ℝ) : Prop :=
  ∃ a b p q : ℝ, q ≤ 1 ∧ 0 < p ^ 2 + q ^ 2 ∧
    ((a - p) / h - a) ^ 2 + ((b - q) / h - min b 1) ^ 2 ≤ δ ^ 2 * (a ^ 2 + (min b 1) ^ 2) ∧
    a ^ 2 / 2 + hub b - (p ^ 2 + q ^ 2) / 2 = ρ * (p ^ 2 + q ^ 2)

/-- A plane instance for which both criteria are equalities with the inverse constants `ρ` and
`ρ + 1 / 2`. -/
theorem exists_instance {L δ h ρ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hh : h ≠ 0)
    (H : Attains δ h ρ) : ∃ (f : Space 2 → ℝ) (x d : Space 2), IsInstance L δ f x d ∧
      ∇ f (next L h x d) ≠ 0 ∧
      L * (f x - f (next L h x d)) = ρ * ‖∇ f (next L h x d)‖ ^ 2 ∧
      L * (f x - ⨅ y, f y) = (ρ + 1 / 2) * ‖∇ f (next L h x d)‖ ^ 2 := by
  obtain ⟨a, b, p, q, hq, hpq, herr, hdec⟩ := H
  have hn : next L h (pt a b) (L • pt ((a - p) / h) ((b - q) / h)) = pt p q := by
    rw [next, smul_smul, div_mul_cancel₀ _ hL.ne', smul_pt, pt_sub]
    congr 1 <;> field_simp <;> ring
  have hg1 : ∇ (model L) (pt p q) = L • pt p q := by
    rw [gradient_model, pt_zero, pt_one, min_eq_left hq]
  have hm : model L (pt p q) = L * ((p ^ 2 + q ^ 2) / 2) := by
    rw [model, pt_zero, pt_one, hub_of_le hq]; ring
  have hN : ‖L • pt p q‖ ^ 2 = L ^ 2 * (p ^ 2 + q ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_pt_sq]
  refine ⟨model L, pt a b, L • pt ((a - p) / h) ((b - q) / h), ⟨smoothConvex_model hL, ?_⟩, ?_, ?_,
    ?_⟩
  · rw [IsInexactGradient, gradient_model, ← smul_sub, norm_smul, norm_smul, pt_zero, pt_one,
      pt_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_pt_sq, norm_pt_sq]
    exact herr
  · rw [hn, hg1]
    intro h0
    rw [h0] at hN
    simp only [norm_zero] at hN
    have : 0 < L ^ 2 * (p ^ 2 + q ^ 2) := by positivity
    linarith
  · rw [hn, hg1, hN, hm, model, pt_zero, pt_one]
    linear_combination L ^ 2 * hdec
  · rw [hn, hg1, hN, iInf_model hL, model, pt_zero, pt_one]
    linear_combination L ^ 2 * hdec

/-- Left regime. -/
theorem attains_left {δ h : ℝ} (hδ : δ < 1) (hh : 0 < h) :
    Attains δ h (h * (1 - δ)) := by
  have hb : (1 : ℝ) ≤ 1 + h * (1 - δ) := by nlinarith
  refine ⟨0, 1 + h * (1 - δ), 0, 1, le_rfl, by norm_num, ?_, ?_⟩
  · rw [min_eq_right hb]
    have : (1 + h * (1 - δ) - 1) / h = 1 - δ := by field_simp; ring
    rw [this]
    simp
  · rw [hub_of_ge hb]; ring

/-- Right regime. -/
theorem attains_right {δ h τ : ℝ} (hh : 0 < h) (hτ0 : 0 < τ) (hτ : τ = h * (1 + δ) - 1) :
    Attains δ h ((1 - τ ^ 2) / (2 * τ ^ 2)) := by
  refine ⟨1, 0, -τ, 0, zero_le_one, by nlinarith, ?_, ?_⟩
  · have h1 : (1 - -τ) / h - 1 = δ := by rw [hτ]; field_simp; ring
    rw [h1]
    simp
  · rw [hub_of_le zero_le_one]
    field_simp
    ring

end InexactGradient
