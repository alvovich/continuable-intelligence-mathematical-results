import InexactGradient.Sanity

set_option autoImplicit false

/-!
# Further facts

Statements used in the note beside the main theorem: the best stepsize as a number, the worst
direction there, one function that is a worst case at every stepsize, the parameter of the middle
regime against the cubic and the constant of the sources, and the rate at which the admissible set
of steps changes with the stepsize.
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient Topology

/-- The cubic description determines the stepsize. -/
theorem IsCubicStep.unique {δ a b : ℝ} (ha : IsCubicStep δ a) (hb : IsCubicStep δ b) : a = b := by
  obtain ⟨u, -, hu, rfl⟩ := ha
  obtain ⟨v, ⟨hv0, hv1, hv⟩, -, rfl⟩ := hb
  rw [hu v hv0 hv1 hv]

/-- A saturated error orthogonal to the direction: the inner products of the direction. -/
theorem inner_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {δ : ℝ}
    {g d : E} (he : ‖d - g‖ = δ * ‖g‖) (ho : ⟪d - g, d⟫ = 0) :
    ⟪g, d⟫ = (1 - δ ^ 2) * ‖g‖ ^ 2 ∧ ‖d‖ ^ 2 = (1 - δ ^ 2) * ‖g‖ ^ 2 := by
  have h1 : ‖d - g‖ ^ 2 = δ ^ 2 * ‖g‖ ^ 2 := by rw [he, mul_pow]
  rw [norm_sub_sq_real, real_inner_comm] at h1
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
  constructor <;> linarith

/-- The direction of a worst case at the best stepsize has, with the gradient, the inner products
of the vector displayed in the source. -/
theorem worst_at_best {δ hs L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L)
    (hcub : IsCubicStep δ hs) {n : ℕ} {f : Space n → ℝ} {x d : Space n}
    (hw : IsWorst L δ hs f x d) :
    ⟪∇ f x, d⟫ = (1 - δ ^ 2) * ‖∇ f x‖ ^ 2 ∧ ‖d‖ ^ 2 = (1 - δ ^ 2) * ‖∇ f x‖ ^ 2 := by
  obtain ⟨h0, hpos, hlt, hc0, H⟩ := main δ hδ hδ1
  obtain rfl := hcub.unique hc0
  obtain ⟨he, -, ho, -⟩ := ((H L hL).2 hs hpos hlt).2.1 n f x d hw
  exact inner_of_orthogonal he (ho.2 rfl)

/-- The initial gradient of a worst case is not zero. -/
theorem IsWorst.grad_ne_zero {δ h L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) (hh : 0 < h)
    (hh2 : h < 2 / (1 + δ)) {n : ℕ} {f : Space n → ℝ} {x d : Space n}
    (hw : IsWorst L δ h f x d) : ∇ f x ≠ 0 := by
  intro h0
  obtain ⟨hs, -, -, -, H⟩ := main δ hδ hδ1
  have he := (((H L hL).2 h hh hh2).2.1 n f x d hw).1
  have hd : d = 0 := by simpa [h0] using he
  have hn : ∇ f (next L h x d) ≠ 0 := by
    rcases hw with hw | hw
    · exact hw.2.1
    · exact hw.2.1
  exact hn (by rw [next, hd, smul_zero, sub_zero, h0])

/-- The plane instance of `Attains` for the extremal function itself. -/
theorem model_instance {L δ h ρ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hh : h ≠ 0)
    (H : Attains δ h ρ) : ∃ x d : Space 2, IsInstance L δ (model L) x d ∧
      ∇ (model L) (next L h x d) ≠ 0 ∧
      L * (model L x - model L (next L h x d)) = ρ * ‖∇ (model L) (next L h x d)‖ ^ 2 ∧
      L * (model L x - ⨅ y, model L y) =
        (ρ + 1 / 2) * ‖∇ (model L) (next L h x d)‖ ^ 2 := by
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
  refine ⟨pt a b, L • pt ((a - p) / h) ((b - q) / h), ⟨smoothConvex_model hL, ?_⟩, ?_, ?_, ?_⟩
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

/-- One function is a worst case for both criteria at every error level and every stepsize. -/
theorem model_worst {L δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) (hh : 0 < h)
    (hh2 : h < 2 / (1 + δ)) : ∃ x d : Space 2,
      IsDecreaseWorst L δ h (model L) x d ∧ IsGapWorst L δ h (model L) x d := by
  obtain ⟨hs, ρs, -, -, -, -, hR⟩ := regime hδ hδ1
  obtain ⟨ρ, α, β, ξ, hρ, -, -, hA, hU, -⟩ := hR h hh hh2
  have hD := isLeast_decrease hL hδ.le hh hρ hA fun n g₀ g₁ d Δ H => (hU n g₀ g₁ d Δ H).1
  have hG := isLeast_gap hL hδ.le hh hρ hA fun n g₀ g₁ d Δ H => (hU n g₀ g₁ d Δ H).1
  obtain ⟨x, d, H, hne, hdec, hgap⟩ := model_instance hL hδ.le hh.ne' hA
  refine ⟨x, d, ⟨H, hne, _, hD, ?_⟩, ⟨H, hne, _, hG, ?_⟩⟩
  · rw [div_eq_iff hL.ne', mul_assoc, mul_comm _ L, hdec]
    field_simp
  · rw [div_eq_iff hL.ne', mul_assoc, mul_comm _ L, hgap]
    field_simp

/-- The equality case of the middle regime with the inner product of the error and the direction. -/
theorem middle_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ u c h Δ : ℝ} {g₀ g₁ d : E} (hc : c = 1 - δ ^ 2) (hu : 0 < u) (hu1 : u < 1)
    (hcu : c * u < 1) (hcu2 : c * u ^ 2 < 1) (hh : h = hOf c u) (H : Step δ h g₀ g₁ d Δ)
    (heq : Δ = rho c u * ‖g₁‖ ^ 2) :
    (1 - c * u ^ 2) • g₁ = (1 - u) • g₀ - u • (d - g₀) ∧
      ‖d - g₀‖ ^ 2 = δ ^ 2 * ‖g₀‖ ^ 2 ∧
      ⟪d - g₀, d⟫ * (F c u + (1 - u)) = -(c * F c u * ‖g₀‖ ^ 2) := by
  have hs : 1 - c * u ^ 2 ≠ 0 := by linarith
  obtain ⟨h1, h2, h3⟩ := (middle_bound hc hu hu1 hcu (by rw [hh, hOf, div_mul_cancel₀ _ hs]) H).2
    heq
  refine ⟨h1, h2, ?_⟩
  have e : ⟪d - g₀, d⟫ = ⟪g₀, d - g₀⟫ + δ ^ 2 * ‖g₀‖ ^ 2 := by
    rw [← h2, ← real_inner_self_eq_norm_sq, ← inner_add_left, add_sub_cancel, real_inner_comm]
  rw [e]
  exact h3

/-- With `h = u (1 + z)` the cubic of J. Zhao, arXiv:2610.00156, is `(1 + z)²` times a linear
polynomial in `z`. -/
theorem cubic_param (c u z : ℝ) :
    z ^ 3 + z ^ 2 + (u * (1 + z) - 1 - c * (u * (1 + z)) ^ 2) * z + (u * (1 + z) - 1) =
      (1 + z) ^ 2 * ((1 - c * u ^ 2) * z - (1 - u)) := by
  ring

/-- The stepsize and the inverse constant in terms of the root `z = (1 - u) / (1 - c u²)`. -/
theorem zhao_param {c u z : ℝ} (hu : u ≠ 0) (hu1 : u ≠ 1) (hcu : c * u ≠ 1) (hs : c * u ^ 2 ≠ 1)
    (hz : z = (1 - u) / (1 - c * u ^ 2)) :
    hOf c u = u * (1 + z) ∧ rho c u = (z ^ 2 - (1 - hOf c u)) / (2 * z * (1 - z)) := by
  have s0 : 1 - c * u ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have u0 : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
  have c0 : 1 - c * u ≠ 0 := sub_ne_zero.2 (Ne.symm hcu)
  have hz1 : (1 - c * u ^ 2) * z = 1 - u := by rw [hz, mul_div_cancel₀ _ s0]
  have hz0 : z ≠ 0 := by rw [hz]; exact div_ne_zero u0 s0
  have hz2 : (1 - c * u ^ 2) * (1 - z) = u * (1 - c * u) := by linear_combination -hz1
  have hz3 : 1 - z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz2
    exact mul_ne_zero hu c0 hz2.symm
  have hm : (1 - c * u ^ 2) * (1 + z) = 2 - u - c * u ^ 2 := by linear_combination hz1
  have hh : hOf c u = u * (1 + z) := by
    rw [hOf, div_eq_iff s0, ← hm]; ring
  refine ⟨hh, ?_⟩
  rw [hh, rho, ← hm, div_eq_div_iff (mul_ne_zero two_ne_zero c0)
    (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hz3)]
  have k : z ^ 2 - (1 - u * (1 + z)) = c * u ^ 2 * (1 + z) * z := by
    linear_combination (1 + z) * hz1
  rw [k]
  linear_combination (2 * c * u * (1 + z) * z) * hz2

/-- The positive root of `y² + δ y = 1 - δ²`. -/
theorem root_y {δ y : ℝ} (hδ : 0 < δ) (hy0 : 0 < y) (hy : y ^ 2 + δ * y = 1 - δ ^ 2) :
    y = (√(4 - 3 * δ ^ 2) - δ) / 2 := by
  have h : √(4 - 3 * δ ^ 2) = 2 * y + δ := by
    rw [show 4 - 3 * δ ^ 2 = (2 * y + δ) ^ 2 by linear_combination -4 * hy]
    exact Real.sqrt_sq (by linarith)
  rw [h]
  ring

/-- The closed parametric form in the parameter `t = 1 / (1 + l)`. -/
theorem param_t {δ l t : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (ht : t = 1 / (1 + l)) :
    (δ ^ 2 = (1 - l) ^ 2 * (1 + l) ↔ (2 * t - 1) ^ 2 = δ ^ 2 * t ^ 3) ∧
      (1 + 2 * l) / ((1 + l) * (1 + l - l ^ 2)) = t ^ 2 * (2 - t) / (-t ^ 2 + 3 * t - 1) := by
  have p : 0 < 1 + l := by linarith
  have q : 0 < 1 + l - l ^ 2 := by nlinarith
  have e1 : 2 * t - 1 = (1 - l) / (1 + l) := by rw [ht]; field_simp; ring
  have e2 : -t ^ 2 + 3 * t - 1 = (1 + l - l ^ 2) / (1 + l) ^ 2 := by rw [ht]; field_simp; ring
  have e3 : t ^ 2 * (2 - t) = (1 + 2 * l) / (1 + l) ^ 3 := by rw [ht]; field_simp; ring
  constructor
  · rw [e1, ht, div_pow, div_pow, one_pow, mul_one_div, div_eq_div_iff (by positivity)
      (by positivity)]
    constructor
    · intro h
      rw [h]; ring
    · intro h
      have : (1 + l) ^ 2 * (δ ^ 2 - (1 - l) ^ 2 * (1 + l)) = 0 := by linear_combination -h
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
  · rw [e2, e3]
    field_simp

/-- The right end of the middle regime in the form of the source. -/
theorem right_end {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    hOf (1 - δ ^ 2) (1 / ((√(4 - 3 * δ ^ 2) - δ) / 2 + δ)) =
      (3 * δ + 2 - √(4 - 3 * δ ^ 2)) / (2 * δ * (δ + 1)) := by
  have hs := Real.sq_sqrt (show 0 ≤ 4 - 3 * δ ^ 2 by nlinarith)
  have hn := Real.sqrt_nonneg (4 - 3 * δ ^ 2)
  generalize √(4 - 3 * δ ^ 2) = s at *
  have h := hOf_right (y := (s - δ) / 2) hδ (by nlinarith) (by linarith)
  have hδ' : δ + 1 ≠ 0 := by linarith
  rw [eq_div_iff (by positivity)]
  have h' : hOf (1 - δ ^ 2) (1 / ((s - δ) / 2 + δ)) * (2 * δ * (δ + 1)) =
      2 * δ * (1 + (1 - (s - δ) / 2) / δ) := by rw [← h]; ring
  rw [h']
  field_simp
  ring

/-- The step `h • d` is admissible at the stepsize `t` when the function below is at most zero; at
`t = h`, for a saturated error, its derivative is `-2 h ⟪d - g, d⟫`. -/
theorem hasDerivAt_excess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {δ h : ℝ}
    {g d : E} (he : ‖d - g‖ ^ 2 = δ ^ 2 * ‖g‖ ^ 2) :
    HasDerivAt (fun t : ℝ => ‖h • d - t • g‖ ^ 2 - δ ^ 2 * ‖t • g‖ ^ 2)
      (-(2 * h * ⟪d - g, d⟫)) h := by
  have e1 : (fun t : ℝ => ‖h • d - t • g‖ ^ 2 - δ ^ 2 * ‖t • g‖ ^ 2) =
      fun t : ℝ => h ^ 2 * ‖d‖ ^ 2 - t * (2 * h * ⟪d, g⟫) +
        t ^ 2 * ((1 - δ ^ 2) * ‖g‖ ^ 2) := by
    funext t
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [e1]
  have h1 := (((hasDerivAt_id h).mul_const (2 * h * ⟪d, g⟫)).const_sub (h ^ 2 * ‖d‖ ^ 2)).add
    (((hasDerivAt_id h).pow 2).mul_const ((1 - δ ^ 2) * ‖g‖ ^ 2))
  refine h1.congr_deriv ?_
  rw [norm_sub_sq_real] at he
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm d g]
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, one_mul]
  linear_combination (2 * h) * he

section Admissible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {δ h t : ℝ} {g d : E}

/-- The step `h • d` is admissible at the stepsize `t` exactly when the excess is not positive. -/
theorem admissible_iff (hδ : 0 ≤ δ) (ht : 0 < t) :
    ‖(h / t) • d - g‖ ≤ δ * ‖g‖ ↔ ‖h • d - t • g‖ ^ 2 - δ ^ 2 * ‖t • g‖ ^ 2 ≤ 0 := by
  have e : h • d - t • g = t • ((h / t) • d - g) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht.ne']
  rw [e, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, sub_nonpos,
    show δ ^ 2 * (t * ‖g‖) ^ 2 = (t * (δ * ‖g‖)) ^ 2 by ring,
    pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    mul_le_mul_iff_right₀ ht]

/-- For a saturated error the excess is a product. -/
theorem excess_eq (he : ‖d - g‖ ^ 2 = δ ^ 2 * ‖g‖ ^ 2) :
    ‖h • d - t • g‖ ^ 2 - δ ^ 2 * ‖t • g‖ ^ 2 =
      (t - h) * ((1 - δ ^ 2) * ‖g‖ ^ 2 * (t - h) - 2 * h * ⟪d - g, d⟫) := by
  rw [norm_sub_sq_real] at he
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm d g]
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (h * (2 * t - h)) * he

/-- A positive inner product: the step stays admissible for slightly larger stepsizes. -/
theorem admissible_right (hδ : 0 ≤ δ) (hh : 0 < h) (he : ‖d - g‖ ^ 2 = δ ^ 2 * ‖g‖ ^ 2)
    (hp : 0 < ⟪d - g, d⟫) : ∀ᶠ t in 𝓝[>] h, ‖(h / t) • d - g‖ ≤ δ * ‖g‖ := by
  have hc : ContinuousAt (fun t : ℝ => (1 - δ ^ 2) * ‖g‖ ^ 2 * (t - h) - 2 * h * ⟪d - g, d⟫) h := by
    fun_prop
  have h0 : (1 - δ ^ 2) * ‖g‖ ^ 2 * (h - h) - 2 * h * ⟪d - g, d⟫ < 0 := by
    rw [sub_self, mul_zero, zero_sub, neg_lt_zero]; positivity
  filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt_const h0), self_mem_nhdsWithin] with t h1 h2
  have h2' : h < t := h2
  rw [admissible_iff hδ (hh.trans h2'), excess_eq he]
  exact (mul_neg_of_pos_of_neg (by linarith) h1).le

/-- A negative inner product: the step leaves the admissible set at every larger stepsize. -/
theorem not_admissible_right (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hht : h < t)
    (he : ‖d - g‖ ^ 2 = δ ^ 2 * ‖g‖ ^ 2) (hn : ⟪d - g, d⟫ < 0) :
    ¬ ‖(h / t) • d - g‖ ≤ δ * ‖g‖ := by
  rw [admissible_iff hδ (hh.trans hht), excess_eq he, not_le]
  have h1 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have h2 : 0 ≤ (1 - δ ^ 2) * ‖g‖ ^ 2 * (t - h) := by
    have := (sub_pos.2 hht).le
    positivity
  exact mul_pos (sub_pos.2 hht) (by nlinarith [mul_pos hh (neg_pos.2 hn)])

end Admissible

end InexactGradient
