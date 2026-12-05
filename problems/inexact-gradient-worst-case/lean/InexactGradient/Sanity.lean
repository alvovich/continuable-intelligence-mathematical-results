import InexactGradient.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions

Models that show that the class, the instances and the worst cases are not empty, and the vector
displayed in the source of the question.
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

/-- The class is inhabited in the plane for every `L > 0`. -/
theorem exists_smoothConvex {L : ℝ} (hL : 0 < L) : ∃ f : Space 2 → ℝ, SmoothConvex L f :=
  ⟨_, smoothConvex_model hL⟩

/-- The exact gradient is an inexact gradient. -/
theorem isInstance_exact {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (x : Space 2) :
    IsInstance L δ (model L) x (∇ (model L) x) :=
  ⟨smoothConvex_model hL, by
    rw [IsInexactGradient, sub_self, norm_zero]
    positivity⟩

/-- Worst cases exist: the hypotheses of the statement about worst cases are satisfiable. -/
theorem exists_worst {L δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) (hh : 0 < h)
    (hh2 : h < 2 / (1 + δ)) : ∃ (f : Space 2 → ℝ) (x d : Space 2), IsWorst L δ h f x d := by
  obtain ⟨hs, -, -, -, H⟩ := main δ hδ hδ1
  obtain ⟨⟨f, x, d, hw, -⟩, -⟩ := (H L hL).2 h hh hh2
  exact ⟨f, x, d, Or.inl hw⟩

/-- The parameters of the statement exist. -/
theorem main_witness : ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1), True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

/-- All hypotheses on parameters and worst cases in the statement hold together in an instance. -/
theorem worst_witness : ∃ (δ L h : ℝ) (f : Space 2 → ℝ) (x d : Space 2),
    0 < δ ∧ δ < 1 ∧ 0 < L ∧ 0 < h ∧ h < 2 / (1 + δ) ∧ IsWorst L δ h f x d := by
  obtain ⟨f, x, d, hw⟩ := exists_worst (L := 1) (δ := 1 / 2) (h := 1) (by norm_num) (by norm_num)
    one_pos one_pos (by norm_num)
  exact ⟨1 / 2, 1, 1, f, x, d, by norm_num, by norm_num, one_pos, one_pos, by norm_num, hw⟩

/-- The vector displayed in the source: with `g = (a, 0)` and
`d = ((1 - δ²) a, δ √(1 - δ²) a)` the error is orthogonal to `d`, and its inner product with `g` is
`-δ² a²`. -/
theorem displayed_vector {δ a : ℝ} (hδ : δ ^ 2 ≤ 1) :
    let g := pt a 0
    let d := pt ((1 - δ ^ 2) * a) (δ * √(1 - δ ^ 2) * a)
    ‖d - g‖ ^ 2 = δ ^ 2 * ‖g‖ ^ 2 ∧ ⟪d - g, d⟫ = 0 ∧ ⟪d - g, g⟫ = -(δ ^ 2 * a ^ 2) := by
  have hs : √(1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp only [pt_sub, norm_pt_sq]
    linear_combination (δ ^ 2 * a ^ 2) * hs
  · simp only [pt_sub, inner_pt, pt_zero, pt_one]
    linear_combination (δ ^ 2 * a ^ 2) * hs
  · simp only [pt_sub, inner_pt, pt_zero, pt_one]
    ring

/-- The best stepsize in closed parametric form: for `0 < l < 1` the relative error level `δ` with
`δ² = (1 - l)² (1 + l)` has the best stepsize `(1 + 2 l) / ((1 + l) (1 + l - l²))`. -/
theorem isCubicStep_iff_param {δ hs : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsCubicStep δ hs ↔ ∃ l, 0 < l ∧ l < 1 ∧ δ ^ 2 = (1 - l) ^ 2 * (1 + l) ∧
      hs = (1 + 2 * l) / ((1 + l) * (1 + l - l ^ 2)) := by
  obtain ⟨hs0, -, -, hcub, -⟩ := main δ hδ hδ1
  obtain ⟨u, ⟨hu0, hu1, hu⟩, huniq, hval⟩ := hcub
  have hc : 0 < 1 - δ ^ 2 := by nlinarith
  have key : ∀ {w : ℝ}, 0 < w → w < 1 →
      1 - w = (1 - δ ^ 2) * w ^ 2 * (1 - (1 - δ ^ 2) * w) →
      0 < (1 - δ ^ 2) * w ∧ (1 - δ ^ 2) * w < 1 ∧
        δ ^ 2 = (1 - (1 - δ ^ 2) * w) ^ 2 * (1 + (1 - δ ^ 2) * w) ∧
        w * (2 - w - (1 - δ ^ 2) * w ^ 2) / (1 - (1 - δ ^ 2) * w ^ 2) =
          (1 + 2 * ((1 - δ ^ 2) * w)) /
            ((1 + (1 - δ ^ 2) * w) * (1 + (1 - δ ^ 2) * w - ((1 - δ ^ 2) * w) ^ 2)) := by
    intro w hw0 hw1 hw
    generalize hcc : 1 - δ ^ 2 = c at *
    have hl0 : 0 < c * w := by positivity
    have hc1 : c < 1 := by nlinarith
    have hl1 : c * w < 1 := by nlinarith
    have hA : w * (1 + c * w - (c * w) ^ 2) = 1 := by linarith
    have hpos : 0 < 1 + c * w - (c * w) ^ 2 := by nlinarith
    have hs' : 0 < 1 - c * w ^ 2 := by nlinarith
    refine ⟨hl0, hl1, ?_, ?_⟩
    · have hcw : c = c * w * (1 + c * w - (c * w) ^ 2) := by linear_combination -c * hA
      have hδc : δ ^ 2 = 1 - c := by linarith
      rw [hδc]
      linear_combination -hcw
    · rw [div_eq_div_iff hs'.ne' (by positivity)]
      linear_combination ((2 - w - c * w ^ 2) * (1 + c * w) + c * w) * hA + (1 + c * w) * hw
  constructor
  · rintro ⟨w, ⟨hw0, hw1, hw⟩, -, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := key hw0 hw1 hw
    exact ⟨_, h1, h2, h3, h4⟩
  · rintro ⟨l, hl0, hl1, hl, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := key hu0 hu1 hu
    have hll : l = (1 - δ ^ 2) * u := by
      have h5 : (1 - l) ^ 2 * (1 + l) = (1 - (1 - δ ^ 2) * u) ^ 2 * (1 + (1 - δ ^ 2) * u) := by
        rw [← hl, ← h3]
      generalize (1 - δ ^ 2) * u = m at *
      have h6 : (m - l) * (1 + l + m - l ^ 2 - l * m - m ^ 2) = 0 := by linear_combination h5
      have h7 : 0 < 1 + l + m - l ^ 2 - l * m - m ^ 2 := by
        nlinarith [mul_nonneg hl0.le (sub_nonneg.2 hl1.le), mul_nonneg h1.le (sub_nonneg.2 h2.le),
          mul_lt_one_of_nonneg_of_lt_one_left hl0.le hl1 h2.le]
      have := (mul_eq_zero.1 h6).resolve_right h7.ne'
      linarith
    refine ⟨u, ⟨hu0, hu1, hu⟩, huniq, ?_⟩
    rw [h4, hll]

end InexactGradient
