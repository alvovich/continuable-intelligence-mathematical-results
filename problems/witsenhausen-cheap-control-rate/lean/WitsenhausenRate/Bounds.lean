import WitsenhausenRate.Statement
import WitsenhausenRate.Tails
import WitsenhausenRate.Pointwise

set_option autoImplicit false

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal

instance (s : ℝ) : IsProbabilityMeasure (prior s) := by
  unfold prior; infer_instance

theorem Jstar_le_cost (s k : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Jstar s k ≤ cost s k f g :=
  iInf₂_le_of_le f hf (iInf₂_le g hg)

/-- A finite bound on the cost of one pair bounds the gap from below. -/
theorem Gstar_ge_of_cost_le (s k B : ℝ) (hk : 0 < k) (hB : 0 ≤ B) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (h : cost s k f g ≤ ENNReal.ofReal B) :
    s ^ 2 - B / k ^ 2 ≤ Gstar s k := by
  have hJ : (Jstar s k).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB ((Jstar_le_cost s k hf hg).trans h)
  unfold Gstar
  have hk2 : 0 < k ^ 2 := by positivity
  have := div_le_div_of_nonneg_right hJ hk2.le
  linarith

/-- Integral of a function of the first coordinate against the product law. -/
theorem lintegral_fst (s : ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p : ℝ × ℝ, h p.1 ∂((prior s).prod (gaussianReal 0 1)) = ∫⁻ x, h x ∂prior s := by
  rw [lintegral_prod (fun p : ℝ × ℝ ↦ h p.1) (hh.comp measurable_fst).aemeasurable]
  simp

theorem lintegral_sq_prior (s c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (c * x ^ 2) ∂prior s = ENNReal.ofReal (c * s ^ 2) := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (by fun_prop), prior, lintegral_sq_gaussian,
    Real.coe_toNNReal _ (sq_nonneg s)]

/-- The Gaussian (linear) pair `f = c x`, `g = 0`. -/
theorem cost_linear (s k c : ℝ) :
    cost s k (fun x ↦ c * x) (fun _ ↦ 0) =
      ENNReal.ofReal ((k ^ 2 * (c - 1) ^ 2 + c ^ 2) * s ^ 2) := by
  unfold cost
  have hK : 0 ≤ k ^ 2 * (c - 1) ^ 2 + c ^ 2 := by positivity
  have : ∀ p : ℝ × ℝ, ENNReal.ofReal (k ^ 2 * (c * p.1 - p.1) ^ 2) +
      ENNReal.ofReal ((c * p.1 - 0) ^ 2) =
      ENNReal.ofReal ((k ^ 2 * (c - 1) ^ 2 + c ^ 2) * p.1 ^ 2) := by
    intro p
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simp_rw [this]
  rw [lintegral_fst s (fun x ↦ ENNReal.ofReal ((k ^ 2 * (c - 1) ^ 2 + c ^ 2) * x ^ 2))
    (by fun_prop), lintegral_sq_prior s _ hK]

theorem gaussian_clause (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    Jstar s k ≠ ⊤ ∧ s ^ 2 * k ^ 2 / (1 + k ^ 2) ≤ Gstar s k := by
  set c := k ^ 2 / (1 + k ^ 2) with hc
  have hf : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  have hg : Measurable (fun _ : ℝ ↦ (0 : ℝ)) := measurable_const
  have hK : 0 ≤ (k ^ 2 * (c - 1) ^ 2 + c ^ 2) * s ^ 2 := by positivity
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Jstar_le_cost s k hf hg).trans (cost_linear s k c).le), ?_⟩
  refine le_trans (le_of_eq ?_) (Gstar_ge_of_cost_le s k _ hk hK hf hg (cost_linear s k c).le)
  rw [hc]
  field_simp
  ring

end WitsenhausenRate
