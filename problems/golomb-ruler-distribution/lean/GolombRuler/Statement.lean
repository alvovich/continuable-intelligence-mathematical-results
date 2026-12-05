import Mathlib

set_option autoImplicit false

open MeasureTheory Finset

open scoped NNReal ENNReal

namespace GolombRuler

/-- A strong WT-triple: a random pair of a window `w` on `[0, υ]` and a table `t` on `[-υ, σ]`, both
nonnegative. -/
def StrongWTTriple (υ α β : ℝ) : Prop :=
  0 < υ ∧ 0 < α ∧ 0 < β ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (σ : ℝ) (w t : Ω → ℝ → ℝ≥0),
    2 * υ ≤ σ ∧ Measurable (Function.uncurry w) ∧ Measurable (Function.uncurry t) ∧
    (∀ ω x, x ∉ Set.Icc 0 υ → w ω x = 0) ∧ (∀ ω x, x ∉ Set.Icc (-υ) σ → t ω x = 0) ∧
    (∀ ω, ∀ x ∈ Set.Ioo 0 (σ - υ), t ω x = 1) ∧
    (∀ ω, ∫⁻ x, w ω x = 1) ∧
    ∫⁻ ω, ∫⁻ x, (t ω x : ℝ≥0∞) ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (σ + α) ∧
    ∫⁻ ω, ∫⁻ x, (w ω x : ℝ≥0∞) ^ 2 ∂volume ∂P ≤ ENNReal.ofReal β ∧
    ∀ x ∈ Set.Ioo 0 σ, 1 ≤ ∫⁻ ω, ∫⁻ y, (w ω y : ℝ≥0∞) * t ω (x - y) ∂volume ∂P

/-- A `γ`-Golomb ruler: every positive integer is a difference of two elements at most `γ` times. -/
def IsGolomb (γ : ℕ) (A : Finset ℤ) : Prop :=
  ∀ d : ℤ, 0 < d → #{p ∈ A ×ˢ A | p.1 - p.2 = d} ≤ γ

/-- The `i`-th element of `A`, counted from `0`, in increasing order. -/
noncomputable def mark (A : Finset ℤ) (i : Fin #A) : ℤ := A.orderEmbOfFin rfl i

/-- The second half of the conjecture: the largest gap. The error term is a constant. -/
def StatementGap : Prop :=
  ∀ υ α β : ℝ, StrongWTTriple υ α β → ∀ γ : ℕ, 1 ≤ γ → ∀ b : ℝ, ∃ C : ℝ,
    ∀ A : Finset ℤ, IsGolomb γ A →
      (∀ x ∈ A, ∀ y ∈ A, ((x - y : ℤ) : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / γ) →
        ∀ i j : Fin #A, (i : ℕ) + 1 = j →
          ((mark A j - mark A i : ℤ) : ℝ) ≤
            (2 * √(β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / γ + C

/-- The first half of the conjecture: the elements are uniformly distributed. The index `i` counts
from `0`, so that `mark A i` is the element `a_ℓ` with `ℓ = i + 1`. -/
def StatementDistribution : Prop :=
  ∀ υ α β : ℝ, StrongWTTriple υ α β → ∀ γ : ℕ, 1 ≤ γ → ∀ b δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    ∃ C : ℝ, ∀ A : Finset ℤ, IsGolomb γ A → (0 : ℤ) ∈ A → (∀ x ∈ A, 0 ≤ x) →
      (∀ x ∈ A, (x : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / γ) →
        ∀ i j : Fin #A, (j : ℕ) + 1 = #A →
          min ((i : ℝ) + 1) (#A - ((i : ℝ) + 1)) ≤ δ * (#A + 1) →
            |(mark A i : ℝ) - ((i : ℝ) + 1) / #A * mark A j| <
              (#A : ℝ) ^ (7 / 4 : ℝ) * (√(δ * (1 - δ)) / γ) * √(2 * √(α * β) - b) +
                C * (#A : ℝ) ^ (3 / 2 : ℝ)

end GolombRuler
