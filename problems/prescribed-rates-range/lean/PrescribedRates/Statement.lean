import Mathlib

set_option autoImplicit false

open Finset MeasureTheory

namespace PrescribedRates

/-- The number of representations `n = b₀ k₀ + ⋯ + b_{h-1} k_{h-1}` with all `kᵢ ∈ A`. -/
noncomputable def rep {h : ℕ} (A : Set ℕ) (b : Fin h → ℕ) (n : ℕ) : ℕ :=
  Set.ncard {k : Fin h → ℕ | (∀ i, k i ∈ A) ∧ ∑ i, b i * k i = n}

/-- `g` and `f` have the same order of magnitude for large arguments. -/
def SameOrder (g f : ℝ → ℝ) : Prop :=
  ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, x₀ ≤ x → c * f x ≤ g x ∧ g x ≤ C * f x

/-- The regularity hypothesis (ii): `∫₁ˣ f(t)/t dt` has the order of `f(x)`. -/
def Regular (f : ℝ → ℝ) : Prop :=
  SameOrder (fun x => ∫ t in (1 : ℝ)..x, f t / t) f

/-- The extended range `(x log x)^(1/h) ≪ f(x) ≪ x`. -/
def InRange (h : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, x₀ ≤ x →
    c * (x * Real.log x) ^ (1 / (h : ℝ)) ≤ f x ∧ f x ≤ C * x

/-- A set `A` with `|A ∩ [1, x]|` of the order `f(x)` and `r_{A,h}(n)` of the order `f(n)^h / n`. -/
def Prescribes {h : ℕ} (A : Set ℕ) (b : Fin h → ℕ) (f : ℝ → ℝ) : Prop :=
  SameOrder (fun x => (Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ x} : ℝ)) f ∧
    SameOrder (fun x => (rep A b ⌊x⌋₊ : ℝ)) (fun x => f x ^ h / x)

/-- The extension of the range asked for after Theorem 1.4 fails for every `h ≥ 3`: there is a
continuous function `f` in the extended range with the regularity hypothesis such that no set
prescribes `f`, whatever the positive coefficients are. -/
def Statement : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∃ f : ℝ → ℝ, Continuous f ∧ InRange h f ∧ Regular f ∧
    ∀ (b : Fin h → ℕ), (∀ i, 0 < b i) → ∀ A : Set ℕ, ¬ Prescribes A b f

end PrescribedRates
