import Mathlib

set_option autoImplicit false

/-!
# Frequencies that exclude a Zames-Falb multiplier

A discrete-time Zames-Falb multiplier is `M(e^{iω}) = 1 - ∑ h_i e^{-iωi}` with a real sequence `h`,
`h_0 = 0`, `∑ |h_i| ≤ 1`, and `h_i ≥ 0` for nonlinearities that are not assumed odd. A plant with
frequency response `G` has a suitable multiplier when `Re (M G) > 0` on `[0, π]`. A finite set of
frequencies with nonnegative weights excludes all multipliers by a system of inequalities; for one
frequency this is a phase condition.

The statements assert that one frequency is not enough: there are stable plants with a finite
impulse response for which two frequencies exclude all multipliers, while no single frequency
satisfies the phase condition.
-/

namespace ZamesFalbFrequencies

open Complex

/-- The frequency response `G(e^{iω}) = ∑ a_k e^{-iωk}` of the plant with impulse response `a`. -/
noncomputable def response {d : ℕ} (a : Fin d → ℝ) (ω : ℝ) : ℂ :=
  ∑ k : Fin d, (a k : ℂ) * exp (-(ω * (k : ℕ) * I))

/-- The sequence of a Zames-Falb multiplier for monotone nonlinearities. -/
def IsMultiplier (h : ℤ → ℝ) : Prop :=
  h 0 = 0 ∧ (∀ i, 0 ≤ h i) ∧ Summable h ∧ ∑' i, h i ≤ 1

/-- The sequence of a Zames-Falb multiplier for odd monotone nonlinearities. -/
def IsOddMultiplier (h : ℤ → ℝ) : Prop :=
  h 0 = 0 ∧ (Summable fun i => |h i|) ∧ ∑' i, |h i| ≤ 1

/-- The frequency response `M(e^{iω}) = 1 - ∑ h_i e^{-iωi}` of a multiplier. -/
noncomputable def multiplierResponse (h : ℤ → ℝ) (ω : ℝ) : ℂ :=
  1 - ∑' i : ℤ, (h i : ℂ) * exp (-(ω * i * I))

/-- Some multiplier of the class `C` satisfies `Re (M G) > 0` on `[0, π]`. -/
def HasSuitable (C : (ℤ → ℝ) → Prop) (G : ℝ → ℂ) : Prop :=
  ∃ h, C h ∧ ∀ ω ∈ Set.Icc 0 Real.pi, 0 < (multiplierResponse h ω * G ω).re

/-- The number `∑ λ_r Re (G(e^{iω_r}) e^{-iω_r i})`. -/
noncomputable def weighted {N : ℕ} (G : ℝ → ℂ) (w lam : Fin N → ℝ) (i : ℤ) : ℝ :=
  ∑ r, lam r * (G (w r) * exp (-(w r * i * I))).re

/-- The inequalities at `N` frequencies in `(0, π]` that exclude all multipliers. -/
def ExcludedBy (N : ℕ) (G : ℝ → ℂ) : Prop :=
  ∃ w lam : Fin N → ℝ, StrictMono w ∧ (∀ r, w r ∈ Set.Ioc 0 Real.pi) ∧ (∀ r, 0 ≤ lam r) ∧
    (∃ r, lam r ≠ 0) ∧ ∀ i : ℤ, weighted G w lam 0 ≤ weighted G w lam i

/-- The inequalities at `N` frequencies in `(0, π]` that exclude all odd multipliers. -/
def OddExcludedBy (N : ℕ) (G : ℝ → ℂ) : Prop :=
  ∃ w lam : Fin N → ℝ, StrictMono w ∧ (∀ r, w r ∈ Set.Ioc 0 Real.pi) ∧ (∀ r, 0 ≤ lam r) ∧
    (∃ r, lam r ≠ 0) ∧ ∀ i : ℤ, weighted G w lam 0 ≤ -|weighted G w lam i|

/-- There is a stable plant with finite impulse response for which the inequalities hold at two
frequencies and at no single frequency; in particular it has no suitable multiplier. -/
def Statement : Prop :=
  ∃ (d : ℕ) (a : Fin d → ℝ), ¬ HasSuitable IsMultiplier (response a) ∧
    ExcludedBy 2 (response a) ∧ ¬ ExcludedBy 1 (response a)

/-- The same for the larger class of odd multipliers. -/
def OddStatement : Prop :=
  ∃ (d : ℕ) (a : Fin d → ℝ), ¬ HasSuitable IsOddMultiplier (response a) ∧
    OddExcludedBy 2 (response a) ∧ ¬ OddExcludedBy 1 (response a)

end ZamesFalbFrequencies
