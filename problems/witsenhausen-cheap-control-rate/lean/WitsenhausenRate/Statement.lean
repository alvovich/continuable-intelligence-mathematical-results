import Mathlib

set_option autoImplicit false

/-!
# Witsenhausen's counterexample: the second-order term at cheap control

Witsenhausen's two-stage problem with prior `X₀ ~ N(0, s²)` and unit observation noise
`N ~ N(0, 1)`, independent of `X₀`. The first controller is absorbed into a measurable map `f`
(`Y = f(X₀)`, `U₁ = f(X₀) - X₀`), the second controller is a measurable map `g` of `Z = Y + N`,
and the cost is

  `J(f, g) = k² E[(f(X₀) - X₀)²] + E[(f(X₀) - g(f(X₀) + N))²]`.

`J*(k)` is the infimum of `J(f, g)` over measurable `f` and `g`. The leading order at cheap control
is `J*(k) = s² k² + o(k²)`; the open question is the rate at which `s² - J*(k) / k²` tends to `0`.

`Gstar s k = s² - J*(k) / k²` is that gap. The statement gives the upper side of its exponent:
`Gstar s k ≥ s² k² / (1 + k²)` for every `k > 0`, and, for `s > 1/2`, `Gstar s k ≥ k ^ (θ₃(s) + ε)`
for all small `k`, with `θ₃(s) = 32 s² / (4 s² - 1)²`. Together:
`limsup_{k → 0} ln Gstar(k) / ln k ≤ min (2, θ₃(s))` for `s > 1/2`, and `≤ 2` for every `s > 0`.
-/

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The law of the initial state, `N(0, s²)`. -/
noncomputable def prior (s : ℝ) : Measure ℝ := gaussianReal 0 (s ^ 2).toNNReal

/-- Witsenhausen's cost `J(f, g) = k² E[(f(X₀) - X₀)²] + E[(f(X₀) - g(f(X₀) + N))²]`
with `(X₀, N) ~ N(0, s²) ⊗ N(0, 1)`, as an extended nonnegative number. -/
noncomputable def cost (s k : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (k ^ 2 * (f p.1 - p.1) ^ 2) +
      ENNReal.ofReal ((f p.1 - g (f p.1 + p.2)) ^ 2)) ∂((prior s).prod (gaussianReal 0 1))

/-- The optimal cost `J*(k)`: the infimum over measurable controllers `f` and `g`. -/
noncomputable def Jstar (s k : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f) (g : ℝ → ℝ) (_ : Measurable g), cost s k f g

/-- The second-order gap `s² - J*(k) / k²`. -/
noncomputable def Gstar (s k : ℝ) : ℝ := s ^ 2 - (Jstar s k).toReal / k ^ 2

/-- The three-level exponent `θ₃(s) = 32 s² / (4 s² - 1)²`. -/
noncomputable def theta3 (s : ℝ) : ℝ := 32 * s ^ 2 / (4 * s ^ 2 - 1) ^ 2

/-- Upper side of the exponent of the gap. First: `J*(k)` is finite and
`s² - J*(k)/k² ≥ s² k² / (1 + k²)` for every `s > 0`, `k > 0` (exponent at most `2`). Second: for
`s > 1/2` and every `ε > 0`, `s² - J*(k)/k² ≥ k ^ (θ₃(s) + ε)` for all sufficiently small `k > 0`
(exponent at most `θ₃(s)`). -/
def Statement : Prop :=
  (∀ s k : ℝ, 0 < s → 0 < k → Jstar s k ≠ ⊤ ∧ s ^ 2 * k ^ 2 / (1 + k ^ 2) ≤ Gstar s k) ∧
  (∀ s : ℝ, 1 / 2 < s → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in 𝓝[>] (0 : ℝ), k ^ (theta3 s + ε) ≤ Gstar s k)

end WitsenhausenRate
