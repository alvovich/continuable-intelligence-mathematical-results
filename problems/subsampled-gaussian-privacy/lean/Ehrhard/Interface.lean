import Mathlib

/-!
# Ehrhard concavity

The definitions: distribution functions without quantiles, and the statement on sums of convex
functions of independent standard Gaussian variables.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace EhrhardInterface

/-- The standard Gaussian measure on `Fin k → ℝ`. -/
noncomputable def stdGaussian (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Ehrhard concavity of the distribution function of `f` under `μ`, without quantiles:
if `Φ(u) ≤ μ(f ≤ s)` and `Φ(v) ≤ μ(f ≤ t)` then `Φ((1-p)u + pv) ≤ μ(f ≤ (1-p)s + pt)`. -/
def EhrhardConcave {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) : Prop :=
  ∀ s t u v p : ℝ, 0 ≤ p → p ≤ 1 →
    cdf (gaussianReal 0 1) u ≤ μ.real {x | f x ≤ s} →
    cdf (gaussianReal 0 1) v ≤ μ.real {x | f x ≤ t} →
    cdf (gaussianReal 0 1) ((1 - p) * u + p * v) ≤ μ.real {x | f x ≤ (1 - p) * s + p * t}

/-- Lemma E.  Sums of nondecreasing convex `C²` functions, with bounded first and second
derivatives, of independent standard Gaussian variables are Ehrhard concave. -/
def LemmaE : Prop :=
  ∀ (k : ℕ) (g : Fin k → ℝ → ℝ) (A B : ℝ),
    (∀ i, ContDiff ℝ 2 (g i)) →
    (∀ i x, 0 ≤ deriv (g i) x ∧ deriv (g i) x ≤ A) →
    (∀ i x, 0 ≤ deriv (deriv (g i)) x ∧ deriv (deriv (g i)) x ≤ B) →
    EhrhardConcave (stdGaussian k) fun x => ∑ i, g i (x i)

end EhrhardInterface
