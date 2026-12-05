import SSMComposition.Statement

set_option autoImplicit false

/-!
# Randomised state space models

A randomised SSM is a family of SSMs of the same sizes indexed by a probability space, with a
decoder that may depend on the random element. `RandomizedStatement` is a lower bound for randomised
SSMs that solve the composition task with a given probability on every instance.
-/

namespace SSMComposition

open MeasureTheory

/-- The randomised SSM `S`, with a random decoder, answers every instance of the task correctly with
probability at least `δ`. -/
def SolvesWithProbability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {L d m : ℕ}
    (S : Ω → SSM L d m) (T : Task) (δ : ℝ) : Prop :=
  ∃ dec : Ω → (Fin m → ℝ) → ℕ, ∀ I,
    MeasurableSet {ω | dec ω ((S ω).y (T.stream I) L T.length) = T.answer I} ∧
      δ ≤ μ.real {ω | dec ω ((S ω).y (T.stream I) L T.length) = T.answer I}

/-- For every `K ≥ L ≥ 1` and every randomised `L`-layer SSM, of precision `p` for every value of
the random element, for the `K`-function composition task on `[N]`:

* if it answers every instance correctly with probability at least `2/3`, then
  `N ≤ L (L + 1) (d² + d) p + 5`;
* if moreover the transitions are diagonal, then `N ≤ 2 L (L + 1) d p + 5`;
* if it answers every instance correctly with probability at least `δ`, for a real `δ`, then
  `δ N ≤ (3/5) L (L + 1) (d² + d) p + 7/2`.

The bounds do not depend on `K`. -/
def RandomizedStatement : Prop :=
  ∀ (K L N d m p : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → SSM L d m), 1 ≤ L → L ≤ K → (∀ ω, HasPrecision (S ω) (composition N K) p) →
      (SolvesWithProbability μ S (composition N K) (2 / 3) →
        N ≤ L * (L + 1) * (d ^ 2 + d) * p + 5) ∧
      (SolvesWithProbability μ S (composition N K) (2 / 3) → (∀ ω, (S ω).IsDiagonal) →
        N ≤ 2 * L * (L + 1) * d * p + 5) ∧
      ∀ δ : ℝ, SolvesWithProbability μ S (composition N K) δ →
        δ * N ≤ 3 / 5 * (L * (L + 1) * (d ^ 2 + d) * p) + 7 / 2

end SSMComposition
