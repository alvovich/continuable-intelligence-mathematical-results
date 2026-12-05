import Mathlib

set_option autoImplicit false

namespace BThreeLowerLimit

/-- A set of natural numbers is a `B₃` set if the sum of three elements, repetitions allowed,
determines the multiset of the summands. -/
def IsBThree (A : Set ℕ) : Prop :=
  ∀ I J : Multiset ℕ, (∀ i ∈ I, i ∈ A) → (∀ j ∈ J, j ∈ A) → I.card = 3 → J.card = 3 →
    I.sum = J.sum → I = J

/-- The normalised lower limit of the counting function of `A`. -/
noncomputable def lowerLimit (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) Filter.atTop

/-- The lower limit of a `B₃` set is at most `(2 / (T² + 1/2)) ^ (1/3)`, where `T` is the area under
the curve `s ^ 3 + t ^ 3 = 1` in the unit square. -/
def Statement : Prop :=
  ∀ A : Set ℕ, IsBThree A →
    lowerLimit A ^ 3 * ((∫ s in (0 : ℝ)..1, (1 - s ^ 3) ^ (1 / 3 : ℝ)) ^ 2 + 1 / 2) ≤ 2

/-- The lower limit of a `B₃` set is at most `59 / 50`. -/
def StatementNumeric : Prop :=
  ∀ A : Set ℕ, IsBThree A → lowerLimit A ≤ 59 / 50

end BThreeLowerLimit
