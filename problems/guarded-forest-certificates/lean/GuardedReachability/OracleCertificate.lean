import GuardedReachability.Certificates
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

namespace GuardedReachability

open scoped BigOperators

variable {V A I : Type*} [Fintype V] [Fintype A]

/-- The numeric part of a checked conflict is finite and rational. A validity
proof for each positive-multiplier row is supplied separately for the branch. -/
structure Conflict (A I : Type*) [Fintype A] where
  used : Finset I
  row : I → A → ℚ
  multiplier : I → ℚ
  nonneg : ∀ i ∈ used, 0 ≤ multiplier i
  positive : 0 < ∑ i ∈ used, multiplier i
  cancels : ∀ a, ∑ i ∈ used, multiplier i * row i a ≤ 0

/-- Any oracle that supplies an exact conflict and valid forest guards
produces a kernel-checkable rejection of the whole real branch. -/
theorem Conflict.sound (certificate : Conflict A I)
    (C : Context V A) (s : V) (G : Selection V A) (bad : I → Selection V A)
    (guards : ∀ i ∈ certificate.used, 0 < certificate.multiplier i →
      ForcesRow C s G (bad i) (fun a => certificate.row i a)) :
    ¬ ∃ r, Feasible C s G r := by
  apply guarded_refutation certificate.used bad
    (fun i a => certificate.row i a) (fun i => certificate.multiplier i)
  · intro i hi
    exact_mod_cast certificate.nonneg i hi
  · rw [← Rat.cast_sum]
    exact_mod_cast certificate.positive
  · intro a
    simp only [← Rat.cast_mul, ← Rat.cast_sum]
    exact_mod_cast certificate.cancels a
  · intro i hi hpos
    exact guards i hi (by exact_mod_cast hpos)

end GuardedReachability
