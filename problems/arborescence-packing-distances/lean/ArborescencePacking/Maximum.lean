import ArborescencePacking.Gluing
import ArborescencePacking.Never

/-!
# The largest distance for two arborescences

The upper bound is `within_two`, the attained values are `attained_two`.
-/

set_option autoImplicit false

namespace ArborescencePacking

/-- For `k = 2` and `|S \ T| = p` the largest distance is `⌊3p/2⌋`. -/
theorem isGreatest_distance_two (p : ℕ) : IsGreatest {n | Attained 2 p n} (3 * p / 2) :=
  ⟨attained_two p, fun _ hn => not_lt.mp fun hlt => not_within_of_attained hn hlt (within_two p)⟩

/-- The maximum for `k = 2`: the bound holds for every pair and is attained. -/
theorem exact : StatementExact := fun p => ⟨within_two p, attained_two p⟩

end ArborescencePacking
