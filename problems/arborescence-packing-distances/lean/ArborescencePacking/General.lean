import ArborescencePacking.FreeRoots
import ArborescencePacking.Maximum

/-!
# The main theorems and models of their hypotheses
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

/-- The uniform bound for every `k`, with a fixed root and with free roots. -/
theorem general : StatementGeneral := fun _ hk p => ⟨within_k hk p, withinFree_k hk p⟩

/-- Pairs of states with `|S \ T| = p` exist for `k = 2` and every `p`. -/
theorem exists_pair (p : ℕ) : ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V)
    (_ : DecidableEq A) (D : Multidigraph V A) (r : V) (S : Finset A)
    (_ : S ∈ D.rootedFamily 2 r) (T : Finset A) (_ : T ∈ D.rootedFamily 2 r)
    (_ : (S \ T).card = p), True := by
  obtain ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, -⟩ := attained_two p
  exact ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, trivial⟩

/-- The hypotheses of `never` have a model. -/
theorem never_witness : ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V)
    (_ : DecidableEq A) (D : Multidigraph V A) (r : V) (S : Finset A)
    (_ : S ∈ D.rootedFamily 2 r) (T : Finset A) (_ : T ∈ D.rootedFamily 2 r)
    (_ : (S \ T).card = 3), True := exists_pair 3

/-- The hypotheses of `exact` have a model. -/
theorem exact_witness : ∃ (p : ℕ) (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V)
    (_ : DecidableEq A) (D : Multidigraph V A) (r : V) (S : Finset A)
    (_ : S ∈ D.rootedFamily 2 r) (T : Finset A) (_ : T ∈ D.rootedFamily 2 r)
    (_ : (S \ T).card = p), True := ⟨3, exists_pair 3⟩

/-- The hypotheses of both parts of `general` have a model. -/
theorem general_witness : ∃ (k : ℕ) (_ : 1 ≤ k) (p : ℕ),
    (∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
      (D : Multidigraph V A) (r : V) (S : Finset A) (_ : S ∈ D.rootedFamily k r) (T : Finset A)
      (_ : T ∈ D.rootedFamily k r) (_ : (S \ T).card = p), True) ∧
    ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
      (D : Multidigraph V A) (S : Finset A) (_ : S ∈ D.freeFamily k) (T : Finset A)
      (_ : T ∈ D.freeFamily k) (_ : (S \ T).card = p), True := by
  refine ⟨2, by omega, 3, exists_pair 3, ?_⟩
  obtain ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, -⟩ := exists_pair 3
  exact ⟨V, A, hV, hA, dV, dA, D, S, D.rooted_subset_free 2 r hS, T, D.rooted_subset_free 2 r hT,
    hp, trivial⟩

end ArborescencePacking
