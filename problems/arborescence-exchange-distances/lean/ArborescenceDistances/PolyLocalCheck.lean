import ArborescenceDistances.FlowCutTest
import ArborescenceDistances.SourceBridge
import ArborescenceDistances.SmallFree
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order
import Mathlib.Order.WithBot

/-! # The directed minimum-cut backend for every original root mode -/

namespace ArborescenceDistances

open Finset

section Unrestricted
variable {A V : Type*} [LinearOrder A] [LinearOrder V] [DecidableEq V] [Fintype V]
variable (tail head : A → V)

@[instance_reducible]
private def deficitOrder (S : Finset A) (k : ℕ) :
    LinearOrder (A ⊕ DeficitSlot head (S := S) (k := k)) := by
  let : LinearOrder (DeficitSlot head (S := S) (k := k)) :=
    (inferInstance : LinearOrder (Σₗ v : V, Fin (k - headCard head S v)))
  exact (inferInstance : LinearOrder (A ⊕ₗ DeficitSlot head (S := S) (k := k)))

@[instance_reducible]
private def optionalOrder : LinearOrder (Option V) := by
  change LinearOrder (WithBot V)
  infer_instance

/-- Collapse free roots by the exact deficit augmentation, then use directed minimum cuts. -/
def freeAcceptPoly (S : Finset A) (k : ℕ) : Bool :=
  if S.card = k * (Fintype.card V - 1) then
    if ∀ v, headCard head S v ≤ k then
      if 1 < Fintype.card V then
        letI : LinearOrder (A ⊕ DeficitSlot head (S := S) (k := k)) := deficitOrder head S k
        letI : LinearOrder (Option V) := optionalOrder
        rootedAcceptPoly (augmentedTail tail)
          (augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V))
          (addDeficitArcs head S k) none k
      else true
    else false
  else false

theorem freeAcceptPoly_correct [Nonempty V] (S : Finset A) (k : ℕ) :
    freeAcceptPoly tail head S k = true ↔ InputFeasible tail head k none S := by
  by_cases hsize : S.card = k * (Fintype.card V - 1)
  · by_cases hdeg : ∀ v, headCard head S v ≤ k
    · by_cases ht : 1 < Fintype.card V
      · let : LinearOrder (A ⊕ DeficitSlot head (S := S) (k := k)) := deficitOrder head S k
        let : LinearOrder (Option V) := optionalOrder
        rw [freeAcceptPoly, if_pos hsize, if_pos hdeg, if_pos ht, rootedAcceptPoly_correct]
        exact ⟨free_of_deficit_augmentation tail head hdeg hsize,
          fun h => (augmented_of_free tail head h).2⟩
      · have hempty : S = ∅ := by
          apply card_eq_zero.mp
          have hzero : Fintype.card V - 1 = 0 := by omega
          simpa only [hzero, mul_zero] using hsize
        subst S
        rw [freeAcceptPoly, if_pos hsize, if_pos hdeg, if_neg ht]
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        exact small_simple_free_of_size tail head ∅ k (by omega) hsize hdeg
          (by simp) (by simp)
    · simp only [freeAcceptPoly, if_pos hsize, if_neg hdeg, Bool.false_eq_true, false_iff]
      exact fun h => hdeg (augmented_of_free tail head h).1
  · simp only [freeAcceptPoly, if_neg hsize, Bool.false_eq_true, false_iff]
    exact fun h => hsize (inputFeasible_card tail head h)

omit [LinearOrder A] [LinearOrder V] in
/-- A nontrivial free-root query has at most twice its explicitly selected identifiers
after deficit augmentation. -/
theorem deficit_augmented_size_le (S : Finset A) (k : ℕ)
    (nontrivial : 1 < Fintype.card V) (hdeg : ∀ v, headCard head S v ≤ k)
    (hsize : S.card = k * (Fintype.card V - 1)) :
    (addDeficitArcs head S k).card ≤ 2 * S.card := by
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [addDeficitArcs, card_disjSum, card_univ, deficit_slots_card _ hdeg hsize]
  have hk : k ≤ S.card := by
    rw [hsize]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end Unrestricted

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b) [LinearOrder V] [Fintype V] [LinearOrder A]

/-- A polynomial local verifier on explicit arc identifiers, including both source conventions. -/
def localAcceptPoly (base : D.SourceVertex) (c : Fin (b + 1))
    (S : Finset A) (k : ℕ) (fixed : Option V) : Bool :=
  if c = 0 then
    let tail := D.toSourceVertex base ∘ D.tail
    let head := D.toSourceVertex base ∘ D.head
    match fixed with
    | none => freeAcceptPoly tail head S k
    | some r => rootedAcceptPoly tail head S (D.toSourceVertex base r) k
  else
    letI : LinearOrder (Option {v // D.block v = c}) :=
      optionalOrder
    rootedAcceptPoly (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S none k

theorem localAcceptPoly_correct (base : D.SourceVertex) {c : Fin (b + 1)}
    {S : Finset A} {k : ℕ} {fixed : Option V}
    (support : ∀ a ∈ S, D.block (D.head a) = c)
    (fixed_in : ∀ v, fixed = some v → D.block v = 0) :
    D.localAcceptPoly base c S k fixed = true ↔ D.LocalFeasible k fixed c S := by
  by_cases hc : c = 0
  · subst c
    rw [D.sourceFeasible_iff base support fixed_in]
    cases fixed with
    | none =>
      let : Nonempty D.SourceVertex := ⟨base⟩
      simpa only [localAcceptPoly, ite_true, Option.map_none] using
        freeAcceptPoly_correct
          (D.toSourceVertex base ∘ D.tail) (D.toSourceVertex base ∘ D.head) S k
    | some r =>
      simpa only [localAcceptPoly, ite_true, Option.map_some] using
        rootedAcceptPoly_correct (D.toSourceVertex base ∘ D.tail) (D.toSourceVertex base ∘ D.head)
          S (D.toSourceVertex base r) k
  · let : LinearOrder (Option {v // D.block v = c}) := optionalOrder
    rw [localAcceptPoly, if_neg hc, D.nonsource_feasible_iff_clipped hc support]
    exact rootedAcceptPoly_correct _ _ S none k

end Digraph
end ArborescenceDistances
