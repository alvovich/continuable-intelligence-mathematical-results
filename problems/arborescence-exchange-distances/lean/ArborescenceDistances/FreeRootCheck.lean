import ArborescenceDistances.AugmentPacking
import Mathlib.Logic.Equiv.Sum

/-! # Free-root feasibility from a single tested augmentation -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [DecidableEq V] [Fintype V]
variable (tail head : A → V)

private theorem headCard_sum (S : Finset A) :
    (∑ v : V, headCard head S v) = S.card := by
  simpa [headCard] using sum_card_fiberwise_eq_card_filter S (univ : Finset V) head

theorem inputTree_card {S : Finset A} {r : V} (h : InputTree tail head S r) :
    S.card = Fintype.card V - 1 := by
  rw [← headCard_sum head]
  calc
    (∑ v : V, headCard head S v) = ∑ v : V, if v ≠ r then (1 : ℕ) else 0 :=
      sum_congr rfl fun v _ => by
        have hh : headCard head S v = if v = r then 0 else 1 := h.1 v
        rw [hh]
        by_cases hv : v = r <;> simp [hv]
    _ = (univ.erase r : Finset V).card := by
      rw [card_eq_sum_ones, ← sum_filter]
      congr 1
      ext v
      simp
    _ = _ := by simp

theorem inputFeasible_card {S : Finset A} {k : ℕ} {fixed : Option V}
    (h : InputFeasible tail head k fixed S) : S.card = k * (Fintype.card V - 1) := by
  obtain ⟨pieces, part, trees⟩ := h
  rw [part.card]
  have hs (i : Fin k) : (pieces i).card = Fintype.card V - 1 := by
    obtain ⟨_, _, hi⟩ := trees i
    exact inputTree_card tail head hi
  simp [hs]

omit [Fintype V] in
private theorem pieces_headCard_sum {k : ℕ} {S : Finset A} {pieces : Fin k → Finset A}
    (part : Partition S pieces) (v : V) : headCard head S v = ∑ i, headCard head (pieces i) v := by
  unfold headCard
  apply Partition.card
  constructor
  · intro a
    simp only [mem_filter, part.covers]
    aesop
  · intro a i j hi hj
    exact part.unique (mem_filter.mp hi).1 (mem_filter.mp hj).1

omit [Fintype V] in
private theorem placements_by_deficit {S : Finset A} {k : ℕ}
    {pieces : Fin k → Finset A} (part : Partition S pieces) (roots : Fin k → V)
    (trees : ∀ i, InputTree tail head (pieces i) (roots i)) :
    Nonempty {e : Fin k ≃ DeficitSlot head (S := S) (k := k) //
      ∀ i, (e i).1 = roots i} ∧ ∀ v, headCard head S v ≤ k := by
  classical
  have partitionAt (v : V) :
      headCard head S v = (univ.filter (fun i : Fin k => roots i ≠ v)).card := by
    rw [pieces_headCard_sum head part v, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro i _
    have h := (trees i).1 v
    change headCard head (pieces i) v = _ at h
    rw [h]
    by_cases hv : v = roots i <;> simp [hv, eq_comm]
  have hcount (v : V) : (univ.filter (fun i : Fin k => roots i = v)).card =
      k - headCard head S v := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun i => roots i = v)
    rw [card_univ, Fintype.card_fin, ← partitionAt v] at h
    omega
  let tags (v : V) : {i : Fin k // roots i = v} ≃ Fin (k - headCard head S v) :=
    Fintype.equivFinOfCardEq (by
      have e : {i : Fin k // roots i = v} ≃ ↥(univ.filter (fun i : Fin k => roots i = v)) :=
        Equiv.subtypeEquivRight fun i => by simp
      rw [Fintype.card_congr e, Fintype.card_coe, hcount])
  let e : Fin k ≃ DeficitSlot head (S := S) (k := k) :=
    (Equiv.sigmaFiberEquiv roots).symm.trans (Equiv.sigmaCongrRight tags)
  refine ⟨⟨⟨e, fun _ => rfl⟩⟩, ?_⟩
  intro v
  rw [partitionAt v]
  simpa only [Fintype.card_fin] using (card_le_univ (univ.filter fun i : Fin k => roots i ≠ v))

/-- The exact augmented set realizes any original free-root packing. -/
theorem augmented_of_free {S : Finset A} {k : ℕ} (h : InputFeasible tail head k none S) :
    (∀ v, headCard head S v ≤ k) ∧
    InputFeasible (augmentedTail tail)
      (augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V))
      k (some none) (addDeficitArcs head S k) := by
  obtain ⟨pieces, part, tree⟩ := h
  choose roots _ trees using tree
  obtain ⟨⟨⟨tag, ht⟩⟩, counts⟩ := placements_by_deficit tail head part roots trees
  let aug (i : Fin k) := (pieces i).disjSum {tag i}
  refine ⟨counts, aug, ⟨?_, ?_⟩, ?_⟩
  · intro a
    cases a with
    | inl a =>
      simpa only [addDeficitArcs, aug, inl_mem_disjSum] using part.covers a
    | inr b =>
      simp only [addDeficitArcs, aug, inr_mem_disjSum, mem_univ, true_iff, mem_singleton]
      obtain ⟨i, hi⟩ := tag.surjective b
      exact ⟨i, hi.symm⟩
  · intro a i j hi hj
    cases a with
    | inl a => exact part.unique (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
    | inr b =>
      apply tag.injective
      exact (mem_singleton.mp (inr_mem_disjSum.mp hi)).symm.trans
        (mem_singleton.mp (inr_mem_disjSum.mp hj))
  · intro i
    refine ⟨none, fun _ h => Option.some.inj h, ?_⟩
    apply (inputTree_augmented_one_iff tail head Sigma.fst _ _).mpr
    rw [ht]
    exact trees i

/-- An actual executable free-root feasibility test. -/
def freeAccept (S : Finset A) (k : ℕ) : Bool :=
  decide (S.card = k * (Fintype.card V - 1)) &&
    decide (((univ : Finset V).filter fun v => k < headCard head S v) = ∅) &&
      rootedAccept (augmentedTail tail)
        (augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V))
        (addDeficitArcs head S k) none k

theorem freeAccept_correct [Nonempty V] (S : Finset A) (k : ℕ) :
    freeAccept tail head S k = true ↔ InputFeasible tail head k none S := by
  have counts : ((univ : Finset V).filter fun v => k < headCard head S v) = ∅ ↔
      ∀ v, headCard head S v ≤ k := by
    rw [eq_empty_iff_forall_notMem]
    simp
  simp only [freeAccept, Bool.and_eq_true, decide_eq_true_eq, counts, rootedAccept_correct]
  constructor
  · rintro ⟨⟨hsize, hdegree⟩, h⟩
    exact free_of_deficit_augmentation tail head hdegree hsize h
  · intro h
    obtain ⟨hdegree, ht⟩ := augmented_of_free tail head h
    exact ⟨⟨inputFeasible_card tail head h, hdegree⟩, ht⟩

end ArborescenceDistances
