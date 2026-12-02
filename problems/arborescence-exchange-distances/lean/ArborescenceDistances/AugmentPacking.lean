import ArborescenceDistances.AugmentTree
import Mathlib.Data.Fintype.Sigma

/-! # Exact deficit-root augmentation on finite selected arc sets -/

namespace ArborescenceDistances

open Finset

variable {A B V : Type*} [DecidableEq V]
variable (tail head : A → V) (slotHead : B → V)

/-- Removing the single added root arc of each tree gives a free-root packing. -/
theorem free_of_augmented_fixed [Nonempty V] {S : Finset A} {P : Finset B} {k : ℕ}
    (hP : P.card = k)
    (h : InputFeasible (augmentedTail tail) (augmentedHead head slotHead)
      k (some none) (S.disjSum P)) : InputFeasible tail head k none S := by
  obtain ⟨pieces, part, trees⟩ := h
  have actual (i : Fin k) :
      InputTree (augmentedTail tail) (augmentedHead head slotHead) (pieces i) none := by
    obtain ⟨r, hr, ht⟩ := trees i
    rwa [hr none rfl] at ht
  have rightPart : Partition P (fun i => (pieces i).toRight) := by
    constructor
    · intro a
      simpa only [inr_mem_disjSum, mem_toRight] using part.covers (.inr a)
    · intro a i j hi hj
      exact part.unique (mem_toRight.mp hi) (mem_toRight.mp hj)
  have hsum : (∑ i : Fin k, (pieces i).toRight.card) = k := rightPart.card.symm.trans hP
  have hlo (i : Fin k) : 1 ≤ (pieces i).toRight.card :=
    card_pos.mpr (augmented_tree_right_nonempty tail head slotHead (actual i))
  have hone (i : Fin k) : (pieces i).toRight.card = 1 := by
    by_contra hn
    have strict : (1 : ℕ) < (pieces i).toRight.card := lt_of_le_of_ne (hlo i) (Ne.symm hn)
    have hm : (∑ _j : Fin k, 1) < ∑ j, (pieces j).toRight.card :=
      sum_lt_sum (fun j _ => hlo j) ⟨i, mem_univ _, strict⟩
    simp [hsum] at hm
  have leftPart : Partition S (fun i => (pieces i).toLeft) := by
    constructor
    · intro a
      simpa only [inl_mem_disjSum, mem_toLeft] using part.covers (.inl a)
    · intro a i j hi hj
      exact part.unique (mem_toLeft.mp hi) (mem_toLeft.mp hj)
  refine ⟨_, leftPart, fun i => ?_⟩
  obtain ⟨a, ha⟩ := card_eq_one.mp (hone i)
  have hv : (pieces i).toLeft.disjSum {a} = pieces i := by
    rw [← ha, toLeft_disjSum_toRight]
  have ht : InputTree (augmentedTail tail) (augmentedHead head slotHead)
      ((pieces i).toLeft.disjSum {a}) none := by
    rw [hv]
    exact actual i
  refine ⟨slotHead a, ?_, (inputTree_augmented_one_iff tail head slotHead _ _).mp ht⟩
  intro v hv'
  cases hv'

variable [Fintype V]
variable {S : Finset A} {k : ℕ}

/-- One right-arc identifier per head deficit, with separate parallel identifiers. -/
abbrev DeficitSlot := Σ v : V, Fin (k - headCard head S v)

/-- The exact chosen augmentation of an arc set. -/
def addDeficitArcs (S : Finset A) (k : ℕ) : Finset (A ⊕ DeficitSlot head (S := S) (k := k)) :=
  S.disjSum univ

/-- The full set of right identifiers has total size `k` in the free-root size regime. -/
theorem deficit_slots_card
    (hdegree : ∀ v, headCard head S v ≤ k)
    (hsize : S.card = k * (Fintype.card V - 1)) [Nonempty V] :
    Fintype.card (DeficitSlot head (S := S) (k := k)) = k := by
  have hs : (∑ v : V, headCard head S v) = S.card := by
    simpa [headCard] using (sum_card_fiberwise_eq_card_filter S (univ : Finset V) head)
  have hn : 0 < Fintype.card V := Fintype.card_pos
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_tsub_distrib (univ : Finset V) (fun v _ => hdegree v), sum_const, card_univ,
    smul_eq_mul, hs, hsize, Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm k (Fintype.card V)]
  have hz : k ≤ Fintype.card V * k := by
    simpa using (Nat.mul_le_mul_right k (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn)))
  omega

/-- The full old set and its explicitly tagged deficits recover the original packing. -/
theorem free_of_deficit_augmentation [Nonempty V]
    (hdegree : ∀ v, headCard head S v ≤ k)
    (hsize : S.card = k * (Fintype.card V - 1))
    (h : InputFeasible (augmentedTail tail)
      (augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V))
      k (some none) (addDeficitArcs head S k)) :
    InputFeasible tail head k none S := by
  apply free_of_augmented_fixed tail head Sigma.fst ?_ h
  rw [card_univ, deficit_slots_card head hdegree hsize]

end ArborescenceDistances
