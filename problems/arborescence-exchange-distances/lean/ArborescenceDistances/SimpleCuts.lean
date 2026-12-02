import ArborescenceDistances.LocalCuts
import ArborescenceDistances.Bounds

/-! # Incoming cuts in a loopless simple block -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [DecidableEq V]
variable (tail head : A → V)

/-- A simple loopless input has at most one arc with each ordered pair of endpoints. -/
def SimpleInput : Prop :=
  (∀ a, tail a ≠ head a) ∧ Function.Injective (fun a => (tail a, head a))

/-- Selected identifiers having both endpoints in the specified cut. -/
def internalArcs (S : Finset A) (X : Finset V) : Finset A :=
  S.filter fun a => head a ∈ X ∧ tail a ∈ X

@[simp] theorem mem_internalArcs {S : Finset A} {X : Finset V} {a : A} :
    a ∈ internalArcs tail head S X ↔ a ∈ S ∧ head a ∈ X ∧ tail a ∈ X := by
  simp [internalArcs]

theorem cut_add_internal (S : Finset A) (X : Finset V) :
    (enteringArcs tail head S X).card + (internalArcs tail head S X).card =
      ∑ v ∈ X, headCard head S v := by
  classical
  rw [show (∑ v ∈ X, headCard head S v) = (S.filter fun a => head a ∈ X).card from
    sum_card_fiberwise_eq_card_filter S X head]
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_union, mem_enteringArcs, mem_internalArcs, mem_filter]
    tauto
  · exact disjoint_left.mpr fun a ha hb =>
      ((mem_enteringArcs tail head).mp ha).2.2 (((mem_internalArcs tail head).mp hb).2.2)

theorem internal_card_le {S : Finset A} {X : Finset V}
    (hloop : ∀ a ∈ internalArcs tail head S X, tail a ≠ head a)
    (hinj : Set.InjOn (fun a => (tail a, head a)) (internalArcs tail head S X)) :
    (internalArcs tail head S X).card ≤ X.card * (X.card - 1) := by
  have hbound : (internalArcs tail head S X).card ≤ X.offDiag.card :=
    card_le_card_of_injOn (fun a => (tail a, head a)) (by
      intro a ha
      have h := (mem_internalArcs tail head).mp ha
      exact mem_offDiag.mpr ⟨h.2.2, h.2.1, hloop a ha⟩) hinj
  rw [offDiag_card] at hbound
  rw [Nat.mul_sub_left_distrib, mul_one]
  exact hbound

/-- A proper cut with at most `k` nonroot vertices is automatic under simplicity. -/
theorem cut_of_simple_internal {S : Finset A} {X : Finset V} {root : V} {k : ℕ}
    (hdegree : RootedDegree head S root k) (hx : X.Nonempty) (hr : root ∉ X)
    (hsmall : X.card ≤ k)
    (hloop : ∀ a ∈ internalArcs tail head S X, tail a ≠ head a)
    (hinj : Set.InjOn (fun a => (tail a, head a)) (internalArcs tail head S X)) :
    k ≤ (enteringArcs tail head S X).card := by
  apply cut_at_least_k hx.card_pos hsmall ?_ (internal_card_le tail head hloop hinj)
  rw [cut_add_internal]
  calc
    (∑ v ∈ X, headCard head S v) = ∑ _v ∈ X, k :=
      sum_congr rfl fun v hv => by
        have hvr : v ≠ root := fun he => hr (he ▸ hv)
        simpa only [if_neg hvr] using hdegree v
    _ = k * X.card := by simp [Nat.mul_comm]

namespace Digraph
variable {b : ℕ} (D : Digraph V A b)

omit [DecidableEq V] in
private theorem clip_not_none_of_block (c : Fin (b + 1)) {u : V} (h : D.block u = c) :
    D.clip c u ≠ none := by simp [clip, h]

omit [DecidableEq V] in
private theorem block_of_clip_not_none (c : Fin (b + 1)) {u : V} (h : D.clip c u ≠ none) :
    D.block u = c := by
  contrapose! h
  simp [clip, h]

/-- Clipping merges no ordered pair of internal endpoints in a cut avoiding the dummy root. -/
theorem clipped_internal_simple (hs : SimpleInput D.tail D.head) {S : Finset A}
    {c : Fin (b + 1)} {X : Finset (Option {v // D.block v = c})} (hx : none ∉ X) :
    (∀ a ∈ internalArcs (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S X,
      D.clip c (D.tail a) ≠ D.clip c (D.head a)) ∧
    Set.InjOn (fun a => (D.clip c (D.tail a), D.clip c (D.head a)))
      (internalArcs (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S X) := by
  have blocks {a : A}
      (ha : a ∈ internalArcs (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S X) :
      D.block (D.tail a) = c ∧ D.block (D.head a) = c := by
    have h := (mem_internalArcs (D.clip c ∘ D.tail) (D.clip c ∘ D.head)).mp ha
    constructor
    · exact D.block_of_clip_not_none c (fun he => hx (he ▸ h.2.2))
    · exact D.block_of_clip_not_none c (fun he => hx (he ▸ h.2.1))
  have unclipped {u v : V} (hu : D.block u = c) (hv : D.block v = c)
      (h : D.clip c u = D.clip c v) : u = v := by
    change D.clip c u = _ at h
    simpa [clip, hu, hv] using h
  refine ⟨fun a ha he => hs.1 a (unclipped (blocks ha).1 (blocks ha).2 he), ?_⟩
  intro a ha e he h
  apply hs.2
  exact Prod.ext (unclipped (blocks ha).1 (blocks he).1 (congrArg Prod.fst h))
    (unclipped (blocks ha).2 (blocks he).2 (congrArg Prod.snd h))

end Digraph
end ArborescenceDistances
