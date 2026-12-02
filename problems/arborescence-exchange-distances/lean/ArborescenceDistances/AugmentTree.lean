import ArborescenceDistances.RootedCheck

/-! # Adding exactly one tagged root arc to a spanning tree -/

namespace ArborescenceDistances

open Finset Relation

variable {A B V : Type*}

/-- Old edges retain both endpoints; tagged root edges start at the added root. -/
def augmentedTail (tail : A → V) : A ⊕ B → Option V :=
  Sum.elim (some ∘ tail) (fun _ => none)

/-- A tagged root arc records its original head. -/
def augmentedHead (head : A → V) (slotHead : B → V) : A ⊕ B → Option V :=
  Sum.elim (some ∘ head) (some ∘ slotHead)

variable (tail head : A → V) (slotHead : B → V)

private theorem direct_old_path {S : Finset A} {P : Finset B} {x y : V}
    (hw : ReflTransGen (fun u v => ∃ a ∈ S, tail a = u ∧ head a = v) x y) :
    ReflTransGen (fun u v => ∃ a ∈ S.disjSum P,
      augmentedTail tail a = u ∧ augmentedHead head slotHead a = v) (some x) (some y) := by
  induction hw with
  | refl => exact .refl
  | @tail u v _ h ih =>
    obtain ⟨a, ha, hu, hv⟩ := h
    exact ih.tail ⟨.inl a, inl_mem_disjSum.mpr ha, congrArg some hu, congrArg some hv⟩

private theorem original_after_root {S : Finset A} {slot : B} {z : Option V}
    (hw : ReflTransGen (fun u v => ∃ a ∈ S.disjSum {slot},
      augmentedTail tail a = u ∧ augmentedHead head slotHead a = v) none z) :
    ∀ w, z = some w →
      ReflTransGen (fun u v => ∃ a ∈ S, tail a = u ∧ head a = v) (slotHead slot) w := by
  induction hw with
  | refl => intro w h; contradiction
  | @tail u v _ e ih =>
    intro w hwv
    obtain ⟨a, ha, hu, hv⟩ := e
    rw [hwv] at hv
    cases a with
    | inl a =>
      have hprev := ih (tail a) hu.symm
      exact hprev.tail ⟨a, inl_mem_disjSum.mp ha, rfl, Option.some.inj hv⟩
    | inr tag =>
      have htag := mem_singleton.mp (inr_mem_disjSum.mp ha)
      subst tag
      have hr : slotHead slot = w := Option.some.inj hv
      subst w
      exact .refl

variable [DecidableEq V]

/-- Counts at original heads split exactly into original and added identifiers. -/
theorem headCard_augmented (S : Finset A) (P : Finset B) (v : V) :
    headCard (augmentedHead head slotHead) (S.disjSum P) (some v) =
      headCard head S v + headCard slotHead P v := by
  unfold headCard
  have he : (S.disjSum P).filter (fun a => augmentedHead head slotHead a = some v) =
      (S.filter fun a => head a = v).disjSum (P.filter fun p => slotHead p = v) := by
    ext a
    cases a with
    | inl a =>
      rw [mem_filter, Finset.inl_mem_disjSum, Finset.inl_mem_disjSum, mem_filter]
      change (a ∈ S ∧ some (head a) = some v) ↔ a ∈ S ∧ head a = v
      rw [Option.some.injEq]
    | inr a =>
      rw [mem_filter, Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, mem_filter]
      change (a ∈ P ∧ some (slotHead a) = some v) ↔ a ∈ P ∧ slotHead a = v
      rw [Option.some.injEq]
  rw [he, card_disjSum]

theorem headCard_augmented_none (S : Finset A) (P : Finset B) :
    headCard (augmentedHead head slotHead) (S.disjSum P) none = 0 := by
  unfold headCard
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hn := (mem_filter.mp ha).2
  cases a <;> exact (Option.some_ne_none _ hn).elim

/-- A tree using exactly one added root identifier is the original tree at its head. -/
theorem inputTree_augmented_one_iff (S : Finset A) (slot : B) :
    InputTree (augmentedTail tail) (augmentedHead head slotHead)
        (S.disjSum {slot}) none ↔ InputTree tail head S (slotHead slot) := by
  have hd (v : V) : headCard slotHead {slot} v = if v = slotHead slot then 1 else 0 := by
    rw [headCard, filter_singleton]
    by_cases hv : v = slotHead slot <;> simp [hv, eq_comm]
  constructor
  · intro ht
    constructor
    · intro v
      change headCard head S v = _
      have h := ht.1 (some v)
      change headCard (augmentedHead head slotHead) (S.disjSum {slot}) (some v) = _ at h
      rw [headCard_augmented, hd] at h
      by_cases hv : v = slotHead slot <;> simp [hv] at h ⊢ <;> omega
    · intro v
      exact original_after_root tail head slotHead (ht.2 (some v)) v rfl
  · intro h
    constructor
    · intro v
      cases v with
      | none => exact headCard_augmented_none head slotHead S {slot}
      | some v =>
        change headCard (augmentedHead head slotHead) (S.disjSum {slot}) (some v) = _
        have ht : headCard head S v = _ := h.1 v
        rw [headCard_augmented, hd, ht]
        by_cases hv : v = slotHead slot <;> simp [hv]
    · intro v
      cases v with
      | none => exact .refl
      | some v =>
        have first : ReflTransGen (fun u w => ∃ a ∈ S.disjSum {slot},
            augmentedTail tail a = u ∧ augmentedHead head slotHead a = w)
            none (some (slotHead slot)) :=
          ReflTransGen.single ⟨.inr slot, inr_mem_disjSum.mpr (mem_singleton_self _), rfl, rfl⟩
        exact first.trans (direct_old_path tail head slotHead (h.2 v))

/-- A spanning rooted tree in the augmented graph uses at least one right arc. -/
theorem augmented_tree_right_nonempty [Nonempty V] {U : Finset (A ⊕ B)}
    (h : InputTree (augmentedTail tail) (augmentedHead head slotHead) U none) :
    U.toRight.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hp := h.2 (some v)
  rcases hp.cases_head with h | ⟨w, ⟨a, ha, ht, hh⟩, _⟩
  · cases h
  · cases a with
    | inl a => exact (Option.some_ne_none _ ht).elim
    | inr b => exact ⟨b, mem_toRight.mpr ha⟩

end ArborescenceDistances
