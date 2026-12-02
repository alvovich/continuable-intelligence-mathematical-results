import ArborescenceDistances.FreeRootCheck
import ArborescenceDistances.SimpleCuts

/-! # Every size-correct selection in a small simple free-root block is feasible -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [DecidableEq V] [Fintype V]
variable (tail head : A → V) (S : Finset A) (k : ℕ)

private theorem deficit_count (v : V) :
    headCard (Sigma.fst : DeficitSlot head (S := S) (k := k) → V) univ v =
      k - headCard head S v := by
  let F := (univ : Finset (DeficitSlot head (S := S) (k := k))).filter fun a => a.1 = v
  let e : F ≃ Fin (k - headCard head S v) :=
    { toFun := fun x => (mem_filter.mp x.2).2 ▸ x.1.2
      invFun := fun i => ⟨⟨v, i⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨w,j⟩, hj⟩
        have he : w = v := (mem_filter.mp hj).2
        subst w
        rfl
      right_inv := fun _ => rfl }
  change F.card = _
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e

/-- Deficit augmentation provides precisely (k) incoming arcs at every original head. -/
theorem deficit_rootedDegree (deg : ∀ v, headCard head S v ≤ k) :
    RootedDegree (augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V))
      (addDeficitArcs head S k) none k := by
  intro z
  cases z with
  | none => exact headCard_augmented_none head Sigma.fst S univ
  | some v =>
    change headCard (augmentedHead head Sigma.fst) (S.disjSum univ) (some v) = k
    rw [headCard_augmented, deficit_count head S k v]
    exact Nat.add_sub_of_le (deg v)

private theorem augmented_full_cut :
    enteringArcs (augmentedTail tail)
        (augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V))
        (addDeficitArcs head S k) (univ.erase (none : Option V)) =
      (∅ : Finset A).disjSum univ := by
  ext a
  cases a with
  | inl a =>
    simp only [inl_mem_disjSum, notMem_empty, iff_false]
    intro hm
    obtain ⟨_, _, ht⟩ := (mem_enteringArcs _ _).mp hm
    apply ht
    change some (tail a) ∈ univ.erase (none : Option V)
    exact mem_erase.mpr ⟨Option.some_ne_none _, mem_univ _⟩
  | inr e =>
    simp only [inr_mem_disjSum, mem_univ, iff_true]
    apply (mem_enteringArcs _ _).mpr
    refine ⟨inr_mem_disjSum.mpr (mem_univ _), ?_, notMem_erase _ _⟩
    change some e.1 ∈ univ.erase (none : Option V)
    exact mem_erase.mpr ⟨Option.some_ne_none _, mem_univ _⟩

private theorem augmented_internal_simple
    (loop : ∀ a ∈ S, tail a ≠ head a)
    (unique : Set.InjOn (fun a => (tail a, head a)) S) {X : Finset (Option V)}
    (hX : none ∉ X) :
    let T := augmentedTail (B := DeficitSlot head (S := S) (k := k)) tail
    let H := augmentedHead head (Sigma.fst : DeficitSlot head (S := S) (k := k) → V)
    let J := internalArcs T H (addDeficitArcs head S k) X
    (∀ a ∈ J, T a ≠ H a) ∧ Set.InjOn (fun a => (T a, H a)) (J : Set _) := by
  intro T H J
  have old (a : A ⊕ DeficitSlot head (S := S) (k := k)) (ha : a ∈ J) :
      ∃ b ∈ S, a = .inl b := by
    have hb : a ∈ addDeficitArcs head S k ∧ H a ∈ X ∧ T a ∈ X :=
      (mem_internalArcs _ _).mp ha
    cases a with
    | inl a => exact ⟨a, inl_mem_disjSum.mp hb.1, rfl⟩
    | inr _ => exact (hX hb.2.2).elim
  constructor
  · intro a ha he
    obtain ⟨b, hb, rfl⟩ := old a ha
    exact loop b hb (Option.some.inj he)
  · intro a ha e he hp
    obtain ⟨a', ha', rfl⟩ := old a ha
    obtain ⟨e', he', rfl⟩ := old e he
    congr 1
    exact unique ha' he' (Prod.ext (Option.some.inj (congrArg Prod.fst hp))
      (Option.some.inj (congrArg Prod.snd hp)))

/-- The free-root source factor is a Johnson graph in the simple size-`k+1` case. -/
theorem small_simple_free_of_size [Nonempty V]
    (small : Fintype.card V ≤ k + 1)
    (count : S.card = k * (Fintype.card V - 1))
    (deg : ∀ v, headCard head S v ≤ k)
    (loop : ∀ a ∈ S, tail a ≠ head a)
    (unique : Set.InjOn (fun a => (tail a, head a)) S) :
    InputFeasible tail head k none S := by
  apply free_of_deficit_augmentation tail head deg count
  apply inputFeasible_fixed_of_cuts _ _ (deficit_rootedDegree head S k deg)
  intro X hX hnone
  let F := (univ : Finset (Option V)).erase none
  have hcard : F.card = Fintype.card V := by
    simp only [F, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option]
    omega
  by_cases he : X = F
  · subst X
    change k ≤ (enteringArcs _ _ _ (univ.erase (none : Option V))).card
    rw [augmented_full_cut, card_disjSum, card_empty, zero_add, card_univ,
      deficit_slots_card _ deg count]
  · have hXF : X ⊆ F := fun v hv => mem_erase.mpr ⟨fun hv' => hnone (hv' ▸ hv), mem_univ _⟩
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXF, he⟩)
    have hsmall : X.card ≤ k := by omega
    obtain ⟨ho, hi⟩ := augmented_internal_simple tail head S k loop unique hnone
    exact cut_of_simple_internal _ _ (deficit_rootedDegree head S k deg)
      hX hnone hsmall ho hi

end ArborescenceDistances
