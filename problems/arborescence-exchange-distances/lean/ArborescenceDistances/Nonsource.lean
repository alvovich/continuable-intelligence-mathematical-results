import ArborescenceDistances.SimpleCuts

/-! # Exact feasible states in a small simple nonsource component -/

namespace ArborescenceDistances

open Finset

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b) [DecidableEq V]

/-- Original entering identifiers in the selected arc set of a head block. -/
def dummyArcs (c : Fin (b + 1)) (S : Finset A) : Finset A :=
  S.filter fun a => D.block (D.tail a) ≠ c

omit [DecidableEq V] in
private theorem clip_eq_none_iff (c : Fin (b + 1)) (v : V) :
    D.clip c v = none ↔ D.block v ≠ c := by
  by_cases h : D.block v = c <;> simp [clip, h]

variable [Fintype V]
variable {c : Fin (b + 1)}

private theorem full_cut_eq_dummyArcs {S : Finset A} (support : ∀ a ∈ S, D.block (D.head a) = c) :
    enteringArcs (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S
      (univ.erase (none : Option {v // D.block v = c})) = D.dummyArcs c S := by
  ext a
  simp only [mem_enteringArcs, mem_erase, mem_univ, and_true, mem_filter, dummyArcs,
    Function.comp_apply, clip_eq_none_iff, not_not]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
    ⟨h.1, fun he => (D.clip_eq_none_iff c _).mp he (support a h.1), h.2⟩⟩

omit [Fintype V] in
private theorem clip_head_count_none {S : Finset A} (support : ∀ a ∈ S, D.block (D.head a) = c) :
    headCard (D.clip c ∘ D.head) S none = 0 := by
  unfold headCard
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (D.clip_eq_none_iff c _).mp (mem_filter.mp ha).2 (support a (mem_filter.mp ha).1)

omit [Fintype V] in
private theorem clip_head_count_some {S : Finset A} (v : {v // D.block v = c}) :
    headCard (D.clip c ∘ D.head) S (some v) = headCard D.head S v.1 := by
  unfold headCard
  congr 1
  ext a
  simp only [mem_filter, Function.comp_apply, D.clip_eq_some_iff]

omit [Fintype V] in
private theorem rootedDegree_dummy_iff {S : Finset A} {k : ℕ}
    (support : ∀ a ∈ S, D.block (D.head a) = c) :
    RootedDegree (D.clip c ∘ D.head) S none k ↔
      ∀ v, D.block v = c → headCard D.head S v = k := by
  constructor
  · intro d v hv
    simpa only [D.clip_head_count_some, Option.some_ne_none, if_false] using d (some ⟨v, hv⟩)
  · intro d v
    cases v with
    | none => exact D.clip_head_count_none support
    | some v =>
      exact (D.clip_head_count_some v).trans (d v.1 v.2)

/-- A small simple nonsource block is feasible exactly when it has the prescribed
head counts and at least `k` original entering arcs. -/
theorem small_nonsource_feasible_iff {k : ℕ} {fixed : Option V} {S : Finset A} (hc : c ≠ 0)
    (simple : SimpleInput D.tail D.head)
    (small : Fintype.card {v // D.block v = c} ≤ k + 1)
    (support : ∀ a ∈ S, D.block (D.head a) = c) :
    D.LocalFeasible k fixed c S ↔
      (∀ v, D.block v = c → headCard D.head S v = k) ∧ k ≤ (D.dummyArcs c S).card := by
  let W := (univ : Finset (Option {v // D.block v = c})).erase none
  have hWnon : W.Nonempty := by
    obtain ⟨v, hv⟩ := D.nonemptyBlock c
    exact ⟨some ⟨v, hv⟩, mem_erase.mpr ⟨Option.some_ne_none _, mem_univ _⟩⟩
  have hn : none ∉ W := notMem_erase _ _
  have hWcard : W.card = Fintype.card {v // D.block v = c} := by
    simp only [W, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option]
    omega
  have heq := D.full_cut_eq_dummyArcs support
  change enteringArcs _ _ _ W = _ at heq
  rw [D.nonsource_feasible_iff_cuts hc support, D.rootedDegree_dummy_iff support]
  constructor
  · rintro ⟨deg, cuts⟩
    refine ⟨deg, ?_⟩
    rw [← heq]
    exact cuts W hWnon hn
  · rintro ⟨deg, count⟩
    refine ⟨deg, ?_⟩
    intro X hX hnon
    by_cases hXW : X = W
    · subst X
      rwa [heq]
    have hs : X ⊆ W := fun x hx => mem_erase.mpr ⟨fun he => hnon (he ▸ hx), mem_univ _⟩
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hXW⟩)
    have hsmall : X.card ≤ k := by omega
    have ⟨hloop, hinj⟩ := D.clipped_internal_simple simple (S := S) hnon
    exact cut_of_simple_internal _ _ ((D.rootedDegree_dummy_iff support).mpr deg)
      hX hnon hsmall hloop hinj

end Digraph

end ArborescenceDistances
