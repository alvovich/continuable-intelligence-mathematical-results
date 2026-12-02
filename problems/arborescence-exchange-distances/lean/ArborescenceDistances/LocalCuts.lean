import ArborescenceDistances.RootedPacking

/-! # Rooted cut tests on the actual collapsed nonsource factors -/

namespace ArborescenceDistances

open Finset Relation

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)

/-- On a head block, the clipped vertex is either its original vertex or the dummy root. -/
def clip (c : Fin (b + 1)) (v : V) : Option {u // D.block u = c} :=
  if h : D.block v = c then some ⟨v, h⟩ else none

theorem map_clip (c : Fin (b + 1)) (v : V) :
    (D.clip c v).map Subtype.val = D.localTail c v := by
  by_cases h : D.block v = c <;> simp [clip, localTail, h]

theorem clip_eq_some_iff (c : Fin (b + 1)) (v : V) (u : {u // D.block u = c}) :
    D.clip c v = some u ↔ v = u.1 := by
  by_cases h : D.block v = c
  · simp only [clip, dif_pos h, Option.some.injEq, Subtype.ext_iff]
  · have h' : v ≠ u.1 := fun he => h (he ▸ u.2)
    simp [clip, h, h']

private theorem clip_head_ne_none {S : Finset A} {c : Fin (b + 1)}
    (h : ∀ a ∈ S, D.block (D.head a) = c) :
    ∀ a ∈ S, D.clip c (D.head a) ≠ none := by
  intro a ha
  simp [clip, h a ha]

private theorem collapse_local_reaches {S : Finset A} {c : Fin (b + 1)} {x y : Option V}
    (w : D.LocalReaches S c x y) :
    ReflTransGen (fun u v => ∃ a ∈ S, D.clip c (D.tail a) = u ∧ D.clip c (D.head a) = v)
      (x.bind (D.clip c)) (y.bind (D.clip c)) := by
  induction w with
  | refl => exact .refl
  | @tail u v p step ih =>
    obtain ⟨a, ha, _, ht, hv⟩ := step
    refine ih.tail ⟨a, ha, ?_, ?_⟩
    · rw [← ht]
      by_cases h : D.block (D.tail a) = c <;> simp [localTail, clip, h]
    · rw [← hv]
      rfl

private theorem expand_local_reaches {S : Finset A} {c : Fin (b + 1)}
    (sub : ∀ a ∈ S, D.block (D.head a) = c)
    {x y : Option {v // D.block v = c}}
    (w : ReflTransGen (fun u v => ∃ a ∈ S, D.clip c (D.tail a) = u ∧ D.clip c (D.head a) = v) x y) :
    D.LocalReaches S c (x.map Subtype.val) (y.map Subtype.val) := by
  induction w with
  | refl => exact .refl
  | @tail u v p step ih =>
    obtain ⟨a, ha, ht, hv⟩ := step
    refine ih.tail ⟨a, ha, sub a ha, ?_, ?_⟩
    · rw [← ht, D.map_clip]
    · rw [← hv, D.map_clip]
      simp [localTail, sub a ha]

variable [DecidableEq V]

private theorem clip_incoming {S : Finset A} (c : Fin (b + 1))
    (v : {u // D.block u = c}) :
    S.filter (fun a => D.clip c (D.head a) = some v) = D.Incoming S v.1 := by
  ext a
  simp only [mem_filter, mem_incoming, D.clip_eq_some_iff]

/-- The rooted formulation after clipping has precisely the original local trees. -/
theorem localTree_none_iff_clipped {S : Finset A} {c : Fin (b + 1)} (hc : c ≠ 0)
    (support : ∀ a ∈ S, D.block (D.head a) = c) :
    D.LocalTree S c none ↔
        InputTree (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S none := by
  constructor
  · intro h
    constructor
    · intro v
      simp only [Function.comp_apply]
      cases v with
      | none =>
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hA := mem_filter.mp ha
        exact D.clip_head_ne_none support a hA.1 hA.2
      | some v =>
        have hh := h.indegree v.1 v.2
        simpa only [D.clip_incoming, Option.some_ne_none, if_false] using hh
    · intro v
      cases v with
      | none => exact .refl
      | some v =>
        have hw := D.collapse_local_reaches (h.reaches v.1 v.2)
        simpa [clip, v.2] using hw
  · intro h
    refine ⟨by simp [hc], support, ?_, ?_⟩
    · intro v hv
      have ht := h.1 (some ⟨v, hv⟩)
      simpa only [Function.comp_apply, D.clip_incoming, Option.some_ne_none, if_false] using ht
    · intro v hv
      simpa using D.expand_local_reaches support (h.2 (some ⟨v, hv⟩))

/-- A genuine nonsource factor is tested by rooted cuts, with no arc identifiers merged. -/
theorem nonsource_feasible_iff_clipped {k : ℕ} {fixed : Option V} {S : Finset A}
    {c : Fin (b + 1)} (hc : c ≠ 0) (support : ∀ a ∈ S, D.block (D.head a) = c) :
    D.LocalFeasible k fixed c S ↔
      InputFeasible (D.clip c ∘ D.tail) (D.clip c ∘ D.head) k (some none) S := by
  constructor
  · rintro ⟨pieces, part, trees⟩
    refine ⟨pieces, part, ?_⟩
    intro i
    obtain ⟨r, _, hi⟩ := trees i
    have hr : r = none := by simpa [hc] using hi.root
    subst r
    refine ⟨none, fun _ h => Option.some.inj h, (D.localTree_none_iff_clipped hc ?_).mp hi⟩
    exact fun a ha => support a (part.subset i ha)
  · rintro ⟨pieces, part, trees⟩
    refine ⟨pieces, part, ?_⟩
    intro i
    obtain ⟨r, hr, hi⟩ := trees i
    have hnone : r = none := hr none rfl
    subst r
    refine ⟨none, fun h => (hc h).elim, (D.localTree_none_iff_clipped hc ?_).mpr hi⟩
    exact fun a ha => support a (part.subset i ha)

theorem nonsource_feasible_iff_cuts [Finite V] {k : ℕ} {fixed : Option V} {S : Finset A}
    {c : Fin (b + 1)} (hc : c ≠ 0) (support : ∀ a ∈ S, D.block (D.head a) = c) :
    D.LocalFeasible k fixed c S ↔
      RootedDegree (D.clip c ∘ D.head) S none k ∧
      RootedCuts (D.clip c ∘ D.tail) (D.clip c ∘ D.head) S none k :=
  (D.nonsource_feasible_iff_clipped hc support).trans (inputFeasible_fixed_iff_constraints _ _)

end Digraph
end ArborescenceDistances
