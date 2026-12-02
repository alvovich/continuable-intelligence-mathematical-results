import ArborescenceDistances.QuotientMoves
import Mathlib.Data.Finset.Sort

/-! # A computable original representative of every capacity-correct count vector -/

namespace ArborescenceDistances

open Finset

section Representatives

variable {A I : Type*} [DecidableEq I] [Fintype I] [LinearOrder A]
variable (arcs : Finset A) (key : A → Option I)

/-- Select the first requested number of original identifiers from one coordinate. -/
def takeClass (i : I) (n : ℕ) : Finset A :=
  (((arcs.filter (fun a => key a = some i)).sort).take n).toFinset

omit [Fintype I] in
theorem takeClass_subset (i : I) (n : ℕ) :
    takeClass arcs key i n ⊆ arcs.filter (fun a => key a = some i) := by
  intro a ha
  apply (mem_sort (r := (· ≤ ·))).mp
  exact List.mem_of_mem_take (List.mem_toFinset.mp ha)

omit [Fintype I] in
theorem card_takeClass (i : I) (n : ℕ) :
    (takeClass arcs key i n).card = min n (arcs.filter (fun a => key a = some i)).card := by
  unfold takeClass
  rw [List.toFinset_card_of_nodup ((sort_nodup _ (· ≤ ·)).sublist (List.take_sublist _ _)),
    List.length_take, length_sort]

/-- The canonical collection of actual arc identifiers with the requested coordinates. -/
def canonicalCandidate (profile : I → ℕ) : Finset A :=
  univ.biUnion fun i => takeClass arcs key i (profile i)

theorem canonicalCandidate_filter (profile : I → ℕ) (i : I) :
    (canonicalCandidate arcs key profile).filter (fun a => key a = some i) =
      takeClass arcs key i (profile i) := by
  ext a
  simp only [canonicalCandidate, mem_filter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, h⟩, hi⟩
    have hk := (mem_filter.mp (takeClass_subset arcs key j (profile j) h)).2
    obtain rfl : i = j := Option.some.inj (hi.symm.trans hk)
    exact h
  · intro h
    exact ⟨⟨i, h⟩, (mem_filter.mp (takeClass_subset arcs key i (profile i) h)).2⟩

theorem canonicalCandidate_supported (profile : I → ℕ) {a : A}
    (h : a ∈ canonicalCandidate arcs key profile) : a ∈ arcs ∧ ∃ i, key a = some i := by
  simp only [canonicalCandidate, mem_biUnion, mem_univ, true_and] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨h, e⟩ := mem_filter.mp (takeClass_subset arcs key i (profile i) hi)
  exact ⟨h, i, e⟩

/-- Capacities are checked by a scan of compact coordinates. -/
def capacityOK (profile : I → ℕ) : Bool :=
  decide (∀ i, profile i ≤ (arcs.filter (fun a => key a = some i)).card)

theorem capacityOK_iff (profile : I → ℕ) :
    capacityOK arcs key profile = true ↔
      ∀ i, ((canonicalCandidate arcs key profile).filter (fun a => key a = some i)).card =
        profile i := by
  simp only [capacityOK, decide_eq_true_eq, canonicalCandidate_filter, card_takeClass,
    min_eq_left_iff]

end Representatives

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b) [Fintype V] [DecidableEq V] [LinearOrder A]

/-- Compute the compact key only on real identifiers belonging to the factor. -/
def compactKey (c : Fin (b + 1)) (S T : Finset A) (a : A) : Option (D.BlockClass c) :=
  if h : D.block (D.head a) = c then
    some (D.clip c (D.tail a), ⟨D.head a, h⟩, decide (a ∈ S), decide (a ∈ T))
  else none

omit [Fintype V] [DecidableEq V] [LinearOrder A] in
theorem keyProjection_injective (c : Fin (b + 1)) : Function.Injective (D.keyProjection c) := by
  rintro ⟨l, v, ps, pt⟩ ⟨l', v', ps', pt'⟩ h
  obtain ⟨eqtail, eh⟩ := Prod.mk.inj h
  obtain ⟨eqhead, eqbits⟩ := Prod.mk.inj eh
  have hl : l = l' := by
    cases l <;> cases l'
    · rfl
    · cases eqtail
    · cases eqtail
    · exact congrArg some (Subtype.ext (Option.some.inj eqtail))
  obtain rfl : v = v' := Subtype.ext eqhead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqbits
  subst l'
  rfl

omit [Fintype V] [DecidableEq V] in
theorem compactKey_exact (c : Fin (b + 1)) (S T : Finset A) {a : A} (p : D.BlockClass c) :
    D.compactKey c S T a = some p ↔ D.refinedKey c S T a = D.keyProjection c p := by
  by_cases hc : D.block (D.head a) = c
  · rw [compactKey, dif_pos hc, Option.some.injEq, ← (D.keyProjection_injective c).eq_iff]
    simp only [keyProjection, D.map_clip, refinedKey]
  · rw [compactKey, dif_neg hc]
    constructor
    · intro h
      cases h
    · intro h
      have he := congrArg (fun q : Option V × V × Bool × Bool => q.2.1) h
      change D.head a = p.2.1.1 at he
      exact (hc (he.symm ▸ p.2.1.2)).elim

omit [Fintype V] [DecidableEq V] in
theorem supported_of_compactKey (c : Fin (b + 1)) (S T : Finset A) {a : A} {p : D.BlockClass c}
    (h : D.compactKey c S T a = some p) : D.block (D.head a) = c := by
  have hh := (D.compactKey_exact c S T p).mp h
  have he := congrArg (fun q : Option V × V × Bool × Bool => q.2.1) hh
  change D.head a = p.2.1.1 at he
  exact he.symm ▸ p.2.1.2

end Digraph
end ArborescenceDistances
