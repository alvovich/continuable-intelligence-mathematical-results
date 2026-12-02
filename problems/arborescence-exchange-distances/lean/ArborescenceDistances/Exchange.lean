import ArborescenceDistances.Packing

/-!
# Exchanges affect exactly one head block

The arc counts are derived from the per-tree indegrees and are independent
of the packing and of the individual roots in the first block.
-/

namespace ArborescenceDistances

open Finset

variable {A : Type*} [DecidableEq A]

/-- A single deletion and insertion, expressed by the two set differences. -/
def Exchange (S T : Finset A) : Prop := (S \ T).card = 1 ∧ (T \ S).card = 1

theorem exchange_iff_erase_insert {S T : Finset A} :
    Exchange S T ↔ ∃ a ∈ S, ∃ e ∉ S, T = insert e (S.erase a) := by
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp hs
    obtain ⟨e, he⟩ := card_eq_one.mp ht
    have haa : a ∈ S \ T := by simp [ha]
    have hee : e ∈ T \ S := by simp [he]
    refine ⟨a, (mem_sdiff.mp haa).1, e, (mem_sdiff.mp hee).2, ?_⟩
    ext d
    simp only [mem_insert, mem_erase]
    constructor
    · intro hd
      by_cases hdS : d ∈ S
      · exact Or.inr ⟨fun h => (mem_sdiff.mp haa).2 (h ▸ hd), hdS⟩
      · have : d ∈ T \ S := mem_sdiff.mpr ⟨hd, hdS⟩
        exact Or.inl (by simpa [he] using this)
    · rintro (rfl | ⟨hne, hdS⟩)
      · exact (mem_sdiff.mp hee).1
      · by_contra hd
        have : d ∈ S \ T := mem_sdiff.mpr ⟨hdS, hd⟩
        exact hne (by simpa [ha] using this)
  · rintro ⟨a, ha, e, he, rfl⟩
    have hae : a ≠ e := fun h => he (h ▸ ha)
    have hS : S \ insert e (S.erase a) = {a} := by
      ext d
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      by_cases hd : d = a
      · subst d
        simp [ha, hae]
      · simp [hd]
        tauto
    have hT : insert e (S.erase a) \ S = {e} := by
      ext d
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      by_cases hd : d = e
      · subst d
        simp [he]
      · simp [hd]
    simp [Exchange, hS, hT]

/-- The adjacency relation of a Cartesian product of graphs. -/
def ProductEdge {I : Type*} {X : I → Type*} (edge : ∀ c, X c → X c → Prop)
    (s t : (c : I) → X c) : Prop :=
  ∃ c, edge c (s c) (t c) ∧ ∀ e, e ≠ c → s e = t e

namespace Digraph

variable {V : Type*} {b : ℕ} [DecidableEq V] [Fintype V]
variable (D : Digraph V A b)

/-- The vertex set of a given head block. -/
def vertices (c : Fin (b + 1)) : Finset V := univ.filter fun v => D.block v = c

omit [DecidableEq A] [DecidableEq V] in
@[simp]
theorem mem_vertices {c : Fin (b + 1)} {v : V} : v ∈ D.vertices c ↔ D.block v = c := by
  simp [vertices]

omit [DecidableEq A] in
theorem local_tree_card {c : Fin (b + 1)} {S : Finset A} {r : Option V}
    (T : D.LocalTree S c r) : S.card = (D.vertices c).card - (if c = 0 then 1 else 0) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := D.head) (t := D.vertices c)
    (fun a ha => D.mem_vertices.mpr (T.supported a ha))]
  change (∑ v ∈ D.vertices c, (D.Incoming S v).card) = _
  rw [sum_congr rfl (fun v hv => T.indegree v (D.mem_vertices.mp hv))]
  by_cases hc : c = 0
  · obtain ⟨u, hu, hr⟩ : ∃ u, D.block u = c ∧ r = some u := by simpa [hc] using T.root
    rw [if_pos hc, hr]
    have hsum : (∑ v ∈ D.vertices c, if some v = some u then 0 else 1) =
        ∑ v ∈ (D.vertices c).erase u, (1 : ℕ) := by
      rw [← sum_erase_add _ _ (D.mem_vertices.mpr hu)]
      have hz : (if some u = some u then 0 else 1 : ℕ) = 0 := if_pos rfl
      rw [hz, add_zero]
      apply sum_congr rfl
      intro v hv
      exact if_neg (fun e => (mem_erase.mp hv).1 (Option.some.inj e))
    rw [hsum]
    simp [card_erase_of_mem (D.mem_vertices.mpr hu)]
  · have hr : r = none := by simpa [hc] using T.root
    simp [hc, hr]

omit [DecidableEq A] in
theorem local_feasible_card {k : ℕ} {fixed : Option V} {c : Fin (b + 1)} {S : Finset A}
    (h : D.LocalFeasible k fixed c S) :
    S.card = k * ((D.vertices c).card - (if c = 0 then 1 else 0)) := by
  obtain ⟨pieces, hp, ht⟩ := h
  rw [hp.card]
  have each (i : Fin k) : (pieces i).card = (D.vertices c).card -
      (if c = 0 then 1 else 0) := by
    obtain ⟨_, _, tree⟩ := ht i
    exact D.local_tree_card tree
  simp [each]

omit [DecidableEq V] [Fintype V] in
theorem restrict_sdiff {S T : Finset A} (c : Fin (b + 1)) :
    D.restrict (S \ T) c = D.restrict S c \ D.restrict T c := by
  ext a
  simp only [mem_restrict, mem_sdiff]
  tauto

variable [Finite V]

omit [Fintype V] in
theorem exchange_restrict {k : ℕ} {fixed : Option V} {S T : Finset A}
    (hS : D.Feasible k fixed S) (hT : D.Feasible k fixed T) (e : Exchange S T) :
    ProductEdge (fun _ => Exchange) (D.restrict S) (D.restrict T) := by
  let := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := card_eq_one.mp e.1
  obtain ⟨d, hd⟩ := card_eq_one.mp e.2
  let c := D.block (D.head a)
  have hleft : D.restrict S c \ D.restrict T c = {a} := by
    rw [← D.restrict_sdiff, ha]
    simp [restrict, c]
  have hcards : (D.restrict S c).card = (D.restrict T c).card :=
    (D.local_feasible_card (D.feasible_restrict hS c)).trans
      (D.local_feasible_card (D.feasible_restrict hT c)).symm
  have hdiff := card_sdiff_comm hcards
  have hdblock : D.block (D.head d) = c := by
    by_contra hdne
    rw [hleft, ← D.restrict_sdiff, hd] at hdiff
    simp [restrict, filter_singleton, hdne] at hdiff
  refine ⟨c, ⟨by simp [hleft], by simpa [hleft] using hdiff.symm⟩, ?_⟩
  intro e he
  have heleft : D.restrict S e \ D.restrict T e = ∅ := by
    rw [← D.restrict_sdiff, ha]
    simp [restrict, Ne.symm he, c]
  have heright : D.restrict T e \ D.restrict S e = ∅ := by
    rw [← D.restrict_sdiff, hd]
    simp [restrict, hdblock, Ne.symm he]
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp heleft) (sdiff_eq_empty_iff_subset.mp heright)

omit [DecidableEq V] [Fintype V] [Finite V] in
theorem sdiff_eq_restrict_of_same {S T : Finset A} {c : Fin (b + 1)}
    (hsame : ∀ e, e ≠ c → D.restrict S e = D.restrict T e) :
    S \ T = D.restrict S c \ D.restrict T c := by
  ext a
  rw [← D.restrict_sdiff, mem_restrict]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  by_contra he
  have hh : a ∈ D.restrict S (D.block (D.head a)) := D.mem_restrict.mpr ⟨(mem_sdiff.mp h).1, rfl⟩
  rw [hsame _ he] at hh
  exact (mem_sdiff.mp h).2 (D.mem_restrict.mp hh).1

omit [DecidableEq V] [Fintype V] [Finite V] in
theorem exchange_of_restrict {S T : Finset A}
    (h : ProductEdge (fun _ => Exchange) (D.restrict S) (D.restrict T)) : Exchange S T := by
  obtain ⟨c, hlocal, hsame⟩ := h
  simpa [Exchange, D.sdiff_eq_restrict_of_same hsame,
    D.sdiff_eq_restrict_of_same (fun e he => (hsame e he).symm)] using hlocal

omit [Fintype V] in
/-- The state bijection preserves and reflects one-arc exchange adjacency. -/
theorem exchange_iff_product {k : ℕ} {fixed : Option V} {S T : Finset A}
    (hS : D.Feasible k fixed S) (hT : D.Feasible k fixed T) :
    Exchange S T ↔ ProductEdge (fun _ => Exchange) (D.restrict S) (D.restrict T) :=
  ⟨D.exchange_restrict hS hT, D.exchange_of_restrict⟩

end Digraph
end ArborescenceDistances
