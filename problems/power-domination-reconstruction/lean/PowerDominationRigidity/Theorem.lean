import PowerDominationRigidity.Swap

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

/-- The complete bipartite graph on the original ground set. -/
def across (A B : Finset V) (hd : Disjoint A B) : SimpleGraph V where
  Adj x y := (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)
  symm.symm _ _ h := h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  loopless.irrefl x h := by
    rcases h with h | h
    · exact (Finset.disjoint_left.1 hd h.1) h.2
    · exact (Finset.disjoint_left.1 hd h.2) h.1

theorem Sides.iso_across (hs : Sides A B) :
    Nonempty (across A B hs.disjoint ≃g completeBipartiteGraph (Fin A.card) (Fin B.card)) := by
  classical
  let eb : {x : V // x ∉ A} ≃ B :=
    Equiv.subtypeEquivRight (fun _ => hs.right_iff.symm)
  let e : Fin A.card ⊕ Fin B.card ≃ V :=
    ((A.equivFin.symm).sumCongr (B.equivFin.symm.trans eb.symm)).trans
      (Equiv.sumCompl (fun x : V => x ∈ A))
  have left (i : Fin A.card) : e (Sum.inl i) ∈ A := by
    change (↑(A.equivFin.symm i) : V) ∈ A
    exact (A.equivFin.symm i).property
  have right (i : Fin B.card) : e (Sum.inr i) ∈ B := by
    change (↑(B.equivFin.symm i) : V) ∈ B
    exact (B.equivFin.symm i).property
  refine ⟨(show completeBipartiteGraph (Fin A.card) (Fin B.card) ≃g across A B hs.disjoint
    from ⟨e, ?_⟩).symm⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [across, left, hs.not_right (left i), hs.not_right (left j)]
    | inr j => simp [across, left, right]
  | inr i =>
    cases y with
    | inl j => simp [across, left, right]
    | inr j => simp [across, right, hs.not_left (right i), hs.not_left (right j)]

theorem Family.aligned_or_swapped (h : Family G A B) (hs : Sides A B) (hi : NoIsolates G) :
    (∀ x y, G.Adj x y ↔ (across A B hs.disjoint).Adj x y) ∨
      ∃ v ∈ A, ∃ b ∈ B, ∀ x y,
        G.Adj (Equiv.swap v b x) (Equiv.swap v b y) ↔ (across A B hs.disjoint).Adj x y := by
  classical
  have fromPair (ho : ObservedPair G A B ∨ ObservedPair G B A) :
      ∀ x y, G.Adj x y ↔ (across A B hs.disjoint).Adj x y := by
    have parts : (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧
        (∀ a ∈ A, ∀ a' ∈ A, ¬G.Adj a a') ∧
        (∀ b ∈ B, ∀ b' ∈ B, ¬G.Adj b b') := by
      rcases ho with ho | ho
      · exact h.complete_of_observed_pair hs ho
      · obtain ⟨hba, hB, hA⟩ := h.symm.complete_of_observed_pair hs.symm ho
        exact ⟨fun a ha b hb => (hba b hb a ha).symm, hA, hB⟩
    obtain ⟨hc, hA, hB⟩ := parts
    intro x y
    change G.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)
    constructor
    · intro hxy
      rcases hs.mem_or_mem x with hx | hx <;> rcases hs.mem_or_mem y with hy | hy
      · exact (hA x hx y hy hxy).elim
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact (hB x hx y hy hxy).elim
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact hc x hx y hy
      · exact (hc y hy x hx).symm
  by_cases ha : ∀ v ∈ A, 2 ≤ (neighborsIn G B v).card
  · by_cases hb : ∀ v ∈ B, 2 ≤ (neighborsIn G A v).card
    · exact Or.inl (fromPair (h.observed_pair_of_cross_degree_two hs hi ha hb))
    · push Not at hb
      obtain ⟨b, hb, hdeg⟩ := hb
      obtain ⟨v, hstar⟩ := h.symm.star_of_low_cross hs.symm hi hb (by omega : _ ≤ 1)
      have hv := h.symm.opposite_star hs.symm hi hstar
      have hc := h.leaf_cross_complete hs hi hv hstar
      exact Or.inr ⟨v, hv.left, b, hv.right, hv.swapped_adjacency hs hstar hc⟩
  · push Not at ha
    obtain ⟨v, hv, hdeg⟩ := ha
    obtain ⟨b, hstar⟩ := h.star_of_low_cross hs hi hv (by omega : _ ≤ 1)
    have hb := h.opposite_star hs hi hstar
    have hc := h.leaf_cross_complete hs hi hstar hb
    exact Or.inr ⟨v, hstar.left, b, hstar.right, hstar.swapped_adjacency hs hb hc⟩

/-- A graph with the aligned power-domination family is complete bipartite up to isomorphism. -/
theorem Family.rigid (h : Family G A B) (hs : Sides A B) (hi : NoIsolates G) :
    Nonempty (G ≃g completeBipartiteGraph (Fin A.card) (Fin B.card)) := by
  obtain ⟨e⟩ := hs.iso_across
  rcases h.aligned_or_swapped hs hi with hal | ⟨v, _, b, _, hswap⟩
  · let f : across A B hs.disjoint ≃g G := ⟨Equiv.refl V, fun {x y} => hal x y⟩
    exact ⟨f.symm.trans e⟩
  · let f : across A B hs.disjoint ≃g G := ⟨Equiv.swap v b, fun {x y} => hswap x y⟩
    exact ⟨f.symm.trans e⟩

end PowerDominationRigidity
