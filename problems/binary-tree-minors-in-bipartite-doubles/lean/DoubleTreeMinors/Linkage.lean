import DoubleTreeMinors.Separations

/-! # Disjoint paths between ordered graph separations -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Separation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A linkage trimmed to the terminal sides of the two given separations. -/
structure Linkage (S T : Separation G) (k : ℕ) where
  src : Fin k → V
  dst : Fin k → V
  path : ∀ i, G.Walk (src i) (dst i)
  src_mem : ∀ i, src i ∈ S.middle
  dst_mem : ∀ i, dst i ∈ T.middle
  simple : ∀ i, (path i).IsPath
  left_only : ∀ i v, v ∈ (path i).support → v ∈ S.left → v = src i
  right_only : ∀ i v, v ∈ (path i).support → v ∈ T.right → v = dst i
  inside : ∀ i v, v ∈ (path i).support → v ∈ T.left ∧ v ∈ S.right
  disjoint : ∀ i j, i ≠ j → Disjoint (vertices (path i)) (vertices (path j))

namespace Linkage

variable {S T : Separation G} {k : ℕ} (M : Linkage S T k)

private theorem src_inj : Function.Injective M.src := by
  intro i j h
  by_contra ne
  exact Set.disjoint_left.mp (M.disjoint i j ne) (M.path i).start_mem_support
    (h.symm ▸ (M.path j).start_mem_support)

private theorem dst_inj : Function.Injective M.dst := by
  intro i j h
  by_contra ne
  exact Set.disjoint_left.mp (M.disjoint i j ne) (M.path i).end_mem_support
    (h.symm ▸ (M.path j).end_mem_support)

theorem src_exhausts (size : S.middle.card ≤ k) {v : V} (hv : v ∈ S.middle) :
    ∃ i, M.src i = v := by
  classical
  let reached := (univ : Finset (Fin k)).image M.src
  have sub : reached ⊆ S.middle := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact M.src_mem i
  have count : reached.card = k := by
    rw [card_image_of_injective _ M.src_inj, card_univ, Fintype.card_fin]
  have eq := eq_of_subset_of_card_le sub (show _ ≤ reached.card from by omega)
  obtain ⟨i, _, he⟩ := mem_image.mp (show v ∈ reached from eq.symm ▸ hv)
  exact ⟨i, he⟩

theorem dst_exhausts (size : T.middle.card ≤ k) {v : V} (hv : v ∈ T.middle) :
    ∃ i, M.dst i = v := by
  classical
  let reached := (univ : Finset (Fin k)).image M.dst
  have sub : reached ⊆ T.middle := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact M.dst_mem i
  have count : reached.card = k := by
    rw [card_image_of_injective _ M.dst_inj, card_univ, Fintype.card_fin]
  have eq := eq_of_subset_of_card_le sub (show _ ≤ reached.card from by omega)
  obtain ⟨i, _, he⟩ := mem_image.mp (show v ∈ reached from eq.symm ▸ hv)
  exact ⟨i, he⟩

end Linkage

/-- Menger, with the exact lower bound supplied by intervening separation orders. -/
theorem exists_linkage [Finite V] {S T : Separation G} (order : S.Before T) (k : ℕ)
    (min : ∀ U, S.Before U → U.Before T → k ≤ U.middle.card) :
    Nonempty (Linkage S T k) := by
  classical
  have cut (C : Finset V) (h : Separates G S.left T.right C) : k ≤ C.card := by
    obtain ⟨U, hSU, hUT, hcard⟩ := between_of_separator order h
    exact (min U hSU hUT).trans hcard
  obtain ⟨a, b, path, endpoints, disj⟩ := VertexMenger.disjoint_paths G S.left T.right k cut
  have data (i : Fin k) :=
    trim_terminals (path i) (endpoints i).1 (endpoints i).2.1
  choose a' hA b' hB q hPath hSub hFirst hLast using data
  have loc (i : Fin k) := trimmed_between order (q i) (hA i) (hB i) (hFirst i) (hLast i)
  exact ⟨{
    src := a'
    dst := b'
    path := q
    src_mem := fun i => (loc i).1
    dst_mem := fun i => (loc i).2.1
    simple := hPath
    left_only := hFirst
    right_only := hLast
    inside := fun i => (loc i).2.2
    disjoint := fun i j ne => Set.disjoint_left.mpr fun _ h₁ h₂ =>
      Set.disjoint_left.mp (disj i j ne) (hSub i h₁) (hSub j h₂)
  }⟩

end DoubleTreeMinors.Separation
