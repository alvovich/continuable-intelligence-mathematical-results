import VertexCoverKernel.CliqueCrown

/-! # The exact reduced sizes in the subdivided clique -/

namespace VertexCoverKernel.SubdividedClique

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem common_cover_eq (a b : V) (h : a ≠ b) :
    cover a ∩ cover b = insert (Sum.inr (pairEdge a b h)) (head a b) := by
  ext x
  cases x with
  | inl u => simp [mem_inter]
  | inr e =>
    simp only [mem_inter, inr_mem_cover, mem_insert, inr_mem_head, or_false,
      Sum.inr.injEq]
    constructor
    · intro he
      exact Subtype.ext ((Sym2.mem_and_mem_iff h).mp he)
    · rintro rfl
      exact ⟨pairEdge_left _ _ _, pairEdge_right _ _ _⟩

private theorem remainder_eq_sdiff_head (a b : V) (h : a ≠ b) :
    remainder univ (outside a b) (head a b) = (cover a ∪ cover b) \ head a b := by
  ext x
  rw [remainder, outside_eq a b h]
  simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
  tauto

/-- This exact crown has the stated reduced order and endpoint sizes. -/
theorem subdividedClique_exact_sizes (a b : V) (h : a ≠ b) (hsize : 5 ≤ Fintype.card V) :
    let S := cover a
    let T := cover b
    let R := remainder univ (outside a b) (head a b)
    S.card = 2 * Fintype.card V - 2 ∧ T.card = 2 * Fintype.card V - 2 ∧
      R.card = 2 * Fintype.card V - 1 ∧
      (S ∩ R).card = Fintype.card V ∧ (T ∩ R).card = Fintype.card V := by
  intro S T R
  have hS := cover_card a
  have hT := cover_card b
  have hH := head_card a b h
  have hIn : (S ∩ T).card = (head a b).card + 1 := by
    change (cover a ∩ cover b).card = _
    rw [common_cover_eq a b h, card_insert_of_notMem (inr_mem_head _ _ _)]
  have hunn := card_union_add_card_inter S T
  have hsub : head a b ⊆ S ∪ T := (head_subset_common a b).trans inter_subset_union
  have hR : R.card = (S ∪ T).card - (head a b).card := by
    change (remainder univ _ _).card = _
    rw [remainder_eq_sdiff_head a b h, card_sdiff_of_subset hsub]
  obtain ⟨c⟩ := subdividedClique_crown a b h hsize
  have cert := c.joint_kernel (cover_full a) (cover_full b)
  have hLeft := cert.2.2.2.1
  have hRight := cert.2.2.2.2.1
  change (S ∩ R).card + (head a b).card = S.card at hLeft
  change (T ∩ R).card + (head a b).card = T.card at hRight
  change S.card = 2 * (Fintype.card V - 1) at hS
  change T.card = 2 * (Fintype.card V - 1) at hT
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end VertexCoverKernel.SubdividedClique
