import TokenSlidingDistances.Model

/-! # Retained frozen tokens from neighborhood-inclusion chains

In a neighborhood-inclusion chain the greatest occupied position dominates the open
neighborhood of each earlier position. Keeping the greatest frozen token of each nonempty
chain gives a retained set `R` as in Theorem 1.
-/

namespace TokenSlidingDistances

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- Any two members of the chain have nested open neighborhoods. -/
def InclusionChain (C : Finset V) : Prop :=
  ∀ v ∈ C, ∀ w ∈ C, (∀ x, G.Adj v x → G.Adj w x) ∨ (∀ x, G.Adj w x → G.Adj v x)

/-- A member of `S` whose open neighborhood contains that of every member of `S`. -/
def GreatestIn (S : Finset V) (r : V) : Prop :=
  r ∈ S ∧ ∀ f ∈ S, ∀ x, G.Adj f x → G.Adj r x

variable {G}

/-- Every nonempty finite part of a neighborhood-inclusion chain has a greatest member. -/
theorem exists_greatestIn {C S : Finset V} (hC : InclusionChain G C)
    (hS : S ⊆ C) (hne : S.Nonempty) : ∃ r, GreatestIn G S r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a S ha ih =>
    have haC : a ∈ C := hS (Finset.mem_insert_self a S)
    have hSC : S ⊆ C := (Finset.subset_insert a S).trans hS
    rcases S.eq_empty_or_nonempty with hempty | hSne
    · subst hempty
      refine ⟨a, Finset.mem_insert_self a ∅, fun f hf x hx => ?_⟩
      have hfa : f = a := by simpa using hf
      exact hfa ▸ hx
    · obtain ⟨r, hr, hmax⟩ := ih hSC hSne
      rcases hC a haC r (hSC hr) with har | hra
      · refine ⟨r, Finset.mem_insert_of_mem hr, fun f hf x hx => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact har x hx
        · exact hmax f hf x hx
      · refine ⟨a, Finset.mem_insert_self a S, fun f hf x hx => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hx
        · exact hra x (hmax f hf x hx)

/-- A retained set containing a greatest frozen token of each nonempty chain covers the
frozen set. -/
theorem covers_of_greatest_members [DecidableEq V] {ι : Type*} (C : ι → Finset V) {F R : Finset V}
    (hF : ∀ f ∈ F, ∃ i, f ∈ C i) (hRF : R ⊆ F)
    (hR : ∀ i, (F ∩ C i).Nonempty → ∃ r ∈ R, GreatestIn G (F ∩ C i) r) : Covers G F R := by
  refine ⟨hRF, fun f hf _ => ?_⟩
  obtain ⟨i, hi⟩ := hF f hf
  have hfi : f ∈ F ∩ C i := Finset.mem_inter.mpr ⟨hf, hi⟩
  obtain ⟨r, hr, hg⟩ := hR i ⟨f, hfi⟩
  exact ⟨r, hr, fun x hx => Or.inr (hg.2 f hfi x hx)⟩

/-- For finitely many neighborhood-inclusion chains containing the frozen tokens, keeping one
greatest frozen token of each nonempty chain gives a retained set `R` as in Theorem 1. -/
theorem chain_representatives_cover [DecidableEq V] {ι : Type*} [Fintype ι]
    (C : ι → Finset V) (hC : ∀ i, InclusionChain G (C i)) {F : Finset V}
    (hF : ∀ f ∈ F, ∃ i, f ∈ C i) :
    ∃ R : Finset V, Covers G F R ∧ (∀ r ∈ R, ∃ i, GreatestIn G (F ∩ C i) r) ∧
      (∀ i, (F ∩ C i).Nonempty → ∃ r ∈ R, GreatestIn G (F ∩ C i) r) ∧
      R.card ≤ Fintype.card ι := by
  classical
  let N := Finset.univ.filter fun i => (F ∩ C i).Nonempty
  have hex (i : ι) (hi : i ∈ N) : ∃ r, GreatestIn G (F ∩ C i) r :=
    exists_greatestIn (hC i) Finset.inter_subset_right (Finset.mem_filter.mp hi).2
  let R := N.attach.image fun i => Classical.choose (hex i.1 i.2)
  have hRg (r : V) (hr : r ∈ R) : ∃ i, GreatestIn G (F ∩ C i) r := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i.1, Classical.choose_spec (hex i.1 i.2)⟩
  have hRall (i : ι) (hi : (F ∩ C i).Nonempty) : ∃ r ∈ R, GreatestIn G (F ∩ C i) r := by
    have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact ⟨_, Finset.mem_image.mpr ⟨⟨i, hiN⟩, Finset.mem_attach _ _, rfl⟩,
      Classical.choose_spec (hex i hiN)⟩
  have hRF : R ⊆ F := fun r hr => by
    obtain ⟨i, hg⟩ := hRg r hr
    exact (Finset.mem_inter.mp hg.1).1
  refine ⟨R, covers_of_greatest_members C hF hRF hRall, hRg, hRall, ?_⟩
  calc R.card ≤ N.attach.card := Finset.card_image_le
    _ = N.card := Finset.card_attach
    _ ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = Fintype.card ι := Finset.card_univ

end TokenSlidingDistances
