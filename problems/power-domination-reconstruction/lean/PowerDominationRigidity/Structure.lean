import PowerDominationRigidity.Aligned

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

open scoped Classical in
/-- The neighbors of a vertex in a specified finite set. -/
noncomputable def neighborsIn (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_neighborsIn {S : Finset V} {u v : V} :
    u ∈ neighborsIn G S v ↔ u ∈ S ∧ G.Adj v u := by
  simp [neighborsIn]

def NoIsolates (G : SimpleGraph V) : Prop := ∀ v, ∃ u, G.Adj v u

theorem Family.singleton_failed (h : Family G A B) (hs : Sides A B) (v : V) :
    ¬PowerDominating G {v} := by
  have side {S : Finset V} (hS : 3 ≤ S.card) (hv : v ∈ S) : LeftFailure S {v} := by
    refine ⟨singleton_subset_iff.2 hv, ?_⟩
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hv), card_singleton]
    omega
  exact (h _).2 ((hs.mem_or_mem v).imp (side hs.left_large) (side hs.right_large))

theorem Family.three_neighbors (h : Family G A B) (hs : Sides A B) (hi : NoIsolates G)
    (v : V) : ∃ u x y : V, G.Adj v u ∧ G.Adj v x ∧ G.Adj v y ∧
      u ≠ x ∧ u ≠ y ∧ x ≠ y := by
  obtain ⟨u, hvu⟩ := hi v
  have hv : v ∈ closed G {u} := (mem_closed G).2 (Or.inr ⟨u, mem_singleton_self _, hvu.symm⟩)
  obtain ⟨x, hx, y, hy, hxy, hvx, hvy⟩ :=
    h.observed_outside_has_two hs (h.singleton_failed hs u) hv (by simpa using hvu.ne)
  have hux : u ≠ x := fun e => hx (subset_closed G {u} (by simp [← e]))
  have huy : u ≠ y := fun e => hy (subset_closed G {u} (by simp [← e]))
  exact ⟨u, x, y, hvu, hvx, hvy, hux, huy, hxy⟩

theorem Family.degree_lower (h : Family G A B) (hs : Sides A B) (hi : NoIsolates G) (v : V) :
    3 ≤ (neighborsIn G univ v).card := by
  obtain ⟨u, x, y, hvu, hvx, hvy, hux, huy, hxy⟩ := h.three_neighbors hs hi v
  have hsub : {u, x, y} ⊆ neighborsIn G univ v :=
    insert_subset (by simp [hvu])
      (insert_subset (by simp [hvx]) (singleton_subset_iff.2 (by simp [hvy])))
  simpa [hux, huy, hxy] using card_le_card hsub

theorem Family.unobserved_card_lower (h : Family G A B) (hs : Sides A B)
    (hi : NoIsolates G) (v : V) : 2 ≤ ((univ : Finset V) \ closed G {v}).card := by
  obtain ⟨u, hvu⟩ := hi v
  obtain ⟨x, hx, y, hy, hxy, _, _⟩ := h.observed_outside_has_two hs (h.singleton_failed hs v)
    (u := u) ((mem_closed G).2 (Or.inr ⟨v, mem_singleton_self _, hvu⟩))
    (by simpa using hvu.ne.symm)
  have hsub : {x, y} ⊆ univ \ closed G {v} :=
    insert_subset (by simp [hx]) (singleton_subset_iff.2 (by simp [hy]))
  simpa [hxy] using card_le_card hsub

theorem closed_singleton_eq (v : V) :
    closed G {v} = insert v (neighborsIn G univ v) := by
  ext x
  simp

theorem Family.degree_upper_at_six (h : Family G A B) (hs : Sides A B)
    (hi : NoIsolates G) (hn : Fintype.card V = 6) (v : V) :
    (neighborsIn G univ v).card ≤ 3 := by
  have hu := h.unobserved_card_lower hs hi v
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hn,
    closed_singleton_eq, card_insert_of_notMem (by simp)] at hu
  omega

theorem Family.pair_fort (h : Family G A B) (hs : Sides A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hobs : ∀ b ∈ B, ∃ x ∈ A \ {u, v}, G.Adj x b) :
    Fort G {u, v} ∧ closed G {u, v} = B ∪ {u, v} := by
  let S := A \ {u, v}
  have hf := h.left_pair_failed hu hv huv
  let F := (univ : Finset V) \ closed G S
  have hF := h.initial_fort hs hf
  have hclosed := h.closed_compl_of_reach hs hf (.refl _)
  have hsub : F ⊆ {u, v} := by
    intro x hx
    have hnx : x ∉ closed G S := (mem_sdiff.1 hx).2
    by_contra hxp
    rcases hs.mem_or_mem x with hxA | hxB
    · exact hnx (subset_closed G S (mem_sdiff.2 ⟨hxA, hxp⟩))
    · obtain ⟨z, hz, hzx⟩ := hobs x hxB
      exact hnx ((mem_closed G).2 (Or.inr ⟨z, hz, hzx⟩))
  have hFcard : 2 ≤ F.card := by
    have hFne : F.Nonempty := hF.nonempty
    by_contra! hc
    have hc' : F.card = 1 := by have := card_pos.2 hFne; omega
    obtain ⟨w, hw⟩ := card_eq_one.1 hc'
    have hwclosed : closed G F = {w} := by
      rw [hw]
      ext x
      simp only [mem_closed, mem_singleton, exists_eq_left]
      refine ⟨fun hh => hh.elim id ?_, Or.inl⟩
      intro hwy
      have hxn : x ∉ F := by rw [hw]; simpa using hwy.ne.symm
      have hwF : w ∈ F := by simp [hw]
      obtain ⟨z, hz, hzw, _⟩ := hF.other hxn hwF hwy.symm
      exact False.elim (hzw (mem_singleton.1 (hw ▸ (show z ∈ F from hz))))
    have htarget : (univ : Finset V) \ S = B ∪ {u, v} := by
      ext x
      simp only [S, mem_sdiff, mem_univ, true_and, mem_union, hs.right_iff]
      tauto
    have hpair : {u, v} ⊆ closed G F := by
      rw [show closed G F = univ \ S from hclosed, htarget]
      exact subset_union_right
    rw [hwclosed] at hpair
    have hc'' := card_le_card hpair
    simp [huv] at hc''
  have hFe : F = {u, v} := eq_of_subset_of_card_le hsub (by simpa [huv] using hFcard)
  refine ⟨hFe ▸ hF, ?_⟩
  calc
    closed G {u, v} = closed G F := by rw [hFe]
    _ = univ \ S := hclosed
    _ = B ∪ {u, v} := by
      ext x
      simp only [S, mem_sdiff, mem_univ, true_and, mem_union, hs.right_iff]
      tauto

omit [Fintype V] in
theorem Fort.adj_both {u v b : V} (hF : Fort G {u, v}) (hb : b ∉ ({u, v} : Finset V))
    (ha : G.Adj b u ∨ G.Adj b v) : G.Adj b u ∧ G.Adj b v := by
  rcases ha with hu | hv
  · obtain ⟨x, hx, hxu, hbx⟩ := hF.other hb (mem_insert_self _ _) hu
    have he : x = v := (mem_insert.1 hx).resolve_left hxu |> mem_singleton.1
    exact ⟨hu, he ▸ hbx⟩
  · obtain ⟨x, hx, hxv, hbx⟩ := hF.other hb (by simp) hv
    have he : x = u := (mem_insert.1 hx).resolve_right (fun hh => hxv (mem_singleton.1 hh))
    exact ⟨he ▸ hbx, hv⟩

theorem Family.observed_pair_properties (h : Family G A B) (hs : Sides A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hobs : ∀ b ∈ B, ∃ x ∈ A \ {u, v}, G.Adj x b) :
    (∀ b ∈ B, G.Adj b u ∧ G.Adj b v) ∧
      ∀ x ∈ A \ {u, v}, ¬G.Adj x u ∧ ¬G.Adj x v := by
  obtain ⟨hF, hclosed⟩ := h.pair_fort hs hu hv huv hobs
  constructor
  · intro b hb
    have hbp : b ∉ ({u, v} : Finset V) := by
      have hba := hs.not_left hb
      exact fun hp => hba (insert_subset hu (singleton_subset_iff.2 hv) hp)
    have hbc : b ∈ closed G {u, v} := by rw [hclosed]; exact mem_union_left _ hb
    have hbN := ((mem_closed G).1 hbc).resolve_left hbp
    obtain ⟨w, hw, hwb⟩ := hbN
    apply hF.adj_both hbp
    rcases mem_insert.1 hw with rfl | hw
    · exact Or.inl hwb.symm
    · exact Or.inr (mem_singleton.1 hw ▸ hwb.symm)
  · intro x hx
    have hxc : x ∉ closed G {u, v} := by
      rw [hclosed]
      exact fun hw => (mem_union.1 hw).elim (hs.not_right (mem_sdiff.1 hx).1) (mem_sdiff.1 hx).2
    constructor
    · exact fun hxu => hxc ((mem_closed G).2 (Or.inr ⟨u, mem_insert_self _ _, hxu.symm⟩))
    · exact fun hxv => hxc ((mem_closed G).2 (Or.inr ⟨v, by simp, hxv.symm⟩))

/-- An omitted pair is observed from the opposite side when all vertices there
have a neighbor among the retained seeds. -/
def ObservedPair (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∀ b ∈ B, ∃ x ∈ A \ {u, v}, G.Adj x b

theorem Family.all_pairs_observed (h : Family G A B) (hs : Sides A B)
    (ho : ObservedPair G A B) {x y : V} (hxy : x ≠ y) :
    ∀ b ∈ B, ∃ z ∈ A \ {x, y}, G.Adj z b := by
  obtain ⟨u, hu, v, hv, huv, hobs⟩ := ho
  have hall := (h.observed_pair_properties hs hu hv huv hobs).1
  intro b hb
  obtain ⟨z, hz, hzb⟩ := hobs b hb
  have hzu : z ≠ u := fun e => (mem_sdiff.1 hz).2 (e ▸ mem_insert_self _ _)
  have hzv : z ≠ v := fun e => (mem_sdiff.1 hz).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have hthree : ({u, v, z} : Finset V).card = 3 := by simp [huv, hzu.symm, hzv.symm]
  obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({x, y} : Finset V)) (t := {u, v, z}) (by rw [hthree, card_pair hxy]; decide)
  have huw := mem_insert.1 hw
  simp only [mem_insert, mem_singleton] at huw
  rcases huw with rfl | rfl | rfl
  · exact ⟨_, mem_sdiff.2 ⟨hu, hwn⟩, (hall b hb).1.symm⟩
  · exact ⟨_, mem_sdiff.2 ⟨hv, hwn⟩, (hall b hb).2.symm⟩
  · exact ⟨_, mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, hwn⟩, hzb⟩

theorem Family.left_of_all_pairs (h : Family G A B) (hs : Sides A B)
    (ho : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ b ∈ B, ∃ x ∈ A \ {u, v}, G.Adj x b) :
    (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧ (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) := by
  constructor
  · intro a ha b hb
    obtain ⟨v, hv, hva⟩ := exists_mem_notMem_of_card_lt_card
      (s := {a}) (t := A) (by simp; have := hs.left_large; omega)
    have hav : a ≠ v := (by simpa using hva : v ≠ a).symm
    exact ((h.observed_pair_properties hs ha hv hav (ho a ha v hv hav)).1 b hb).1.symm
  · intro x hx y hy hxy
    obtain ⟨z, hzp⟩ := hs.card_pair_complement hx hy hxy.ne
    have hz : z ∈ A := (mem_sdiff.1 hzp).1
    obtain ⟨hzx, hzy⟩ : z ≠ x ∧ z ≠ y := by
      simpa only [mem_insert, mem_singleton, not_or] using (mem_sdiff.1 hzp).2
    have hzy' : y ≠ z := hzy.symm
    have hxn : x ∈ A \ {y, z} := mem_sdiff.2 ⟨hx, by simp [hxy.ne, hzx.symm]⟩
    exact ((h.observed_pair_properties hs hy hz hzy' (ho y hy z hz hzy')).2 x hxn).1 hxy

end PowerDominationRigidity
