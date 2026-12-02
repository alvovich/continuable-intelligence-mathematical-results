import PowerDominationRigidity.Forcing
import Mathlib.Data.Finset.Powerset

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

structure Sides (A B : Finset V) : Prop where
  disjoint : Disjoint A B
  cover : A ∪ B = univ
  left_large : 3 ≤ A.card
  right_large : 3 ≤ B.card

theorem Sides.symm (h : Sides A B) : Sides B A :=
  ⟨h.disjoint.symm, by rw [union_comm, h.cover], h.right_large, h.left_large⟩

theorem Sides.mem_or_mem (h : Sides A B) (x : V) : x ∈ A ∨ x ∈ B :=
  mem_union.1 (h.cover ▸ mem_univ x)

theorem Sides.not_right (h : Sides A B) {x : V} (hx : x ∈ A) : x ∉ B :=
  Finset.disjoint_left.1 h.disjoint hx

theorem Sides.not_left (h : Sides A B) {x : V} (hx : x ∈ B) : x ∉ A :=
  h.symm.not_right hx

theorem Sides.right_iff (h : Sides A B) {x : V} : x ∈ B ↔ x ∉ A :=
  ⟨h.not_left, fun hn => (h.mem_or_mem x).resolve_left hn⟩

def LeftFailure (A S : Finset V) : Prop := S ⊆ A ∧ 2 ≤ (A \ S).card

/-- The two pure families of failed seeds for a complete bipartite graph. -/
def Family (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ S : Finset V, ¬PowerDominating G S ↔ LeftFailure A S ∨ LeftFailure B S

theorem Family.symm (h : Family G A B) : Family G B A :=
  fun S => (h S).trans or_comm

theorem Sides.card_pair_complement (h : Sides A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) :
    (A \ {u, v}).Nonempty := by
  apply card_pos.1
  rw [card_sdiff_of_subset (show {u, v} ⊆ A from insert_subset hu (singleton_subset_iff.2 hv)),
    card_pair hne]
  have := h.left_large
  omega

theorem Family.left_pair_failed (h : Family G A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) : ¬PowerDominating G (A \ {u, v}) := by
  have he : A \ (A \ {u, v}) = {u, v} := by ext x; simp; grind
  exact (h _).2 (Or.inl ⟨sdiff_subset, by rw [he, card_pair hne]⟩)

theorem Family.left_pair_maximal (h : Family G A B) (hs : Sides A B) {u v x : V}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) (hx : x ∉ A \ {u, v}) :
    PowerDominating G (insert x (A \ {u, v})) := by
  by_contra hn
  obtain ⟨w, hw⟩ := hs.card_pair_complement hu hv hne
  rcases (h _).1 hn with ⟨hsub, hcard⟩ | ⟨hsub, _⟩
  · have hxA := hsub (mem_insert_self _ _)
    have hxp : x = u ∨ x = v := by
      by_contra! hn
      exact hx (mem_sdiff.2 ⟨hxA, by simp [hn.1, hn.2]⟩)
    rcases hxp with rfl | rfl
    · have hh : A \ insert x (A \ {x, v}) ⊆ {v} := by
        intro y hy
        simp only [mem_sdiff, mem_insert, mem_singleton] at hy ⊢
        tauto
      have := card_le_card hh
      simp at this
      omega
    · have hh : A \ insert x (A \ {u, x}) ⊆ {u} := by
        intro y hy
        simp only [mem_sdiff, mem_insert, mem_singleton] at hy ⊢
        tauto
      have := card_le_card hh
      simp at this
      omega
  · exact hs.not_right (mem_sdiff.1 hw).1 (hsub (mem_insert_of_mem hw))

omit [Fintype V] in
theorem LeftFailure.exists_pair_extension {S : Finset V} (h : LeftFailure A S)
    {x : V} (hx : x ∉ S) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ S ⊆ A \ {u, v} ∧ x ∉ A \ {u, v} := by
  have htwo : 1 < (A \ S).card := by have := h.2; omega
  have finish {u v : V} (hu : u ∈ A \ S) (hv : v ∈ A \ S) (hne : u ≠ v)
      (hxuv : x ∉ A ∨ x = u ∨ x = v) :
      ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ S ⊆ A \ {u, v} ∧ x ∉ A \ {u, v} := by
    obtain ⟨huA, huS⟩ := mem_sdiff.1 hu
    obtain ⟨hvA, hvS⟩ := mem_sdiff.1 hv
    refine ⟨u, huA, v, hvA, hne, ?_, ?_⟩
    · intro z hz
      exact mem_sdiff.2 ⟨h.1 hz, by simp [show z ≠ u from fun e => huS (e ▸ hz),
        show z ≠ v from fun e => hvS (e ▸ hz)]⟩
    · rcases hxuv with hna | rfl | rfl <;> simp_all
  by_cases hxA : x ∈ A
  · have hxD : x ∈ A \ S := mem_sdiff.2 ⟨hxA, hx⟩
    obtain ⟨v, hv, hvx⟩ := exists_mem_notMem_of_card_lt_card
      (s := {x}) (t := A \ S) (by simpa using htwo)
    exact finish hxD hv (by simpa [ne_comm] using hvx) (Or.inr (Or.inl rfl))
  · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 htwo
    exact finish hu hv huv (Or.inl hxA)

theorem Family.exists_maximal_failure_excluding (h : Family G A B) (hs : Sides A B)
    {S : Finset V} (hfail : ¬PowerDominating G S) {x : V} (hx : x ∉ S) :
    ∃ T, S ⊆ T ∧ x ∉ T ∧ ¬PowerDominating G T ∧
      ∀ y ∉ T, PowerDominating G (insert y T) := by
  rcases (h S).1 hfail with hl | hr
  · obtain ⟨u, hu, v, hv, huv, hst, hxt⟩ := hl.exists_pair_extension hx
    exact ⟨_, hst, hxt, h.left_pair_failed hu hv huv, fun _ => h.left_pair_maximal hs hu hv huv⟩
  · obtain ⟨u, hu, v, hv, huv, hst, hxt⟩ := hr.exists_pair_extension hx
    exact ⟨_, hst, hxt, h.symm.left_pair_failed hu hv huv,
      fun _ => h.symm.left_pair_maximal hs.symm hu hv huv⟩

theorem Family.maximal_failure_iff (h : Family G A B) (hs : Sides A B)
    (S : Finset V) :
    (¬PowerDominating G S ∧ ∀ x ∉ S, PowerDominating G (insert x S)) ↔
    (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ S = A \ {u, v}) ∨
      (∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ S = B \ {u, v}) := by
  have aux {C D : Finset V} (hc : Family G C D) (hl : LeftFailure C S)
      (hmax : ∀ x ∉ S, PowerDominating G (insert x S)) :
      ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ S = C \ {u, v} := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < (C \ S).card from hl.2)
    have hst : S ⊆ C \ {u, v} := by
      intro x hx
      exact mem_sdiff.2 ⟨hl.1 hx, by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun he => (mem_sdiff.1 hu).2 (he ▸ hx),
          fun he => (mem_sdiff.1 hv).2 (he ▸ hx)⟩⟩
    refine ⟨u, (mem_sdiff.1 hu).1, v, (mem_sdiff.1 hv).1, huv, Subset.antisymm hst ?_⟩
    intro x hx
    by_contra hxn
    refine ((hc _).2 ?_) (hmax x hxn)
    refine Or.inl ⟨insert_subset (mem_sdiff.1 hx).1 hl.1, ?_⟩
    have hb : {u, v} ⊆ C \ insert x S := by
      intro y hy
      have hxy : x ≠ y := fun he => (mem_sdiff.1 hx).2 (he ▸ hy)
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, by simp [Ne.symm hxy, (mem_sdiff.1 hu).2]⟩
      · have he := mem_singleton.1 hy
        subst y
        exact mem_sdiff.2 ⟨(mem_sdiff.1 hv).1, by simp [Ne.symm hxy, (mem_sdiff.1 hv).2]⟩
    simpa [card_pair huv] using card_le_card hb
  constructor
  · rintro ⟨hf, hmax⟩
    rcases (h S).1 hf with hl | hr
    · exact Or.inl (aux h hl hmax)
    · exact Or.inr (aux h.symm hr hmax)
  · rintro (⟨u, hu, v, hv, huv, rfl⟩ | ⟨u, hu, v, hv, huv, rfl⟩)
    · exact ⟨h.left_pair_failed hu hv huv, fun _ => h.left_pair_maximal hs hu hv huv⟩
    · exact ⟨h.symm.left_pair_failed hu hv huv, fun _ => h.symm.left_pair_maximal hs.symm hu hv huv⟩

/-- Inclusion minimality is among closed neighborhoods of forts. -/
def MinimalFortNeighborhood (G : SimpleGraph V) (D : Finset V) : Prop :=
  (∃ F, Fort G F ∧ closed G F = D) ∧
    ∀ F, Fort G F → closed G F ⊆ D → D ⊆ closed G F

theorem Family.minimal_fort_neighborhood_iff (h : Family G A B) (hs : Sides A B)
    (D : Finset V) : MinimalFortNeighborhood G D ↔
    (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ D = B ∪ {u, v}) ∨
      (∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ D = A ∪ {u, v}) := by
  have complement {C E : Finset V} (hh : Sides C E) (u v : V) :
      univ \ (C \ {u, v}) = E ∪ {u, v} := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_union, hh.right_iff]
    tauto
  have fromMax {S : Finset V} (hf : ¬PowerDominating G S)
      (hm : ∀ x ∉ S, PowerDominating G (insert x S)) :
      MinimalFortNeighborhood G (univ \ S) := by
    obtain ⟨F, hF, hd⟩ := (failed_iff_fort G).1 hf
    refine ⟨⟨F, hF, maximal_failure_closed_fort G hF hd hm⟩, ?_⟩
    intro U hU hsub x hx
    by_contra hxu
    have hsf : Disjoint (insert x S) (closed G U) := by
      apply Finset.disjoint_left.2
      intro w hw hwU
      rcases mem_insert.1 hw with rfl | hw
      · exact hxu hwU
      · exact (mem_sdiff.1 (hsub hwU)).2 hw
    exact (failed_iff_fort G).2 ⟨U, hU, hsf⟩ (hm x (mem_sdiff.1 hx).2)
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, hmin⟩
    let S := univ \ closed G F
    have hf : ¬PowerDominating G S :=
      (failed_iff_fort G).2 ⟨F, hF, Finset.disjoint_left.2 fun _ hx => (mem_sdiff.1 hx).2⟩
    obtain ⟨x, hx⟩ := hF.nonempty
    have hxS : x ∉ S := fun hm => (mem_sdiff.1 hm).2 (subset_closed G F hx)
    obtain ⟨T, hST, _, hT, hmax⟩ := h.exists_maximal_failure_excluding hs hf hxS
    obtain ⟨U, hU, hUF⟩ := (fromMax hT hmax).1
    have hUD : closed G U ⊆ closed G F := by
      rw [hUF]
      intro w hw
      by_contra hnc
      exact (mem_sdiff.1 hw).2 (hST (mem_sdiff.2 ⟨mem_univ _, hnc⟩))
    have he := Subset.antisymm (hmin U hU hUD) hUD
    rcases (h.maximal_failure_iff hs T).1 ⟨hT, hmax⟩ with
      ⟨u, hu, v, hv, huv, rfl⟩ | ⟨u, hu, v, hv, huv, rfl⟩
    · exact Or.inl ⟨u, hu, v, hv, huv, he.trans (hUF.trans (complement hs u v))⟩
    · exact Or.inr ⟨u, hu, v, hv, huv, he.trans (hUF.trans (complement hs.symm u v))⟩
  · rintro (⟨u, hu, v, hv, huv, rfl⟩ | ⟨u, hu, v, hv, huv, rfl⟩)
    · rw [← complement hs u v]
      exact fromMax (h.left_pair_failed hu hv huv) (fun _ => h.left_pair_maximal hs hu hv huv)
    · rw [← complement hs.symm u v]
      exact fromMax (h.symm.left_pair_failed hu hv huv)
        (fun _ => h.symm.left_pair_maximal hs.symm hu hv huv)

theorem Family.closed_compl_of_reach (h : Family G A B) (hs : Sides A B)
    {S T : Finset V} (hfail : ¬PowerDominating G S) (hreach : Reach G (closed G S) T) :
    closed G (univ \ T) = univ \ S := by
  ext x
  simp only [mem_sdiff, mem_univ, true_and]
  constructor
  · intro hx hxs
    have hdis : Disjoint (univ \ T) (closed G S) := Finset.disjoint_left.2
      (fun _ hu hv => (mem_sdiff.1 hu).2 (hreach.subset hv))
    exact Finset.disjoint_left.1 ((disjoint_closed_comm G).1 hdis) hxs hx
  · intro hx
    obtain ⟨U, hSU, hxU, hU, hmax⟩ := h.exists_maximal_failure_excluding hs hfail hx
    obtain ⟨F, hF, hdis⟩ := (failed_iff_fort G).1 hU
    have hFU := maximal_failure_closed_fort G hF hdis hmax
    have hFD : Disjoint F (closed G S) := Finset.disjoint_left.2 fun _ hv hw =>
      Finset.disjoint_left.1 ((disjoint_closed_comm G).2 hdis) hv (closed_mono G hSU hw)
    have hsub : F ⊆ univ \ T := fun _ hv => mem_sdiff.2
      ⟨mem_univ _, Finset.disjoint_left.1 (hF.reach_disjoint hFD hreach) hv⟩
    exact closed_mono G hsub (hFU ▸ mem_sdiff.2 ⟨mem_univ _, hxU⟩)

theorem Family.no_propagation (h : Family G A B) (hs : Sides A B)
    {S : Finset V} (hfail : ¬PowerDominating G S) {u w : V} :
    ¬CanForce G (closed G S) u w := by
  intro hf
  have huS : u ∉ S := fun hu => hf.white ((mem_closed G).2 (Or.inr ⟨u, hu, hf.adj⟩))
  have hr : Reach G (closed G S) (insert w (closed G S)) := .step (.refl _) hf
  have hm : u ∈ closed G (univ \ insert w (closed G S)) := by
    rw [h.closed_compl_of_reach hs hfail hr]
    simp [huS]
  rcases (mem_closed G).1 hm with hu | ⟨z, hz, hzu⟩
  · exact (mem_sdiff.1 hu).2 (mem_insert_of_mem hf.blue)
  · obtain ⟨_, hzn⟩ := mem_sdiff.1 hz
    rw [hf.unique (fun he => hzn (mem_insert_of_mem he)) hzu.symm] at hzn
    exact hzn (mem_insert_self _ _)

theorem Family.initial_fort (h : Family G A B) (hs : Sides A B)
    {S : Finset V} (hfail : ¬PowerDominating G S) : Fort G (univ \ closed G S) :=
  fort_of_terminal G (fun he => hfail (show Reach G (closed G S) univ by rw [he]; exact .refl _))
    (fun _ _ => h.no_propagation hs hfail)

theorem Family.observed_outside_has_two (h : Family G A B) (hs : Sides A B)
    {S : Finset V} (hfail : ¬PowerDominating G S) {u : V} (hu : u ∈ closed G S)
    (huS : u ∉ S) :
    ∃ x ∉ closed G S, ∃ y ∉ closed G S, x ≠ y ∧ G.Adj u x ∧ G.Adj u y := by
  have hm : u ∈ closed G (univ \ closed G S) := by
    rw [h.closed_compl_of_reach hs hfail (.refl _)]
    simp [huS]
  rcases (mem_closed G).1 hm with hn | ⟨x, hx, hxu⟩
  · exact ((mem_sdiff.1 hn).2 hu).elim
  · obtain ⟨y, hy, hyx, huy⟩ := (h.initial_fort hs hfail).other
      (fun hh => (mem_sdiff.1 hh).2 hu) hx hxu.symm
    exact ⟨x, (mem_sdiff.1 hx).2, y, (mem_sdiff.1 hy).2, hyx.symm, hxu.symm, huy⟩

end PowerDominationRigidity
