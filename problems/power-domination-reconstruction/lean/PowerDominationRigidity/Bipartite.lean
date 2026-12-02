import PowerDominationRigidity.Theorem

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

theorem Sides.across_pair_fort (hs : Sides A B) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hn : x ≠ y) : Fort (across A B hs.disjoint) {x, y} := by
  constructor
  · exact ⟨x, mem_insert_self _ _⟩
  · intro u w _ hw huw
    have hwA := insert_subset hx (singleton_subset_iff.2 hy) hw
    have huB : u ∈ B := by
      rcases huw with h | h
      · exact (hs.not_right hwA h.2).elim
      · exact h.1
    rcases mem_insert.1 hw with rfl | he
    · exact ⟨y, by simp, hn.symm, Or.inr ⟨huB, hy⟩⟩
    · obtain rfl := mem_singleton.1 he
      exact ⟨x, mem_insert_self _ _, hn, Or.inr ⟨huB, hx⟩⟩

theorem Sides.across_failed_of_left (hs : Sides A B) {S : Finset V} (hS : LeftFailure A S) :
    ¬PowerDominating (across A B hs.disjoint) S := by
  obtain ⟨x, hx, y, hy, hn⟩ := one_lt_card.1 (show 1 < (A \ S).card from hS.2)
  obtain ⟨hxA, hxS⟩ := mem_sdiff.1 hx
  obtain ⟨hyA, hyS⟩ := mem_sdiff.1 hy
  apply (failed_iff_fort _).2
  refine ⟨{x, y}, hs.across_pair_fort hxA hyA hn, ?_⟩
  apply Finset.disjoint_left.2
  intro v hv hvc
  rcases (mem_closed _).1 hvc with h | ⟨u, hu, huv⟩
  · have he : v = x ∨ v = y := by simpa using h
    exact he.elim (fun e => hxS (e ▸ hv)) (fun e => hyS (e ▸ hv))
  · have huA := insert_subset hxA (singleton_subset_iff.2 hyA) hu
    exact huv.elim (fun hh => hs.not_right (hS.1 hv) hh.2)
      (fun hh => hs.not_right huA hh.1)

theorem Sides.across_symm (hs : Sides A B) :
    across A B hs.disjoint = across B A hs.disjoint.symm := by
  ext x y
  exact or_comm

theorem Sides.across_PD_of_mixed (hs : Sides A B) {S : Finset V}
    {a b : V} (ha : a ∈ S) (haA : a ∈ A) (hb : b ∈ S) (hbB : b ∈ B) :
    PowerDominating (across A B hs.disjoint) S := by
  have hclose : closed (across A B hs.disjoint) S = univ := by
    apply univ_subset_iff.1
    intro v _
    apply (mem_closed _).2
    rcases hs.mem_or_mem v with h | h
    · exact Or.inr ⟨b, hb, Or.inr ⟨hbB, h⟩⟩
    · exact Or.inr ⟨a, ha, Or.inl ⟨haA, h⟩⟩
  unfold PowerDominating
  rw [hclose]
  exact .refl _

theorem Sides.across_PD_of_left (hs : Sides A B) {S : Finset V}
    (hS : S ⊆ A) (hsmall : (A \ S).card ≤ 1) :
    PowerDominating (across A B hs.disjoint) S := by
  classical
  let K := across A B hs.disjoint
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, sdiff_empty] at hsmall
    have := hs.left_large
    omega
  obtain ⟨a, ha⟩ := hne
  have hbSeen : B ⊆ closed K S := fun b hb =>
    (mem_closed K).2 (Or.inr ⟨a, ha, Or.inl ⟨hS ha, hb⟩⟩)
  by_cases hseen : closed K S = univ
  · unfold PowerDominating
    rw [hseen]
    exact .refl _
  have hwhite : ∃ w : V, w ∉ closed K S := by
    by_contra! h
    exact hseen (univ_subset_iff.1 (fun w _ => h w))
  obtain ⟨w, hw⟩ := hwhite
  have hwA : w ∈ A := (hs.mem_or_mem w).resolve_right (fun h => hw (hbSeen h))
  have hwS : w ∉ S := fun h => hw (subset_closed K S h)
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < B.card by have := hs.right_large; omega)
  have honly (z : V) (hz : z ∉ closed K S) : z = w := by
    have hzA : z ∈ A := (hs.mem_or_mem z).resolve_right (fun h => hz (hbSeen h))
    exact card_le_one.1 hsmall z (mem_sdiff.2 ⟨hzA, fun h => hz (subset_closed K S h)⟩)
      w (mem_sdiff.2 ⟨hwA, hwS⟩)
  have hf : CanForce K (closed K S) b w :=
    ⟨hbSeen hb, hw, Or.inr ⟨hb, hwA⟩, fun hz _ => honly _ hz⟩
  have he : insert w (closed K S) = univ := by
    apply univ_subset_iff.1
    intro x _
    by_cases hx : x ∈ closed K S
    · exact mem_insert_of_mem hx
    · exact mem_insert.2 (Or.inl (honly x hx))
  change Reach K (closed K S) univ
  rw [← he]
  exact .step (.refl _) hf

theorem Sides.across_family (hs : Sides A B) : Family (across A B hs.disjoint) A B := by
  intro S
  constructor
  · intro hf
    classical
    by_cases ha : S ⊆ A
    · left
      refine ⟨ha, ?_⟩
      by_contra! hsmall
      exact hf (hs.across_PD_of_left ha (by omega))
    · by_cases hb : S ⊆ B
      · right
        refine ⟨hb, ?_⟩
        by_contra! hsmall
        apply hf
        rw [hs.across_symm]
        exact hs.symm.across_PD_of_left hb (by omega)
      · obtain ⟨b, hbS, hbA⟩ := not_subset.1 ha
        obtain ⟨a, haS, haB⟩ := not_subset.1 hb
        exact (hf (hs.across_PD_of_mixed haS ((hs.mem_or_mem a).resolve_right haB)
          hbS (hs.right_iff.2 hbA))).elim
  · rintro (h | h)
    · exact hs.across_failed_of_left h
    · rw [hs.across_symm]
      exact hs.symm.across_failed_of_left h

theorem Family.swapped_requires_left_three (h : Family G A B) (hs : Sides A B)
    {v b : V} (hv : v ∈ A) (hb : b ∈ B)
    (hadj : ∀ x y, G.Adj (Equiv.swap v b x) (Equiv.swap v b y) ↔
      (across A B hs.disjoint).Adj x y) : A.card = 3 := by
  classical
  by_contra hcard
  have ha := hs.left_large
  have hmore : 3 < A.card := by omega
  obtain ⟨q, hq, hqv⟩ := exists_mem_notMem_of_card_lt_card
    (s := {v}) (t := A) (by simp; omega)
  have hqv' : q ≠ v := by simpa using hqv
  have hpair : ({v, q} : Finset V) ⊆ A := insert_subset hv (singleton_subset_iff.2 hq)
  have htwo : 1 < (A \ {v, q}).card := by
    rw [card_sdiff_of_subset hpair, card_pair hqv'.symm]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 htwo
  let e := Equiv.swap v b
  have heA {z : V} (hz : z ∈ A) (hn : z ≠ v) : e z = z :=
    Equiv.swap_apply_of_ne_of_ne hn (fun he => hs.not_left hb (he ▸ hz))
  have hEq : ∀ z ∈ ({x, y} : Finset V), e z = z := by
    intro z hz
    have hzA : z ∈ A \ {v, q} := insert_subset hx (singleton_subset_iff.2 hy) hz
    have hzv : z ≠ v := fun he => (mem_sdiff.1 hzA).2 (he ▸ mem_insert_self _ _)
    exact heA (mem_sdiff.1 hzA).1 hzv
  have hF := hs.across_pair_fort (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1 hxy
  have hFG : Fort G {x, y} := by
    refine ⟨hF.nonempty, ?_⟩
    intro z w hz hw hzw
    have hezn : e z ∉ ({x, y} : Finset V) := by
      intro hez
      exact hz (e.injective (hEq (e z) hez |>.symm) ▸ hez)
    have hzAdj : (across A B hs.disjoint).Adj (e z) w := by
      apply (hadj (e z) w).1
      rwa [Equiv.swap_apply_self, hEq w hw]
    obtain ⟨u, hu, hun, hau⟩ := hF.other hezn hw hzAdj
    refine ⟨u, hu, hun, ?_⟩
    have hh := (hadj (e z) u).2 hau
    change G.Adj (e (e z)) (e u) at hh
    rw [show e (e z) = z from Equiv.swap_apply_self v b z, hEq u hu] at hh
    exact hh
  have hDis : Disjoint ({b, q} : Finset V) (closed G {x, y}) := by
    apply Finset.disjoint_left.2
    intro z hz hzC
    have hez : e z ∈ A := by
      rcases mem_insert.1 hz with rfl | hz
      · simpa [e, Equiv.swap_apply_right] using hv
      · obtain rfl := mem_singleton.1 hz
        simpa [heA hq hqv'] using hq
    rcases (mem_closed G).1 hzC with hzF | ⟨w, hw, hwz⟩
    · have hzA : z ∈ A \ {v, q} := insert_subset hx (singleton_subset_iff.2 hy) hzF
      rcases mem_insert.1 hz with rfl | hz
      · exact hs.not_left hb (mem_sdiff.1 hzA).1
      · exact (mem_sdiff.1 hzA).2 (mem_insert_of_mem hz)
    · have hwA : w ∈ A := (mem_sdiff.1
        (insert_subset hx (singleton_subset_iff.2 hy) hw)).1
      have hwz' : G.Adj (e w) (e (e z)) := by rwa [hEq w hw, Equiv.swap_apply_self]
      exact ((hadj w (e z)).1 hwz').elim (fun hp => hs.not_right hez hp.2)
        (fun hp => hs.not_right hwA hp.1)
  have hf : ¬PowerDominating G {b, q} := (failed_iff_fort G).2 ⟨{x, y}, hFG, hDis⟩
  rcases (h _).1 hf with hl | hr
  · exact hs.not_left hb (hl.1 (mem_insert_self _ _))
  · exact hs.not_right hq (hr.1 (by simp))

theorem Family.swapped_requires_three (h : Family G A B) (hs : Sides A B)
    {v b : V} (hv : v ∈ A) (hb : b ∈ B)
    (hadj : ∀ x y, G.Adj (Equiv.swap v b x) (Equiv.swap v b y) ↔
      (across A B hs.disjoint).Adj x y) : A.card = 3 ∧ B.card = 3 := by
  refine ⟨h.swapped_requires_left_three hs hv hb hadj, ?_⟩
  apply h.symm.swapped_requires_left_three hs.symm hb hv
  intro x y
  rw [← Equiv.swap_comm v b, ← hs.across_symm]
  exact hadj x y

/-- The aligned family determines adjacency up to one cross-part transposition at sizes three. -/
theorem aligned_or_single_swap_of_equal_PD_family (hs : Sides A B) (hi : NoIsolates G)
    (he : ∀ S : Finset V, PowerDominating G S ↔ PowerDominating (across A B hs.disjoint) S) :
    (∀ x y, G.Adj x y ↔ (across A B hs.disjoint).Adj x y) ∨
      (A.card = 3 ∧ B.card = 3 ∧ ∃ v ∈ A, ∃ b ∈ B, ∀ x y,
        G.Adj (Equiv.swap v b x) (Equiv.swap v b y) ↔ (across A B hs.disjoint).Adj x y) := by
  have hf : Family G A B := fun S => (not_congr (he S)).trans (hs.across_family S)
  rcases hf.aligned_or_swapped hs hi with h | ⟨v, hv, b, hb, hh⟩
  · exact Or.inl h
  · obtain ⟨ha, hb'⟩ := hf.swapped_requires_three hs hv hb hh
    exact Or.inr ⟨ha, hb', v, hv, b, hb, hh⟩

/-- The literal family equality with the complete bipartite graph implies graph isomorphism. -/
theorem rigid_of_equal_PD_family (hs : Sides A B) (hi : NoIsolates G)
    (he : ∀ S : Finset V, PowerDominating G S ↔ PowerDominating (across A B hs.disjoint) S) :
    Nonempty (G ≃g completeBipartiteGraph (Fin A.card) (Fin B.card)) :=
  Family.rigid (fun S => (not_congr (he S)).trans (hs.across_family S)) hs hi

end PowerDominationRigidity
