import PowerDominationRigidity.Reconstruction

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

structure StarAt (G : SimpleGraph V) (A B : Finset V) (v b : V) : Prop where
  left : v ∈ A
  right : b ∈ B
  edge : G.Adj v b
  uniqueCross : ∀ w ∈ B, G.Adj v w → w = b
  spokes : ∀ q ∈ A, q ≠ v → G.Adj v q
  leaves : ∀ q ∈ A, q ≠ v → ∀ z ∈ A, z ≠ v → ¬G.Adj q z
  oppositeUnique : ∀ z ∈ A, G.Adj b z → z = v
  unobserved : ∀ q ∈ A, q ≠ v →
    q ∉ closed G (A \ {v, q}) ∧ b ∉ closed G (A \ {v, q})

theorem Family.omitted_vertices_of_low_cross (h : Family G A B) (hs : Sides A B)
    {v q : V} (hv : v ∈ A) (hq : q ∈ A) (hqv : q ≠ v)
    (hd : (neighborsIn G B v).card ≤ 1)
    (hinside : 2 ≤ (neighborsIn G A v).card) :
    ∃ b ∈ B, G.Adj v b ∧ G.Adj v q ∧
      q ∉ closed G (A \ {v, q}) ∧ b ∉ closed G (A \ {v, q}) := by
  let S := A \ {v, q}
  have hvs : v ∉ S := by simp [S]
  have hseen : v ∈ closed G S := by
    have hp : ({q} : Finset V).card < (neighborsIn G A v).card := by
      rw [card_singleton]
      exact hinside
    obtain ⟨w, hw, hwq⟩ := exists_mem_notMem_of_card_lt_card hp
    have hwa := (mem_neighborsIn.1 hw).1
    have hvw := (mem_neighborsIn.1 hw).2
    have hws : w ∈ S := mem_sdiff.2 ⟨hwa, by simp [hvw.ne.symm, hwq]⟩
    exact (mem_closed G).2 (Or.inr ⟨w, hws, hvw.symm⟩)
  obtain ⟨x, hx, y, hy, hxy, hvx, hvy⟩ :=
    h.observed_outside_has_two hs (h.left_pair_failed hv hq hqv.symm) hseen hvs
  have forceQ {w : V} (hw : w ∉ closed G S) (hvw : G.Adj v w) (hwa : w ∈ A) : w = q := by
    by_contra hwq
    exact hw (subset_closed G S (mem_sdiff.2 ⟨hwa, by simp [hvw.ne.symm, hwq]⟩))
  rcases hs.mem_or_mem x with hxa | hxb
  · have hxq := forceQ hx hvx hxa
    subst x
    have hyb : y ∈ B := (hs.mem_or_mem y).resolve_left
      (fun hya => hxy (forceQ hy hvy hya).symm)
    exact ⟨y, hyb, hvy, hvx, hx, hy⟩
  · rcases hs.mem_or_mem y with hya | hyb
    · have hyq := forceQ hy hvy hya
      subst y
      exact ⟨x, hxb, hvx, hvy, hy, hx⟩
    · exact False.elim (hxy (card_le_one.1 hd x (mem_neighborsIn.2 ⟨hxb, hvx⟩)
        y (mem_neighborsIn.2 ⟨hyb, hvy⟩)))

theorem Family.star_of_low_cross (h : Family G A B) (hs : Sides A B) (hi : NoIsolates G)
    {v : V} (hv : v ∈ A) (hd : (neighborsIn G B v).card ≤ 1) :
    ∃ b, StarAt G A B v b := by
  have hinside : 2 ≤ (neighborsIn G A v).card := by
    have hl := h.degree_lower hs hi v
    rw [degree_split hs v] at hl
    omega
  obtain ⟨q, hq, hqv⟩ := exists_mem_notMem_of_card_lt_card
    (s := {v}) (t := A) (by simp; have := hs.left_large; omega)
  obtain ⟨b, hb, hvb, _, _, _⟩ :=
    h.omitted_vertices_of_low_cross hs hv hq (by simpa using hqv) hd hinside
  have huniq : ∀ w ∈ B, G.Adj v w → w = b := fun w hw hvw =>
    card_le_one.1 hd w (mem_neighborsIn.2 ⟨hw, hvw⟩) b (mem_neighborsIn.2 ⟨hb, hvb⟩)
  have hall : ∀ w ∈ A, w ≠ v → G.Adj v w ∧
      w ∉ closed G (A \ {v, w}) ∧ b ∉ closed G (A \ {v, w}) := by
    intro w hw hwv
    obtain ⟨c, hc, hvc, hvw, hwu, hcu⟩ :=
      h.omitted_vertices_of_low_cross hs hv hw hwv hd hinside
    have hcb := huniq c hc hvc
    exact ⟨hvw, hwu, hcb ▸ hcu⟩
  refine ⟨b, ⟨hv, hb, hvb, huniq, fun w hw hn => (hall w hw hn).1, ?_, ?_,
    fun w hw hn => (hall w hw hn).2⟩⟩
  · intro x hx hxv y hy hyv hxy
    have hneq : y ≠ x := hxy.ne.symm
    have hyS : y ∈ A \ {v, x} := mem_sdiff.2 ⟨hy, by simp [hyv, hneq]⟩
    exact (hall x hx hxv).2.1 ((mem_closed G).2 (Or.inr ⟨y, hyS, hxy.symm⟩))
  · intro z hz hbz
    by_contra hzv
    obtain ⟨w, hwp⟩ := hs.card_pair_complement hv hz (Ne.symm hzv)
    have hw := (mem_sdiff.1 hwp).1
    have hwn := (mem_sdiff.1 hwp).2
    have hwv : w ≠ v := fun he => hwn (he ▸ mem_insert_self _ _)
    have hwz : w ≠ z := fun he => hwn (he ▸ mem_insert_of_mem (mem_singleton_self _))
    have hzS : z ∈ A \ {v, w} := mem_sdiff.2 ⟨hz, by simp [hzv, hwz.symm]⟩
    exact (hall w hw hwv).2.2 ((mem_closed G).2 (Or.inr ⟨z, hzS, hbz.symm⟩))

theorem Family.opposite_star (h : Family G A B) (hs : Sides A B) (hi : NoIsolates G)
    {v b : V} (hv : StarAt G A B v b) : StarAt G B A b v := by
  have hc : (neighborsIn G A b).card ≤ 1 :=
    card_le_one.2 fun x hx y hy =>
      (hv.oppositeUnique x (mem_neighborsIn.1 hx).1 (mem_neighborsIn.1 hx).2).trans
        (hv.oppositeUnique y (mem_neighborsIn.1 hy).1 (mem_neighborsIn.1 hy).2).symm
  obtain ⟨v', hv'⟩ := h.symm.star_of_low_cross hs.symm hi hv.right hc
  have he := hv.oppositeUnique v' hv'.right hv'.edge
  exact he ▸ hv'

theorem Family.leaf_cross_complete (h : Family G A B) (hs : Sides A B)
    (hi : NoIsolates G) {v b : V} (hv : StarAt G A B v b) (hb : StarAt G B A b v) :
    ∀ q ∈ A, q ≠ v → ∀ w ∈ B, w ≠ b → G.Adj q w := by
  intro q hq hqv w hw hwb
  have hwv : w ≠ v := fun he => hs.not_left hw (he ▸ hv.left)
  have hloc : neighborsIn G B w ⊆ {b} := by
    intro x hx
    obtain ⟨hxB, hwx⟩ := mem_neighborsIn.1 hx
    by_contra hn
    exact hb.leaves w hw hwb x hxB (fun he => hn (mem_singleton.2 he)) hwx
  have hlc : (neighborsIn G B w).card ≤ 1 := by simpa using card_le_card hloc
  have hdeg := h.degree_lower hs hi w
  rw [degree_split hs w] at hdeg
  have hc : 2 ≤ (neighborsIn G A w).card := by omega
  have hqcard : ({q} : Finset V).card < (neighborsIn G A w).card := by rw [card_singleton]; exact hc
  obtain ⟨x, hx, hxq⟩ := exists_mem_notMem_of_card_lt_card hqcard
  obtain ⟨hxA, hwx⟩ := mem_neighborsIn.1 hx
  have hxv : x ≠ v := fun he => hwb (hv.uniqueCross w hw (he ▸ hwx.symm))
  let S := A \ {v, q}
  have hxS : x ∈ S := mem_sdiff.2 ⟨hxA, by simp [hxv, hxq]⟩
  have hwSeen : w ∈ closed G S := (mem_closed G).2 (Or.inr ⟨x, hxS, hwx.symm⟩)
  have hwS : w ∉ S := fun hm => hs.not_left hw (mem_sdiff.1 hm).1
  obtain ⟨u, hu, z, hz, huz, hwu, hwz⟩ :=
    h.observed_outside_has_two hs (h.left_pair_failed hv.left hq hqv.symm) hwSeen hwS
  have only {t : V} (ht : t ∉ closed G S) (hwt : G.Adj w t) : t = b ∨ t = q := by
    rcases hs.mem_or_mem t with htA | htB
    · right
      by_contra htq
      have htv : t ≠ v := fun he => hwb (hv.uniqueCross w hw (he ▸ hwt.symm))
      exact ht (subset_closed G S (mem_sdiff.2 ⟨htA, by simp [htv, htq]⟩))
    · exact Or.inl (mem_singleton.1 (hloc (mem_neighborsIn.2 ⟨htB, hwt⟩)))
  rcases only hu hwu with he | he
  · rcases (only hz hwz).resolve_left (fun he' => huz (he.trans he'.symm)) with he'
    exact he' ▸ hwz.symm
  · exact he ▸ hwu.symm

theorem StarAt.swapped_adjacency {v b : V} (hs : Sides A B)
    (hv : StarAt G A B v b) (hb : StarAt G B A b v)
    (hc : ∀ q ∈ A, q ≠ v → ∀ w ∈ B, w ≠ b → G.Adj q w) (x y : V) :
    G.Adj (Equiv.swap v b x) (Equiv.swap v b y) ↔
      (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
  have hvB := hs.not_right hv.left
  have hbA := hs.not_left hv.right
  have cases (z : V) : z = v ∨ z = b ∨ (z ∈ A ∧ z ≠ v) ∨ (z ∈ B ∧ z ≠ b) := by
    rcases hs.mem_or_mem z with hz | hz
    · by_cases he : z = v
      · exact Or.inl he
      · exact Or.inr (Or.inr (Or.inl ⟨hz, he⟩))
    · by_cases he : z = b
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inr ⟨hz, he⟩))
  have left {z : V} (hz : z ∈ A) (hn : z ≠ v) : Equiv.swap v b z = z :=
    Equiv.swap_apply_of_ne_of_ne hn (fun he => hbA (he ▸ hz))
  have right {z : V} (hz : z ∈ B) (hn : z ≠ b) : Equiv.swap v b z = z :=
    Equiv.swap_apply_of_ne_of_ne (fun he => hvB (he ▸ hz)) hn
  rcases cases x with rfl | rfl | ⟨hx, hxn⟩ | ⟨hx, hxn⟩ <;>
    rcases cases y with rfl | rfl | ⟨hy, hyn⟩ | ⟨hy, hyn⟩
  · simp [hvB]
  · simp [hv.left, hv.right, hv.edge.symm]
  · rw [Equiv.swap_apply_left, left hy hyn]
    simpa [hvB, hs.not_right hy] using (show ¬G.Adj _ y from
      fun hh => hyn (hv.oppositeUnique y hy hh))
  · rw [Equiv.swap_apply_left, right hy hyn]
    simp [hv.left, hy, hb.spokes y hy hyn]
  · simp [hv.left, hv.right, hv.edge]
  · simp [hbA]
  · rw [Equiv.swap_apply_right, left hy hyn]
    simp [hv.right, hy, hv.spokes y hy hyn]
  · rw [Equiv.swap_apply_right, right hy hyn]
    simpa [hbA, hs.not_left hy] using (show ¬G.Adj _ y from
      fun hh => hyn (hv.uniqueCross y hy hh))
  · rw [left hx hxn, Equiv.swap_apply_left]
    simpa [hs.not_right hx, hvB] using (show ¬G.Adj x _ from
      fun hh => hxn (hv.oppositeUnique x hx hh.symm))
  · rw [left hx hxn, Equiv.swap_apply_right]
    simp [hx, hv.right, (hv.spokes x hx hxn).symm]
  · rw [left hx hxn, left hy hyn]
    simp [hs.not_right hx, hs.not_right hy, hv.leaves x hx hxn y hy hyn]
  · rw [left hx hxn, right hy hyn]
    simp [hx, hy, hc x hx hxn y hy hyn]
  · rw [right hx hxn, Equiv.swap_apply_left]
    simp [hx, hv.left, (hb.spokes x hx hxn).symm]
  · rw [right hx hxn, Equiv.swap_apply_right]
    simpa [hs.not_left hx, hbA] using (show ¬G.Adj x _ from
      fun hh => hxn (hv.uniqueCross x hx hh.symm))
  · rw [right hx hxn, left hy hyn]
    simp [hx, hy, (hc y hy hyn x hx hxn).symm]
  · rw [right hx hxn, right hy hyn]
    simp [hs.not_left hx, hs.not_left hy, hb.leaves x hx hxn y hy hyn]

end PowerDominationRigidity
