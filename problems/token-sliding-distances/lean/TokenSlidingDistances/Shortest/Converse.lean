import TokenSlidingDistances.Sweeps

namespace TokenSlidingDistances

private theorem halfGraph_adj {n : ℕ} (x y : Vertex n) :
    (halfGraph n).Adj x y ↔
      match x, y with
      | .inl p, .inr q | .inr q, .inl p => q ≤ p
      | _, _ => False := by
  cases x <;> cases y <;> rfl

private def slot {n k : ℕ} (s : ℕ) (x : Fin k → Fin n) (i : Fin k) : Vertex n :=
  if decide (i.val < s) then .inl (x i) else .inr (x i)

private def coordinate {n : ℕ} : Vertex n → Fin n
  | .inl p => p
  | .inr p => p

private theorem coordinate_slot {n k s : ℕ} {x : Fin k → Fin n} (i : Fin k) :
    coordinate (slot s x i) = x i := by
  by_cases h : i.val < s <;> simp [slot, h, coordinate]

private theorem slot_inj {n k s : ℕ} {x : Fin k → Fin n} (hx : StrictMono x) :
    Function.Injective (slot s x) := fun i j h =>
  hx.injective (by simpa only [coordinate_slot] using congrArg coordinate h)

private theorem member_ordered {n k s : ℕ} {x : Fin k → Fin n} {a : Vertex n} :
    a ∈ orderedState s x ↔ ∃ i, slot s x i = a := by
  change a ∈ Finset.univ.image (slot s x) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private theorem frozen_slot {n k s : ℕ} {x : Fin k → Fin n} {F : Finset (Vertex n)}
    (hx : StrictMono x) (i : Fin k) (hf : slot s x i ∉ F)
    (h : orderedState s x = insert (slot s x i) F) (j : Fin k) :
    slot s x j ∈ F ↔ j ≠ i := by
  constructor
  · exact fun hj hji => hf (hji ▸ hj)
  · intro hji
    have hj : slot s x j ∈ orderedState s x := member_ordered.mpr ⟨j,rfl⟩
    rw [h, Finset.mem_insert] at hj
    exact hj.resolve_left (fun he => hji (slot_inj hx he))

private theorem replace_slot {n k s t : ℕ} {x y : Fin k → Fin n} {F : Finset (Vertex n)}
    (hx : StrictMono x) (i : Fin k) (hf : slot s x i ∉ F)
    (h : orderedState s x = insert (slot s x i) F)
    (hkeep : ∀ j, j ≠ i → slot t y j = slot s x j) :
    orderedState t y = insert (slot t y i) F := by
  ext a
  rw [member_ordered, Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    by_cases hj : j = i
    · exact Or.inl (hj ▸ rfl)
    · exact Or.inr ((hkeep j hj).symm ▸ (frozen_slot hx i hf h j).mpr hj)
  · rintro (rfl | ha)
    · exact ⟨i,rfl⟩
    · have ha' : a ∈ orderedState s x := h ▸ Finset.mem_insert_of_mem ha
      obtain ⟨j,rfl⟩ := member_ordered.mp ha'
      exact ⟨j,hkeep j ((frozen_slot hx i hf h j).mp ha)⟩

private theorem strict_update {n k : ℕ} {x : Fin k → Fin n} (hx : StrictMono x)
    (i : Fin k) (p : Fin n) (hl : ∀ j < i, x j < p) (hr : ∀ j, i < j → p < x j) :
    StrictMono (Function.update x i p) := by
  intro j l hjl
  by_cases hji : j = i
  · subst j
    simpa [Function.update, ne_of_gt hjl] using hr l hjl
  · by_cases hli : l = i
    · subst l
      simpa [Function.update, hji] using hl j hjl
    · simpa [Function.update, hji, hli] using hx hjl

/-- Recover the actual changed label, side and coordinate inequalities from any elementary slide. -/
theorem orderedState_slide_converse {n k s cost : ℕ} {x : Fin k → Fin n}
    {J : Finset (Vertex n)} (hs_bound : s ≤ k) (hx : StrictMono x)
    (h : Slide (halfGraph n) cost (orderedState s x) J) :
    cost = 1 ∧ ∃ i : Fin k, ∃ y : Fin k → Fin n,
      StrictMono y ∧ (∀ j, j ≠ i → y j = x j) ∧
      ((s = i.val ∧ x i ≤ y i ∧ J = orderedState (s+1) y) ∨
       (s = i.val+1 ∧ y i ≤ x i ∧ J = orderedState i.val y)) := by
  obtain ⟨F, source, target, _, ⟨hc, hs, ht, he⟩, hX, hJ⟩ := h
  have hm : source ∈ orderedState s x := hX ▸ Finset.mem_insert_self source F
  obtain ⟨i,rfl⟩ := member_ordered.mp hm
  refine ⟨hc, i, ?_⟩
  by_cases hi : i.val < s
  · cases target with
    | inl p => simp [slot, hi, halfGraph_adj] at he
    | inr p =>
      have hp : p ≤ x i := by simpa [slot, hi, halfGraph_adj] using he
      have hleft : ∀ j < i, x j < p := by
        intro j hji
        have hjs : j.val < s := Nat.lt_trans hji hi
        have hjf := (frozen_slot hx i hs.1 hX j).mpr hji.ne
        have := ht.2 hjf
        simpa [slot,hjs,halfGraph_adj,not_le] using this
      have his : s = i.val+1 := by
        by_contra hn
        have hlt : i.val+1 < s := by omega
        let j : Fin k := ⟨i.val+1,lt_of_lt_of_le hlt hs_bound⟩
        have hij : i < j := by change i.val < i.val+1; omega
        have hjf := (frozen_slot hx i hs.1 hX j).mpr (ne_of_gt hij)
        have hcontra : ¬p ≤ x j := by
          simpa [slot, show j.val < s from hlt, halfGraph_adj] using ht.2 hjf
        exact hcontra (hp.trans (hx hij).le)
      let y := Function.update x i p
      have hright : ∀ j, i < j → p < x j := fun j hij => hp.trans_lt (hx hij)
      have hkeep : ∀ j, j ≠ i → slot i.val y j = slot s x j := by
        intro j hj
        have hneq : j.val ≠ i.val := fun h' => hj (Fin.ext h')
        have hb : j.val < i.val ↔ j.val < s := by omega
        simp [slot,hb,y,Function.update_of_ne hj]
      refine ⟨y,strict_update hx i p hleft hright,fun j hj => Function.update_of_ne hj p x,
        Or.inr ⟨his,by simpa [y] using hp,?_⟩⟩
      rw [hJ,replace_slot hx i hs.1 hX hkeep]
      simp [slot,y]
  · cases target with
    | inr p => simp [slot, hi, halfGraph_adj] at he
    | inl p =>
      have hp : x i ≤ p := by simpa [slot,hi,halfGraph_adj] using he
      have his : s = i.val := by
        by_contra hn
        have hlt : s < i.val := by omega
        let j : Fin k := ⟨s,lt_trans hlt i.isLt⟩
        have hji : j < i := hlt
        have hjf := (frozen_slot hx i hs.1 hX j).mpr hji.ne
        have hjs : ¬j.val < s := Nat.lt_irrefl s
        have hcontra : ¬x j ≤ p := by
          simpa [slot,hjs,halfGraph_adj] using ht.2 hjf
        exact hcontra ((hx hji).le.trans hp)
      let y := Function.update x i p
      have hleft : ∀ j < i, x j < p := fun j hji => (hx hji).trans_le hp
      have hright : ∀ j, i < j → p < x j := by
        intro j hij
        have hjs : ¬j.val < s := by omega
        have hjf := (frozen_slot hx i hs.1 hX j).mpr (ne_of_gt hij)
        simpa [slot,hjs,halfGraph_adj,not_le] using ht.2 hjf
      have hkeep : ∀ j, j ≠ i → slot (s+1) y j = slot s x j := by
        intro j hj
        have hneq : j.val ≠ i.val := fun h' => hj (Fin.ext h')
        have hb : j.val < s+1 ↔ j.val < s := by omega
        simp [slot,hb,y,Function.update_of_ne hj]
      refine ⟨y,strict_update hx i p hleft hright,fun j hj => Function.update_of_ne hj p x,
        Or.inl ⟨his,by simpa [y] using hp,?_⟩⟩
      rw [hJ,replace_slot hx i hs.1 hX hkeep]
      simp [slot,y,his]

/-- The full ordered-state representation is unique at every admissible split. -/
theorem orderedState_unique {n k s t : ℕ} {x y : Fin k → Fin n}
    (hs : s ≤ k) (ht : t ≤ k) (hx : StrictMono x) (hy : StrictMono y)
    (h : orderedState s x = orderedState t y) : s = t ∧ x = y := by
  have coordinates_of {a b : ℕ} {z w : Fin k → Fin n}
      (he : orderedState a z = orderedState b w) : Set.range z ⊆ Set.range w := by
    rintro _ ⟨i,rfl⟩
    have hi : slot a z i ∈ orderedState a z := member_ordered.mpr ⟨i,rfl⟩
    rw [he] at hi
    obtain ⟨j,hj⟩ := member_ordered.mp hi
    exact ⟨j,by simpa only [coordinate_slot] using congrArg coordinate hj⟩
  have hxy : x = y := (hx.range_inj hy).mp
    (Set.Subset.antisymm (coordinates_of h) (coordinates_of h.symm))
  subst y
  have split_swap {a b : ℕ} (ha : a ≤ k)
      (he : orderedState a x = orderedState b x) : a ≤ b := by
    by_contra! hn
    let i : Fin k := ⟨b,lt_of_lt_of_le hn ha⟩
    have hi : slot a x i ∈ orderedState a x := member_ordered.mpr ⟨i,rfl⟩
    rw [he] at hi
    obtain ⟨j,hj⟩ := member_ordered.mp hi
    have hji : j = i := hx.injective
      (by simpa only [coordinate_slot] using congrArg coordinate hj)
    subst j
    have hib : ¬i.val < b := Nat.lt_irrefl _
    simp [slot,show i.val < a from hn,hib] at hj
  exact ⟨Nat.le_antisymm (split_swap hs h) (split_swap ht h.symm),rfl⟩

/-- A strictly ordered coordinate is at least its zero-based label index. -/
theorem index_le_ordered_rank {n k : ℕ} {x : Fin k → Fin n} (hx : StrictMono x)
    (i : Fin k) : i.val ≤ (x i).val := by
  have bound : ∀ j : ℕ, ∀ h : j < k, j ≤ (x ⟨j,h⟩).val := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro h
      have hj : j < k := Nat.lt_of_succ_lt h
      have hlt := hx (show (⟨j,hj⟩ : Fin k) < ⟨j+1,h⟩ from Nat.lt_succ_self j)
      have hprev := ih hj
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
  exact bound i.val i.isLt

theorem ordered_rank_sub_monotone {n k : ℕ} {x : Fin k → Fin n} (hx : StrictMono x) :
    Monotone (fun i : Fin k => (x i).val - i.val) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hlt := hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have hnat : (x i.castSucc).val < (x i.succ).val := hlt
    have ei : i.castSucc.val = i.val := rfl
    have ej : i.succ.val = i.val+1 := rfl
    omega

end TokenSlidingDistances
