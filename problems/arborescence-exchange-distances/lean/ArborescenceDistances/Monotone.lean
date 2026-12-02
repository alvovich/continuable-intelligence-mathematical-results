import ArborescenceDistances.ActualSCC

/-! # Head-preserving and monotone exchanges of arc sets -/

namespace ArborescenceDistances

open Finset

section Monotone
variable {A V : Type*} [DecidableEq A] [DecidableEq V]

/-- An exchange that removes an arc outside the target and inserts an arc of the target. -/
def TowardExchange (T S U : Finset A) : Prop :=
  ∃ a ∈ S \ T, ∃ e ∈ T \ S, U = insert e (S.erase a)

omit [DecidableEq V] in
theorem TowardExchange.exchange {T S U : Finset A} (h : TowardExchange T S U) :
    Exchange S U := by
  obtain ⟨a, ha, e, he, hU⟩ := h
  exact exchange_iff_erase_insert.mpr ⟨a, (mem_sdiff.mp ha).1, e, (mem_sdiff.mp he).2, hU⟩

omit [DecidableEq V] in
theorem TowardExchange.card_sdiff {T S U : Finset A} (h : TowardExchange T S U) :
    (U \ T).card + 1 = (S \ T).card := by
  obtain ⟨a, ha, e, he, rfl⟩ := h
  have hs : insert e (S.erase a) \ T = (S \ T).erase a := by
    ext d
    simp only [mem_sdiff, mem_insert, mem_erase]
    grind
  rw [hs, card_erase_of_mem ha]
  have hpos := card_pos.mpr (show (S \ T).Nonempty from ⟨a, ha⟩)
  omega

/-- The number of original arc identifiers selected at a fixed head. -/
def headCard (head : A → V) (S : Finset A) (v : V) : ℕ := (S.filter fun a => head a = v).card

theorem headCard_eq_of_swap (head : A → V) {S : Finset A} {a e : A}
    (ha : a ∈ S) (he : e ∉ S) (hhead : head a = head e) (v : V) :
    headCard head (insert e (S.erase a)) v = headCard head S v := by
  classical
  unfold headCard
  by_cases hv : head e = v
  · have ha' : a ∈ S.filter (fun d => head d = v) := mem_filter.mpr ⟨ha, hhead.trans hv⟩
    have he' : e ∉ (S.filter fun d => head d = v).erase a :=
      fun h => he (mem_filter.mp (mem_erase.mp h).2).1
    have hpos := card_pos.mpr (show (S.filter fun d => head d = v).Nonempty from ⟨a, ha'⟩)
    rw [filter_insert, if_pos hv, filter_erase, card_insert_of_notMem he', card_erase_of_mem ha']
    omega
  · have ha' : a ∉ S.filter (fun d => head d = v) := by simp [hhead, hv]
    rw [filter_insert, if_neg hv, filter_erase, erase_eq_of_notMem ha']

/-- The head classes of equal size contain paired surplus and missing identifiers. -/
theorem exists_same_head_toward (head : A → V) {S T : Finset A}
    (hh : ∀ v, headCard head S v = headCard head T v) (hne : S ≠ T) :
    ∃ a ∈ S \ T, ∃ e ∈ T \ S, head a = head e := by
  classical
  have hsub : ¬ S ⊆ T := by
    intro h
    have hnot : ¬ T ⊆ S := fun h' => hne (le_antisymm h h')
    obtain ⟨e, he, hen⟩ := not_subset.mp hnot
    have hstrict : S.filter (fun a => head a = head e) ⊂ T.filter (fun a => head a = head e) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ h, ?_⟩
      intro heq
      have heT : e ∈ T.filter (fun a => head a = head e) := mem_filter.mpr ⟨he, rfl⟩
      rw [← heq] at heT
      exact hen (mem_filter.mp heT).1
    have hlt := card_lt_card hstrict
    exact (Nat.ne_of_lt hlt) (hh (head e))
  obtain ⟨a, ha, han⟩ := not_subset.mp hsub
  let S' := S.filter (fun d => head d = head a)
  let T' := T.filter (fun d => head d = head a)
  have haS' : a ∈ S' := mem_filter.mpr ⟨ha, rfl⟩
  have haT' : a ∉ T' := fun h => han (mem_filter.mp h).1
  have hne' : T' ≠ S' := fun e => haT' (e.symm ▸ haS')
  have hsub' : ¬ T' ⊆ S' := fun h =>
    hne' (eq_of_subset_of_card_le h (hh (head a)).le)
  obtain ⟨e, he, hen⟩ := not_subset.mp hsub'
  have hE := mem_filter.mp he
  refine ⟨a, mem_sdiff.mpr ⟨ha, han⟩, e, mem_sdiff.mpr ⟨hE.1, ?_⟩, hE.2.symm⟩
  exact fun h => hen (mem_filter.mpr ⟨h, hE.2⟩)

/-- If every swap at a common head preserves feasibility, a walk uses only endpoint differences. -/
theorem walk_toward_of_headCard (head : A → V) {Valid : Finset A → Prop}
    (hvalid : ∀ {S a e}, Valid S → a ∈ S → e ∉ S → head a = head e →
      Valid (insert e (S.erase a))) (s t : {S : Finset A // Valid S})
    (hh : ∀ v, headCard head s.1 v = headCard head t.1 v) :
    Walk (fun u v : {S : Finset A // Valid S} => TowardExchange t.1 u.1 v.1)
      (s.1 \ t.1).card s t := by
  classical
  have aux (n : ℕ) (s' : {S : Finset A // Valid S}) (hn : (s'.1 \ t.1).card = n)
      (hcounts : ∀ v, headCard head s'.1 v = headCard head t.1 v) :
      Walk (fun u v : {S : Finset A // Valid S} => TowardExchange t.1 u.1 v.1) n s' t := by
    induction n using Nat.strong_induction_on generalizing s' with
    | h n ih =>
      by_cases h : s'.1 = t.1
      · obtain rfl : s' = t := Subtype.ext h
        have hzero : n = 0 := by simpa using hn.symm
        rw [hzero]
        exact Walk.refl _
      obtain ⟨a, ha, e, he, hhead⟩ := exists_same_head_toward head hcounts h
      let U := insert e (s'.1.erase a)
      let u : {S : Finset A // Valid S} :=
        ⟨U, hvalid s'.2 (mem_sdiff.mp ha).1 (mem_sdiff.mp he).2 hhead⟩
      have hs : TowardExchange t.1 s'.1 u.1 := ⟨a, ha, e, he, rfl⟩
      have hd := hs.card_sdiff
      have hlt : (u.1 \ t.1).card < n := by omega
      have hc (v : V) : headCard head u.1 v = headCard head t.1 v :=
        (headCard_eq_of_swap head (mem_sdiff.mp ha).1 (mem_sdiff.mp he).2 hhead v).trans (hcounts v)
      have hw := ih _ hlt u rfl hc
      have hfirst : Walk (fun x y : {S : Finset A // Valid S} =>
          TowardExchange t.1 x.1 y.1) 1 s' u :=
        TokenSlidingDistances.Walk.cons ⟨rfl, hs⟩ (.nil _)
      have hsum : 1 + (u.1 \ t.1).card = n := by omega
      exact hsum ▸ hfirst.append hw
  exact aux _ s rfl hh

omit [DecidableEq V] in
theorem card_sdiff_triangle (S U T : Finset A) :
    (S \ T).card ≤ (S \ U).card + (U \ T).card := by
  apply le_trans (card_le_card (t := S \ U ∪ U \ T) ?_) (card_union_le _ _)
  intro a ha
  have hs := mem_sdiff.mp ha
  by_cases hu : a ∈ U
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hu, hs.2⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hs.1, hu⟩)

omit [DecidableEq V] in
theorem card_sdiff_le_walk {Valid : Finset A → Prop} {n : ℕ}
    {s t : {S : Finset A // Valid S}}
    (w : Walk (fun u v : {S : Finset A // Valid S} => Exchange u.1 v.1) n s t) :
    (s.1 \ t.1).card ≤ n := by
  induction w with
  | nil => simp
  | @cons m n' u v w e _ ih =>
      exact (card_sdiff_triangle u.1 v.1 w.1).trans <| by
        rcases e with ⟨rfl, h⟩
        rw [h.1]
        omega

omit [DecidableEq V] in
theorem shortest_of_toward_walk {Valid : Finset A → Prop} {n : ℕ}
    {s t : {S : Finset A // Valid S}}
    (hw : Walk (fun u v : {S : Finset A // Valid S} => TowardExchange t.1 u.1 v.1) n s t)
    (hn : n = (s.1 \ t.1).card) :
    Shortest (fun u v : {S : Finset A // Valid S} => Exchange u.1 v.1) n s t :=
  ⟨hw.map id (fun h => h.exchange), fun _ h => hn ▸ card_sdiff_le_walk h⟩

end Monotone

end ArborescenceDistances
