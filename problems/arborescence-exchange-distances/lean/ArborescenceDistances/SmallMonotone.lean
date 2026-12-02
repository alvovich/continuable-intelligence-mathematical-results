import ArborescenceDistances.Nonsource

/-! # Shortest monotone walks in genuine small nonsource blocks -/

namespace ArborescenceDistances

open Finset

section Steps
variable {A V : Type*} [DecidableEq A] [DecidableEq V]

private theorem match_missing (head : A → V) {S T : Finset A}
    (hh : ∀ v, headCard head S v = headCard head T v) {a : A} (ha : a ∈ S \ T) :
    ∃ e ∈ T \ S, head a = head e := by
  obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
  let S' := S.filter (fun x => head x = head a)
  let T' := T.filter (fun x => head x = head a)
  have hs : a ∈ S' := mem_filter.mpr ⟨haS, rfl⟩
  have ht : a ∉ T' := fun h => haT (mem_filter.mp h).1
  have hn : ¬ T' ⊆ S' := fun h => ht ((eq_of_subset_of_card_le h (hh (head a)).le).symm ▸ hs)
  obtain ⟨e, he, hne⟩ := not_subset.mp hn
  obtain ⟨heT, hhead⟩ := mem_filter.mp he
  refine ⟨e, mem_sdiff.mpr ⟨heT, fun h => hne (mem_filter.mpr ⟨h, hhead⟩)⟩, hhead.symm⟩

omit [DecidableEq V] in
theorem filter_delta (p : A → Prop) [DecidablePred p] {S : Finset A} {a e : A}
    (ha : a ∈ S) (he : e ∉ S) :
    ((insert e (S.erase a)).filter p).card + (if p a then 1 else 0) =
        (S.filter p).card + (if p e then 1 else 0) := by
  have hne : e ∉ ((S.filter p).erase a) := fun h => he (mem_filter.mp (mem_erase.mp h).2).1
  rw [filter_insert, filter_erase]
  by_cases hp : p a
  · have hs : a ∈ S.filter p := mem_filter.mpr ⟨ha, hp⟩
    have hpos := card_pos.mpr (show (S.filter p).Nonempty from ⟨a, hs⟩)
    by_cases hq : p e
    · simp only [hp, hq, ite_true, card_insert_of_notMem hne, card_erase_of_mem hs]
      omega
    · simp only [hp, hq, ite_true, ite_false, card_erase_of_mem hs, Nat.add_zero]
      omega
  · have hs : a ∉ S.filter p := fun hm => hp (mem_filter.mp hm).2
    by_cases hq : p e
    · have hne' : e ∉ S.filter p := fun h => he (mem_filter.mp h).1
      simp only [hp, hq, ite_true, ite_false, erase_eq_of_notMem hs, Nat.add_zero,
        card_insert_of_notMem hne']
    · simp only [hp, hq, ite_false, erase_eq_of_notMem hs, Nat.add_zero]

private theorem exists_threshold_swap (head : A → V) (p : A → Prop) [DecidablePred p]
    {S T : Finset A} {k : ℕ} (hS : k ≤ (S.filter p).card) (hT : k ≤ (T.filter p).card)
    (hsame : ∀ v, headCard head S v = headCard head T v) (hne : S ≠ T) :
    ∃ a ∈ S \ T, ∃ e ∈ T \ S, head a = head e ∧
      k ≤ ((insert e (S.erase a)).filter p).card := by
  obtain ⟨a₀, ha₀, e₀, he₀, hh₀⟩ := exists_same_head_toward head hsame hne
  by_cases hlt : k < (S.filter p).card
  · refine ⟨a₀, ha₀, e₀, he₀, hh₀, ?_⟩
    have hd := filter_delta p (mem_sdiff.mp ha₀).1 (mem_sdiff.mp he₀).2
    split at hd <;> omega
  have hcount : (S.filter p).card = k := by omega
  by_contra! hno
  have loses {a e : A} (ha : a ∈ S \ T) (he : e ∈ T \ S) (hh : head a = head e) :
      p a ∧ ¬ p e := by
    have hc := hno a ha e he hh
    have hd := filter_delta p (mem_sdiff.mp ha).1 (mem_sdiff.mp he).2
    by_cases hpa : p a <;> by_cases hpe : p e <;> simp [hpa, hpe] at hd ⊢ <;> omega
  have hTS : T.filter p ⊆ S.filter p := by
    intro e he
    obtain ⟨heT, hp⟩ := mem_filter.mp he
    by_cases heS : e ∈ S
    · exact mem_filter.mpr ⟨heS, hp⟩
    have he' : e ∈ T \ S := mem_sdiff.mpr ⟨heT, heS⟩
    obtain ⟨a, ha, hh⟩ := match_missing head (fun v => (hsame v).symm) he'
    exact ((loses ha he' hh.symm).2 hp).elim
  have hne' : T.filter p ≠ S.filter p := by
    intro he
    have ha : a₀ ∈ S.filter p := mem_filter.mpr ⟨(mem_sdiff.mp ha₀).1, (loses ha₀ he₀ hh₀).1⟩
    rw [← he] at ha
    exact (mem_sdiff.mp ha₀).2 (mem_filter.mp ha).1
  have hb := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne'⟩)
  omega

omit [DecidableEq V] in
theorem walk_of_toward_step {Valid : Finset A → Prop} (s t : {S : Finset A // Valid S})
    (step : ∀ u : {S : Finset A // Valid S}, u.1 ≠ t.1 →
      ∃ v : {S : Finset A // Valid S}, TowardExchange t.1 u.1 v.1) :
    Walk (fun u v : {S : Finset A // Valid S} => TowardExchange t.1 u.1 v.1)
      (s.1 \ t.1).card s t := by
  have aux (n : ℕ) (s' : {S : Finset A // Valid S}) (hn : (s'.1 \ t.1).card = n) :
      Walk (fun u v : {S : Finset A // Valid S} => TowardExchange t.1 u.1 v.1) n s' t := by
    induction n using Nat.strong_induction_on generalizing s' with
    | h n ih =>
      by_cases h : s'.1 = t.1
      · obtain rfl : s' = t := Subtype.ext h
        have hzero : n = 0 := by simpa using hn.symm
        rw [hzero]
        exact Walk.refl _
      obtain ⟨v, hv⟩ := step s' h
      have hcards := hv.card_sdiff
      have hlt : (v.1 \ t.1).card < n := by omega
      have hw := ih _ hlt v rfl
      have hfirst : Walk (fun u w : {S : Finset A // Valid S} =>
        TowardExchange t.1 u.1 w.1) 1 s' v :=
        TokenSlidingDistances.Walk.cons ⟨rfl, hv⟩ (.nil _)
      have hsum : 1 + (v.1 \ t.1).card = n := by omega
      exact hsum ▸ hfirst.append hw
  exact aux _ s rfl

end Steps

namespace Digraph
variable {V A : Type*} {b : ℕ} [DecidableEq V] [Fintype V] [DecidableEq A]
variable (D : Digraph V A b)

omit [Fintype V] [DecidableEq A] in
private theorem headCard_zero_outside {S : Finset A} {c : Fin (b + 1)} {v : V}
    (hs : ∀ a ∈ S, D.block (D.head a) = c) (hv : D.block v ≠ c) :
    headCard D.head S v = 0 := by
  unfold headCard
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a h
  obtain ⟨ha, he⟩ := mem_filter.mp h
  exact hv (he ▸ hs a ha)

/-- Every exchange can be chosen from endpoint differences at a small simple
nonsource factor, keeping at least `k` original entering identifiers. -/
theorem small_nonsource_monotone {k : ℕ} {fixed : Option V} {c : Fin (b + 1)} (hc : c ≠ 0)
    (simple : SimpleInput D.tail D.head)
    (small : Fintype.card {v // D.block v = c} ≤ k + 1)
    (S T : D.LocalState k fixed c) :
    Walk (fun u v : D.LocalState k fixed c => TowardExchange T.1 u.1 v.1)
      (S.1 \ T.1).card S T ∧
    routeDistance (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) S T =
      (↑(S.1 \ T.1).card : ℕ∞) := by
  have ht := (D.small_nonsource_feasible_iff hc simple small
    (D.local_feasible_supported T.2)).mp T.2
  let p := fun a => D.block (D.tail a) ≠ c
  have step (u : D.LocalState k fixed c) (hne : u.1 ≠ T.1) :
      ∃ v : D.LocalState k fixed c, TowardExchange T.1 u.1 v.1 := by
    have hu := (D.small_nonsource_feasible_iff hc simple small
      (D.local_feasible_supported u.2)).mp u.2
    have hh (x : V) : headCard D.head u.1 x = headCard D.head T.1 x := by
      by_cases hx : D.block x = c
      · exact (hu.1 x hx).trans (ht.1 x hx).symm
      · exact (D.headCard_zero_outside (D.local_feasible_supported u.2) hx).trans
          (D.headCard_zero_outside (D.local_feasible_supported T.2) hx).symm
    obtain ⟨a, ha, e, he, hhe, hkeep⟩ := exists_threshold_swap D.head p hu.2 ht.2 hh hne
    let X := insert e (u.1.erase a)
    have hX : ∀ j ∈ X, D.block (D.head j) = c := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact D.local_feasible_supported T.2 _ (mem_sdiff.mp he).1
      · exact D.local_feasible_supported u.2 _ (mem_erase.mp hj).2
    have valid := (D.small_nonsource_feasible_iff (fixed := fixed) hc simple small hX).mpr
      ⟨fun x hx => (headCard_eq_of_swap D.head (mem_sdiff.mp ha).1 (mem_sdiff.mp he).2 hhe x).trans
        (hu.1 x hx), hkeep⟩
    exact ⟨⟨X, valid⟩, a, ha, e, he, rfl⟩
  have hw := walk_of_toward_step S T step
  exact ⟨hw, routeDistance_eq_natCast (shortest_of_toward_walk hw rfl)⟩

end Digraph
end ArborescenceDistances
