import ArborescencePacking.Bridges

/-!
# Cuts and Edmonds' theorem

Submodularity of the cut function and the sufficiency half of Theorem 2.1 (Edmonds), by the
argument of Lovász. Together with `rooted_cut` this describes the states by indegrees and cuts.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset Relation

namespace Multidigraph

variable {V A : Type*} [DecidableEq V] (D : Multidigraph V A)

/-- The arc `a` enters the vertex set `X`. -/
def Enters (a : A) (X : Finset V) : Prop := D.tail a ∉ X ∧ D.head a ∈ X

instance (a : A) (X : Finset V) : Decidable (D.Enters a X) := by unfold Enters; infer_instance

/-- The number of arcs of `S` that enter `X`. -/
def cut (S : Finset A) (X : Finset V) : ℕ := (S.filter fun a => D.Enters a X).card

/-- Submodularity with the exact defect: the arcs between the two differences. -/
theorem cut_inter_add_cut_union (S : Finset A) (X Y : Finset V) :
    D.cut S (X ∩ Y) + D.cut S (X ∪ Y) +
      (S.filter fun a => (D.tail a ∈ X \ Y ∧ D.head a ∈ Y \ X) ∨
        (D.tail a ∈ Y \ X ∧ D.head a ∈ X \ Y)).card = D.cut S X + D.cut S Y := by
  simp only [cut, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [Enters, mem_inter, mem_union, mem_sdiff]
  by_cases h1 : D.tail a ∈ X <;> by_cases h2 : D.tail a ∈ Y <;> by_cases h3 : D.head a ∈ X <;>
    by_cases h4 : D.head a ∈ Y <;> simp [h1, h2, h3, h4]

theorem cut_submodular (S : Finset A) (X Y : Finset V) :
    D.cut S (X ∩ Y) + D.cut S (X ∪ Y) ≤ D.cut S X + D.cut S Y := by
  have := D.cut_inter_add_cut_union S X Y
  omega

variable [DecidableEq A]

theorem cut_erase {S : Finset A} {a : A} (ha : a ∈ S) (X : Finset V) :
    D.cut (S.erase a) X + (if D.Enters a X then 1 else 0) = D.cut S X := by
  unfold cut
  rw [filter_erase]
  split_ifs with h
  · exact card_erase_add_one (mem_filter.mpr ⟨ha, h⟩)
  · have h' : a ∉ S.filter fun a => D.Enters a X := fun hm => h (mem_filter.mp hm).2
    rw [erase_eq_of_notMem h', add_zero]

theorem cut_insert {S : Finset A} {a : A} (ha : a ∉ S) (X : Finset V) :
    D.cut (insert a S) X = D.cut S X + (if D.Enters a X then 1 else 0) := by
  have := D.cut_erase (mem_insert_self a S) X
  rw [erase_insert ha] at this
  exact this.symm

/-- The cut of a state after one exchange. -/
theorem cut_swap {S : Finset A} {a f : A} (ha : a ∈ S) (hf : f ∉ S) (X : Finset V) :
    D.cut (insert f (S.erase a)) X + (if D.Enters a X then 1 else 0) =
      D.cut S X + (if D.Enters f X then 1 else 0) := by
  have h1 := D.cut_erase ha X
  have h2 := D.cut_insert (fun h => hf (mem_of_mem_erase h) : f ∉ S.erase a) X
  omega

theorem indegree_swap {S : Finset A} {a f : A} (ha : a ∈ S) (hf : f ∉ S)
    (hh : D.head f = D.head a) (v : V) :
    D.indegree (insert f (S.erase a)) v = D.indegree S v := by
  unfold indegree
  rw [filter_insert, filter_erase, hh]
  split_ifs with h
  · rw [card_insert_of_notMem fun hm => hf (mem_filter.mp (mem_of_mem_erase hm)).1]
    exact card_erase_add_one (mem_filter.mpr ⟨ha, h⟩)
  · have h' : a ∉ S.filter fun a => D.head a = v := fun hm => h (mem_filter.mp hm).2
    rw [erase_eq_of_notMem h']

variable [Finite V]

omit [Finite V] in
/-- The next arc of the growing arborescence: it leaves `U` and enters no set at the bound. -/
theorem exists_growth_arc [Fintype V] {k : ℕ} {r : V} {S F : Finset A} {U : Finset V}
    (hS : ∀ X : Finset V, X.Nonempty → r ∉ X → k + 1 ≤ D.cut S X) (hr : r ∈ U)
    (hU : U ≠ univ) (hF : ∀ a ∈ F, D.head a ∈ U)
    (hcut : ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ D.cut (S \ F) X) :
    ∃ e ∈ S, D.tail e ∈ U ∧ D.head e ∉ U ∧
      ∀ Y : Finset V, r ∉ Y → D.Enters e Y → D.cut (S \ F) Y ≠ k := by
  classical
  -- outside `U` the arcs of `F` do not matter
  have hout : ∀ X : Finset V, X.Nonempty → r ∉ X → Disjoint X U → k + 1 ≤ D.cut (S \ F) X := by
    intro X hX hrX hd
    refine (hS X hX hrX).trans (card_le_card fun a ha => ?_)
    obtain ⟨haS, ha⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨haS, fun haF =>
      disjoint_left.mp hd ha.2 (hF a haF)⟩, ha⟩
  let 𝒞 : Finset (Finset V) := univ.filter fun X => r ∉ X ∧ ¬ X ⊆ U ∧ D.cut (S \ F) X = k
  by_cases h𝒞 : 𝒞.Nonempty
  · obtain ⟨X, hX, hmin⟩ := exists_min_image 𝒞 card h𝒞
    obtain ⟨hrX, hXU, hXk⟩ := (mem_filter.mp hX).2
    have hne : (X \ U).Nonempty := by rwa [sdiff_nonempty]
    have hbig := hout (X \ U) hne (fun h => hrX (mem_sdiff.mp h).1) sdiff_disjoint
    have hlt : ((S \ F).filter fun a => D.Enters a X).card <
        ((S \ F).filter fun a => D.Enters a (X \ U)).card := by
      change D.cut (S \ F) X < D.cut (S \ F) (X \ U); omega
    obtain ⟨e, he, heX⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨heS, het, heh⟩ := mem_filter.mp he
    rw [mem_filter] at heX
    simp only [Enters, mem_sdiff] at heS het heh heX
    have htX : D.tail e ∈ X := by tauto
    refine ⟨e, heS.1, by tauto, heh.2, fun Y hrY heY hYk => ?_⟩
    have hsub := D.cut_submodular (S \ F) X Y
    have h1 := hcut (X ∩ Y) ⟨D.head e, mem_inter.mpr ⟨heh.1, heY.2⟩⟩
      fun h => hrX (mem_inter.mp h).1
    have h2 := hcut (X ∪ Y) ⟨D.head e, mem_union_left _ heh.1⟩
      fun h => (mem_union.mp h).elim hrX hrY
    have hmem : X ∩ Y ∈ 𝒞 := mem_filter.mpr ⟨mem_univ _, fun h => hrX (mem_inter.mp h).1,
      fun h => heh.2 (h (mem_inter.mpr ⟨heh.1, heY.2⟩)), by omega⟩
    have hss : X ∩ Y ⊂ X := by
      refine ⟨inter_subset_left, fun h => heY.1 (mem_inter.mp (h htX)).2⟩
    exact absurd (hmin _ hmem) (not_le.mpr (card_lt_card hss))
  · have hne : (Uᶜ).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hU
    have := hS Uᶜ hne (by simpa using hr)
    obtain ⟨e, he⟩ := card_pos.mp (by unfold cut at this; omega :
      0 < (S.filter fun a => D.Enters a Uᶜ).card)
    simp only [mem_filter, Enters, mem_compl, not_not] at he
    refine ⟨e, he.1, he.2.1, he.2.2, fun Y hrY heY hYk => h𝒞 ⟨Y, ?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, hrY, fun h => he.2.2 (h heY.2), hYk⟩

/-- One arborescence can be removed while every cut loses at most one. -/
theorem exists_arborescence_cut {k : ℕ} {r : V} {S : Finset A}
    (hS : ∀ X : Finset V, X.Nonempty → r ∉ X → k + 1 ≤ D.cut S X) :
    ∃ F ⊆ S, D.IsArborescence r F ∧
      ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ D.cut (S \ F) X := by
  have := Fintype.ofFinite V
  have grow : ∀ n, 1 ≤ n → n ≤ Fintype.card V → ∃ (U : Finset V) (F : Finset A), U.card = n ∧
      r ∈ U ∧ F ⊆ S ∧ (∀ a ∈ F, D.head a ∈ U) ∧
      (∀ v, D.indegree F v = if v ∈ U ∧ v ≠ r then 1 else 0) ∧
      (∀ v ∈ U, ReflTransGen (D.Step F) r v) ∧
      ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ D.cut (S \ F) X := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine fun _ => ⟨{r}, ∅, rfl, mem_singleton_self r, empty_subset _, by simp, ?_, ?_, ?_⟩
      · intro v
        rw [if_neg (by simp)]
        rfl
      · intro v hv
        rw [mem_singleton.mp hv]
      · intro X hX hr
        have := hS X hX hr
        rw [sdiff_empty]
        omega
    | succ n hn ih =>
      intro hle
      obtain ⟨U, F, hUn, hr, hFS, hFU, hdeg, hreach, hcut⟩ := ih (by omega)
      have hU : U ≠ univ := by
        rintro rfl
        rw [card_univ] at hUn
        omega
      obtain ⟨e, heS, het, heh, hok⟩ := D.exists_growth_arc hS hr hU hFU hcut
      have heF : e ∉ F := fun h => heh (hFU e h)
      refine ⟨insert (D.head e) U, insert e F, by rw [card_insert_of_notMem heh, hUn],
        mem_insert_of_mem hr, insert_subset heS hFS, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hFU a ha)
      · intro v
        unfold indegree at hdeg ⊢
        rw [filter_insert]
        by_cases hv : D.head e = v
        · subst hv
          have h0 := hdeg (D.head e)
          rw [if_neg (fun h => heh h.1)] at h0
          rw [if_pos rfl, card_insert_of_notMem fun h => heF (mem_filter.mp h).1, h0,
            if_pos ⟨mem_insert_self _ _, fun h => heh (h ▸ hr)⟩]
        · rw [if_neg hv, hdeg v]
          have : v ∈ insert (D.head e) U ↔ v ∈ U := by
            rw [mem_insert]
            exact or_iff_right (Ne.symm hv)
          simp only [this]
      · have mono : ∀ v, ReflTransGen (D.Step F) r v → ReflTransGen (D.Step (insert e F)) r v :=
          fun v h => by
            induction h with
            | refl => exact .refl
            | tail _ e ih =>
              obtain ⟨a, ha, h⟩ := e
              exact ih.tail ⟨a, mem_insert_of_mem ha, h⟩
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact (mono _ (hreach _ het)).tail ⟨e, mem_insert_self _ _, rfl, rfl⟩
        · exact mono v (hreach v hv)
      · intro X hX hrX
        have h1 := hcut X hX hrX
        have h2 := D.cut_erase (mem_sdiff.mpr ⟨heS, heF⟩) X
        have h3 : S \ insert e F = (S \ F).erase e := by
          ext a; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
        rw [h3]
        split_ifs at h2 with h
        · have := hok X hrX h
          omega
        · omega
  obtain ⟨U, F, hU, -, hFS, -, hdeg, hreach, hcut⟩ :=
    grow (Fintype.card V) (Fintype.card_pos_iff.mpr ⟨r⟩) le_rfl
  obtain rfl : U = univ := card_eq_iff_eq_univ U |>.mp hU
  refine ⟨F, hFS, D.isArborescence_iff_reaches.mpr ⟨fun v => ?_, fun v => hreach v (mem_univ v)⟩,
    hcut⟩
  rw [hdeg v]
  by_cases h : v = r <;> simp [h]

/-- Theorem 2.1 of the source (Edmonds): states are described by indegrees and cuts. -/
theorem mem_rootedFamily_iff {k : ℕ} {r : V} {S : Finset A} :
    S ∈ D.rootedFamily k r ↔ (∀ v, D.indegree S v = if v = r then 0 else k) ∧
      ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ D.cut S X := by
  refine ⟨fun h => ⟨D.rooted_indegree h, fun X hX hr => D.rooted_cut h hX hr⟩, ?_⟩
  induction k generalizing S with
  | zero =>
    rintro ⟨hdeg, -⟩
    have : S = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha => ?_
      have h := hdeg (D.head a)
      rw [ite_self, indegree, card_eq_zero] at h
      have : a ∈ S.filter fun b => D.head b = D.head a := mem_filter.mpr ⟨ha, rfl⟩
      simp [h] at this
    subst this
    exact ⟨fun i => i.elim0, fun i => i.elim0, rfl, fun i => i.elim0⟩
  | succ k ih =>
    rintro ⟨hdeg, hcut⟩
    obtain ⟨F, hFS, hF, hcut'⟩ := D.exists_arborescence_cut hcut
    have hdeg' : ∀ v, D.indegree (S \ F) v = if v = r then 0 else k := by
      intro v
      have h1 := hdeg v
      have h2 := hF.2 v
      unfold indegree at h1 h2 ⊢
      have h3 : (S \ F).filter (fun a => D.head a = v) =
          S.filter (fun a => D.head a = v) \ F.filter (fun a => D.head a = v) := by
        ext a; simp only [mem_filter, mem_sdiff]; tauto
      rw [h3, card_sdiff_of_subset (filter_subset_filter _ hFS), h1, h2]
      split_ifs <;> simp
    obtain ⟨P, hd, hu, hP⟩ := ih ⟨hdeg', hcut'⟩
    · have hdF : ∀ i, Disjoint F (P i) := fun i => by
        have : P i ⊆ S \ F := hu ▸ subset_biUnion_of_mem P (mem_univ i)
        exact disjoint_sdiff.mono_right this
      refine ⟨Fin.cons F P, ?_, ?_, ?_⟩
      · refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_
        · exact fun h => absurd rfl h
        · exact fun _ => by simpa using hdF j
        · exact fun _ => by simpa using (hdF i).symm
        · exact fun h => by simpa using hd i j fun e => h (by rw [e])
      · have : S = F ∪ (S \ F) := (union_sdiff_of_subset hFS).symm
        rw [this, ← hu]
        ext a
        simp [Fin.exists_fin_succ]
      · exact Fin.cases hF fun i => by simpa using hP i

end Multidigraph

end ArborescencePacking
