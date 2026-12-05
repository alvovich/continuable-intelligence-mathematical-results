import ArborescencePacking.Simultaneous
import ArborescencePacking.Gluing

/-!
# The distance is below twice the difference, for every `k`

For every `k ≥ 1` the exchange distance is at most `2 |S \ T| - ⌈|S \ T| / k⌉`.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

namespace Multidigraph

variable {V A : Type*} [DecidableEq V] [DecidableEq A] {D : Multidigraph V A} {k : ℕ} {r : V}
  {S T : Finset A}

section Finite

variable [Finite V]

theorem cutCond_of_mem (hS : S ∈ D.rootedFamily k r) : D.CutCond k r S :=
  (D.mem_rootedFamily_iff.mp hS).2

/-- Lemma 3.3 of the source. -/
theorem swap_mem_k (hS : S ∈ D.rootedFamily k r) {a f : A} (ha : a ∈ S) (hf : f ∉ S)
    (hh : D.head f = D.head a)
    (hZ : ∀ Z, D.TightK k r S Z → D.Inside f Z → D.tail a ∈ Z) :
    insert f (S.erase a) ∈ D.rootedFamily k r := by
  have heq : insert f (S.erase a) = (S \ {a}) ∪ {f} := by
    ext x; simp only [mem_insert, mem_erase, mem_union, mem_sdiff, mem_singleton]; tauto
  rw [heq]
  refine exchange_mem hS (singleton_subset_iff.mpr ha) (disjoint_singleton_right.mpr hf) ?_ ?_
  · intro v
    simp only [indegree, filter_singleton, hh]
    split_ifs <;> rfl
  · intro Z hr hk
    have hf1 : D.inner {f} Z = if D.Inside f Z then 1 else 0 := by
      simp only [inner, filter_singleton]
      split_ifs <;> rfl
    have ha1 : D.inner {a} Z = if D.Inside a Z then 1 else 0 := by
      simp only [inner, filter_singleton]
      split_ifs <;> rfl
    rw [hf1, ha1]
    by_cases hfZ : D.Inside f Z
    · by_cases haZ : D.Inside a Z
      · rw [if_pos hfZ, if_pos haZ]
        omega
      · rw [if_pos hfZ, if_neg haZ]
        by_contra hlt
        exact haZ ⟨hZ Z ⟨hr, by omega⟩ hfZ, hh ▸ hfZ.2⟩
    · rw [if_neg hfZ]
      omega

/-- The minimal tight set of an arc whose single exchange is impossible. -/
theorem exists_minTightK (hS : S ∈ D.rootedFamily k r) {a f : A} (ha : a ∈ S) (hf : f ∉ S)
    (hh : D.head f = D.head a) (hno : insert f (S.erase a) ∉ D.rootedFamily k r) :
    ∃ X, D.TightK k r S X ∧ D.Inside f X ∧ (∀ Z, D.TightK k r S Z → D.Inside f Z → X ⊆ Z) ∧
      D.tail a ∉ X := by
  classical
  have := Fintype.ofFinite V
  have hex : ∃ Z, D.TightK k r S Z ∧ D.Inside f Z ∧ D.tail a ∉ Z := by
    by_contra hcon
    push Not at hcon
    exact hno (swap_mem_k hS ha hf hh hcon)
  obtain ⟨Z₀, hZ₀, hfZ₀, haZ₀⟩ := hex
  obtain ⟨X, hX, hmin⟩ := exists_min_image
    ((univ : Finset (Finset V)).filter fun Z => D.TightK k r S Z ∧ D.Inside f Z) card
    ⟨Z₀, mem_filter.mpr ⟨mem_univ _, hZ₀, hfZ₀⟩⟩
  obtain ⟨hXt, hXf⟩ := (mem_filter.mp hX).2
  have hsub : ∀ Z, D.TightK k r S Z → D.Inside f Z → X ⊆ Z := by
    intro Z hZ hfZ
    have hu := hXt.uncross (cutCond_of_mem hS) hZ hXf.2 hfZ.2
    have hle := hmin (X ∩ Z) (mem_filter.mpr ⟨mem_univ _, hu.1,
      mem_inter.mpr ⟨hXf.1, hfZ.1⟩, mem_inter.mpr ⟨hXf.2, hfZ.2⟩⟩)
    have := eq_of_subset_of_card_le inter_subset_left hle
    exact this ▸ inter_subset_right
  exact ⟨X, hXt, hXf, hsub, fun h => haZ₀ (hsub Z₀ hZ₀ hfZ₀ h)⟩

end Finite

/-- The two sets of arcs that differ are paired by their heads. -/
theorem exists_pairing_k (hS : S ∈ D.rootedFamily k r) (hT : T ∈ D.rootedFamily k r) :
    ∃ φ : {a // a ∈ S \ T} ≃ {a // a ∈ T \ S}, ∀ a, D.head (φ a).1 = D.head a.1 := by
  have hcard : ∀ v, Fintype.card {a : {a // a ∈ S \ T} // D.head a.1 = v} =
      Fintype.card {a : {a // a ∈ T \ S} // D.head a.1 = v} := by
    intro v
    have key : ∀ P Q : Finset A, Fintype.card {a : {a // a ∈ P \ Q} // D.head a.1 = v} =
        ((P.filter fun a => D.head a = v) \ (Q.filter fun a => D.head a = v)).card := by
      intro P Q
      rw [Fintype.card_subtype, ← card_map (Function.Embedding.subtype _)]
      congr 1
      ext a
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
        Subtype.exists, mem_sdiff]
      constructor
      · rintro ⟨b, hb, hv, rfl⟩
        tauto
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨a, ⟨h1, fun h => h3 ⟨h, h2⟩⟩, h2, rfl⟩
    rw [key, key]
    refine card_sdiff_comm ?_
    exact (D.rooted_indegree hS v).trans (D.rooted_indegree hT v).symm
  let E := fun v => Fintype.equivOfCardEq (hcard v)
  exact ⟨Equiv.ofFiberEquiv E, fun a => Equiv.ofFiberEquiv_map E a⟩

/-- Lemma 3.6 of the source: the cut of `T` at a tight set entered by a removed arc. -/
theorem exists_entering (hT : D.CutCond k r T) (φ : {a // a ∈ S \ T} ≃ {a // a ∈ T \ S})
    (j : {a // a ∈ S \ T}) {Z : Finset V} (hZ : D.TightK k r S Z) (hj : D.Enters j.1 Z)
    (hfj : D.tail (φ j).1 ∈ Z) : ∃ l, D.Enters (φ l).1 Z ∧ ¬ D.Enters l.1 Z := by
  by_contra hcon
  push Not at hcon
  let I : Finset {a // a ∈ S \ T} := univ.filter fun i => D.Enters i.1 Z
  have h1 : ((T.filter fun a => D.Enters a Z) \ (S.filter fun a => D.Enters a Z)) ⊆
      (I.erase j).image fun i => (φ i).1 := by
    intro a ha
    simp only [mem_sdiff, mem_filter, not_and] at ha
    have haTS : a ∈ T \ S := mem_sdiff.mpr ⟨ha.1.1, fun h => ha.2 h ha.1.2⟩
    have hfa : (φ (φ.symm ⟨a, haTS⟩)).1 = a := by rw [Equiv.apply_symm_apply]
    refine mem_image.mpr ⟨φ.symm ⟨a, haTS⟩, mem_erase.mpr ⟨?_, ?_⟩, hfa⟩
    · intro he
      rw [he] at hfa
      exact ha.1.2.1 (hfa ▸ hfj)
    · exact mem_filter.mpr ⟨mem_univ _, hcon _ (by rw [hfa]; exact ha.1.2)⟩
  have h2 : I.image Subtype.val ⊆
      (S.filter fun a => D.Enters a Z) \ (T.filter fun a => D.Enters a Z) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    have hi2 := (mem_filter.mp hi).2
    have := mem_sdiff.mp i.2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨this.1, hi2⟩, fun h => this.2 (mem_filter.mp h).1⟩
  have h3 := (card_le_card h1).trans card_image_le
  have h4 := card_le_card h2
  rw [card_image_of_injective _ Subtype.val_injective] at h4
  have h5 : (I.erase j).card < I.card :=
    card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ j, hj⟩)
  have h6 := card_inter_add_card_sdiff (S.filter fun a => D.Enters a Z)
    (T.filter fun a => D.Enters a Z)
  have h7 := card_inter_add_card_sdiff (T.filter fun a => D.Enters a Z)
    (S.filter fun a => D.Enters a Z)
  rw [inter_comm] at h7
  have h8 := hZ.2
  have h9 := hT Z ⟨_, hj.2⟩ hZ.1
  unfold cut at h8 h9
  omega

section Cycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e f : ι → A} {X : ι → Finset V} {σ : ι → ι}

omit [DecidableEq A] in
/-- The union of all minimal tight sets of a cycle but one. -/
theorem MinTightK.others (h : MinTightK D k r S e f X) (hS : D.CutCond k r S)
    (hin : ∀ x, D.Inside (e (σ x)) (X x))
    (hc : ∀ K : Finset ι, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ) (i : ι) :
    D.TightK k r S ((univ.erase i).biUnion X) ∧
      ∀ a ∈ S, D.Inside a ((univ.erase i).biUnion X) → ∃ j ≠ i, D.Inside a (X j) := by
  classical
  have hne : ∀ x, σ x ≠ x := fun x hx => h.out x (by have := (hin x).1; rwa [hx] at this)
  let 𝒞 : Finset (Finset ι) := univ.filter fun K => σ i ∈ K ∧ i ∉ K ∧
    D.TightK k r S (K.biUnion X) ∧ ∀ a ∈ S, D.Inside a (K.biUnion X) → ∃ j ∈ K, D.Inside a (X j)
  have h𝒞 : 𝒞.Nonempty := by
    refine ⟨{σ i}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, ?_, ?_, ?_⟩⟩
    · exact fun hm => hne i (mem_singleton.mp hm).symm
    · rw [singleton_biUnion]
      exact h.tight _
    · rw [singleton_biUnion]
      exact fun a _ ha => ⟨_, mem_singleton_self _, ha⟩
  obtain ⟨K, hK, hmax⟩ := exists_max_image 𝒞 card h𝒞
  obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.mp hK).2
  have hcl : ∀ x ∈ K, σ x ≠ i → σ x ∈ K := by
    intro x hx hxi
    by_contra hn
    have hv : D.head (e (σ x)) ∈ K.biUnion X := mem_biUnion.mpr ⟨x, hx, (hin x).2⟩
    have hu := (h.tight (σ x)).uncross hS h3 (h.headMem _) hv
    have hmem : insert (σ x) K ∈ 𝒞 := by
      refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem h1, ?_, ?_, ?_⟩
      · intro hm
        rcases mem_insert.mp hm with hm | hm
        · exact hxi hm.symm
        · exact h2 hm
      · rw [biUnion_insert]
        exact hu.2.1
      · rw [biUnion_insert]
        intro a ha hin'
        rcases hu.2.2 a ha hin' with h5 | h5
        · exact ⟨_, mem_insert_self _ _, h5⟩
        · obtain ⟨j, hj, hja⟩ := h4 a ha h5
          exact ⟨j, mem_insert_of_mem hj, hja⟩
    have := hmax _ hmem
    rw [card_insert_of_notMem hn] at this
    omega
  have huniv : insert i K = univ := by
    refine hc _ (insert_nonempty _ _) fun x hx => ?_
    by_cases hxi : σ x = i
    · rw [hxi]
      exact mem_insert_self _ _
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert_of_mem h1
      · exact mem_insert_of_mem (hcl x hx hxi)
  have hKe : univ.erase i = K := by rw [← huniv, erase_insert h2]
  rw [hKe]
  refine ⟨h3, fun a ha hin' => ?_⟩
  obtain ⟨j, hj, hja⟩ := h4 a ha hin'
  exact ⟨j, fun e => h2 (e ▸ hj), hja⟩

omit [DecidableEq A] in
/-- The arc that leads out of a minimal tight set of a cycle has its tail there only. -/
theorem MinTightK.tail_notMem (h : MinTightK D k r S e f X) (hS : D.CutCond k r S)
    (hσ : Function.Injective σ) (hin : ∀ x, D.Inside (e (σ x)) (X x))
    (huniq : ∀ x j, D.Inside (e j) (X x) → j = σ x)
    (hc : ∀ K : Finset ι, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ) (i : ι) :
    D.Enters (e (σ i)) ((univ.erase i).biUnion X) := by
  have hne : σ i ≠ i := fun hx => h.out i (by have := (hin i).1; rwa [hx] at this)
  have hh : D.head (e (σ i)) ∈ (univ.erase i).biUnion X :=
    mem_biUnion.mpr ⟨σ i, mem_erase.mpr ⟨hne, mem_univ _⟩, h.headMem _⟩
  refine ⟨fun ht => ?_, hh⟩
  obtain ⟨j, hj, hja⟩ := (h.others hS hin hc i).2 _ (h.mem _) ⟨ht, hh⟩
  exact hj (hσ (huniq j _ hja)).symm

omit [DecidableEq A] [DecidableEq ι] in
/-- Lemma 4.1 of the source: a cycle without chords has at most `k` vertices. -/
theorem MinTightK.card_le (h : MinTightK D k r S e f X) (hS : D.CutCond k r S) [Nonempty ι]
    (hσ : Function.Injective σ) (hin : ∀ x, D.Inside (e (σ x)) (X x))
    (huniq : ∀ x j, D.Inside (e j) (X x) → j = σ x)
    (hc : ∀ K : Finset ι, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ) :
    Fintype.card ι ≤ k := by
  classical
  have hZ : ∀ i, univ.biUnion X = X i ∪ (univ.erase i).biUnion X := fun i => by
    rw [← biUnion_insert, insert_erase (mem_univ i)]
  have hent := h.tail_notMem hS hσ hin huniq hc
  have tZ : D.TightK k r S (univ.biUnion X) := by
    have i : ι := Classical.arbitrary ι
    rw [hZ i]
    exact ((h.tight i).uncross hS (h.others hS hin hc i).1 (hin i).2 (hent i).2).2.1
  have hy : ∀ i, ∃ y ∈ S, D.Enters y (univ.biUnion X) ∧
      D.head y ∉ (univ.erase i).biUnion X := by
    intro i
    by_contra hcon
    push Not at hcon
    have hsub : (univ.erase i).biUnion X ⊆ univ.biUnion X := by
      rw [hZ i]
      exact subset_union_right
    have hss : (S.filter fun a => D.Enters a (univ.biUnion X)) ⊂
        S.filter fun a => D.Enters a ((univ.erase i).biUnion X) := by
      refine (ssubset_iff_of_subset fun y hy => ?_).mpr
        ⟨e (σ i), mem_filter.mpr ⟨h.mem _, hent i⟩, fun hm => ?_⟩
      · obtain ⟨h1, h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨h1, fun ht => h2.1 (hsub ht), hcon y h1 h2⟩
      · exact (mem_filter.mp hm).2.1 (mem_biUnion.mpr ⟨i, mem_univ _, (hin i).1⟩)
    have h1 := card_lt_card hss
    have h2 := tZ.2
    have h3 := (h.others hS hin hc i).1.2
    unfold cut at h2 h3
    omega
  choose y hyS hyZ hyn using hy
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    obtain ⟨l, -, hl⟩ := mem_biUnion.mp (hyZ i).2
    have h1 : l = i := by
      by_contra hli
      exact hyn i (mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨hli, mem_univ _⟩, hl⟩)
    have h2 : l = j := by
      by_contra hlj
      exact hyn j (mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨hlj, mem_univ _⟩, hij ▸ hl⟩)
    exact hne (h1.symm.trans h2)
  rw [← card_univ, ← card_image_of_injective _ hinj, ← tZ.2]
  refine card_le_card fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨hyS i, hyZ i⟩

omit [DecidableEq ι] in
/-- Lemma 3.12 of the source: an arc at the head of `e i` inside `X i` and another set. -/
theorem MinTightK.exists_common (h : MinTightK D k r S e f X) (hS : S ∈ D.rootedFamily k r)
    [Finite V] (hσ : Function.Injective σ) (hin : ∀ x, D.Inside (e (σ x)) (X x))
    (huniq : ∀ x j, D.Inside (e j) (X x) → j = σ x)
    (hc : ∀ K : Finset ι, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ) (i : ι)
    (hhd : D.head (e (σ i)) ≠ D.head (e i)) :
    ∃ c ∈ S, D.head c = D.head (e i) ∧ D.Inside c (X i) ∧ ∃ l ≠ i, D.Inside c (X l) := by
  classical
  have hcut := cutCond_of_mem hS
  obtain ⟨tY, hY⟩ := h.others hcut hin hc i
  have hent := h.tail_notMem hcut hσ hin huniq hc i
  obtain ⟨j, rfl⟩ : ∃ j, σ j = i := (Finite.injective_iff_surjective.mp hσ) i
  have hjne : j ≠ σ j := fun hx => h.out j (by have := (hin j).1; rwa [← hx] at this)
  have hvY : D.head (e (σ j)) ∈ (univ.erase (σ j)).biUnion X :=
    mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hjne, mem_univ _⟩, (hin j).2⟩
  have tW := ((h.tight (σ j)).uncross hcut tY (h.headMem _) hvY).1
  have hne : D.head (e (σ j)) ≠ r := fun he => (h.tight (σ j)).1 (he ▸ h.headMem (σ j))
  have hdeg := D.rooted_indegree hS (D.head (e (σ j)))
  rw [if_neg hne] at hdeg
  have hex : ∃ c ∈ S, D.head c = D.head (e (σ j)) ∧
      ¬ D.Enters c (X (σ j) ∩ (univ.erase (σ j)).biUnion X) := by
    by_contra hcon
    push Not at hcon
    have hss : (S.filter fun a => D.head a = D.head (e (σ j))) ⊂
        S.filter fun a => D.Enters a (X (σ j) ∩ (univ.erase (σ j)).biUnion X) := by
      refine (ssubset_iff_of_subset fun y hy => ?_).mpr ⟨e (σ (σ j)), mem_filter.mpr
        ⟨h.mem _, fun hm => hent.1 (mem_inter.mp hm).2, mem_inter.mpr ⟨(hin _).2, hent.2⟩⟩,
        fun hm => hhd (mem_filter.mp hm).2⟩
      obtain ⟨h1, h2⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h1, hcon y h1 h2⟩
    have h1 := card_lt_card hss
    have h2 := tW.2
    unfold cut at h2
    unfold indegree at hdeg
    omega
  obtain ⟨c, hcS, hch, hce⟩ := hex
  have hhW : D.head c ∈ X (σ j) ∩ (univ.erase (σ j)).biUnion X := by
    rw [hch]
    exact mem_inter.mpr ⟨h.headMem _, hvY⟩
  have hin' := inside_of_not_enters hhW hce
  exact ⟨c, hcS, hch, ⟨(mem_inter.mp hin'.1).1, (mem_inter.mp hin'.2).1⟩,
    hY c hcS ⟨(mem_inter.mp hin'.1).2, (mem_inter.mp hin'.2).2⟩⟩

end Cycle

/-- One exchange lowers the difference, or the pair splits through a state between, or the
difference is at most `k` and the pair splits after one exchange. -/
theorem drop_k [Finite V] (hS : S ∈ D.rootedFamily k r) (hT : T ∈ D.rootedFamily k r)
    (hne : (S \ T).Nonempty) :
    (∃ U ∈ D.rootedFamily k r, Exchange S U ∧ (U \ T).card + 1 = (S \ T).card) ∨
    (∃ U ∈ D.rootedFamily k r, 1 ≤ (S \ U).card ∧ 1 ≤ (U \ T).card ∧
      (S \ U).card + (U \ T).card = (S \ T).card) ∨
    ((S \ T).card ≤ k ∧ ∃ U₁ ∈ D.rootedFamily k r, ∃ U ∈ D.rootedFamily k r, Exchange S U₁ ∧
      1 ≤ (U₁ \ U).card ∧ 1 ≤ (U \ T).card ∧ (U₁ \ U).card + (U \ T).card = (S \ T).card) := by
  by_cases hex : ∃ a ∈ S \ T, ∃ f ∈ T \ S, insert f (S.erase a) ∈ D.rootedFamily k r
  · left
    obtain ⟨a, ha, f, hf, hm⟩ := hex
    rw [mem_sdiff] at ha hf
    refine ⟨_, hm, exchange_iff_erase_insert.mpr ⟨a, ha.1, f, hf.2, rfl⟩, ?_⟩
    have : insert f (S.erase a) \ T = (S \ T).erase a := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | h, hx⟩
        · exact absurd hf.1 hx
        · exact ⟨h.1, h.2, hx⟩
      · exact fun h => ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩
    rw [this]
    exact card_erase_add_one (mem_sdiff.mpr ha)
  right
  push Not at hex
  have hcut := cutCond_of_mem hS
  obtain ⟨φ, hφ⟩ := exists_pairing_k hS hT
  let e : {a // a ∈ S \ T} → A := fun i => i.1
  let f : {a // a ∈ S \ T} → A := fun i => (φ i).1
  have heinj : Function.Injective e := Subtype.val_injective
  have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  have heS : ∀ i, e i ∈ S := fun i => (mem_sdiff.mp i.2).1
  have heT : ∀ i, e i ∉ T := fun i => (mem_sdiff.mp i.2).2
  have hfS : ∀ i, f i ∉ S := fun i => (mem_sdiff.mp (φ i).2).2
  have hfT : ∀ i, f i ∈ T := fun i => (mem_sdiff.mp (φ i).2).1
  have hhead : ∀ i, D.head (f i) = D.head (e i) := hφ
  have hmin := fun i => exists_minTightK hS (heS i) (hfS i) (hhead i) (hex _ i.2 _ (φ i).2)
  choose X hX using hmin
  have hM : MinTightK D k r S e f X := ⟨heS, fun i => (hhead i).symm, fun i => (hX i).1,
    fun i => (hX i).2.1, fun i => (hX i).2.2.1, fun i => (hX i).2.2.2⟩
  have hout : ∀ i, ∃ j, D.Inside (e j) (X i) := by
    intro i
    obtain ⟨l, hl1, hl2⟩ := exists_entering (cutCond_of_mem hT) φ i (hM.tight i)
      ⟨hM.out i, hM.headMem i⟩ (hM.inside i).1
    have h2 : D.head (e l) ∈ X i := by
      rw [← hhead l]
      exact hl1.2
    exact ⟨l, inside_of_not_enters h2 hl2⟩
  have hcard : Fintype.card {a // a ∈ S \ T} = (S \ T).card := Fintype.card_coe _
  have : Nonempty {a // a ∈ S \ T} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨J, σ, hJ, hJσ, hσ, hin, huniq, hmin⟩ := exists_minimal_cycle hout
  by_cases hJu : J = univ
  · subst hJu
    right
    replace hσ : Function.Injective σ := fun x y hxy => hσ (by simp) (by simp) hxy
    replace hin : ∀ x, D.Inside (e (σ x)) (X x) := fun x => hin x (mem_univ x)
    replace huniq : ∀ x j, D.Inside (e j) (X x) → j = σ x :=
      fun x j => huniq x (mem_univ x) j (mem_univ j)
    replace hmin : ∀ K : Finset {a // a ∈ S \ T}, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ :=
      fun K => hmin K (subset_univ K)
    refine ⟨hcard ▸ hM.card_le hcut hσ hin huniq hmin, ?_⟩
    obtain ⟨i⟩ := this
    have hhd : D.head (e (σ i)) ≠ D.head (e i) := by
      intro heq
      refine hex _ (σ i).2 _ (φ i).2 (swap_mem_k hS (heS (σ i)) (hfS i)
        ((hhead i).trans heq.symm) ?_)
      exact fun Z hZ hZi => hM.min i Z hZ hZi (hin i).1
    obtain ⟨c, hcS, hch, hci, l, hli, hcl⟩ := hM.exists_common hS hσ hin huniq hmin i hhd
    have hswap := swap_mem_k hS hcS (hfS i) ((hhead i).trans hch.symm)
      fun Z hZ hZi => hM.min i Z hZ hZi hci.1
    have hcT : c ∈ T := by
      by_contra hcT
      exact hex c (mem_sdiff.mpr ⟨hcS, hcT⟩) _ (φ i).2 hswap
    have hce : ∀ x, c ≠ e x := fun x hx => heT x (hx ▸ hcT)
    obtain ⟨K, hiK, hlK, hiσ, hK, hlσ⟩ := exists_path hσ hmin hli
    have hU := hM.path_mem hS heinj hfinj hfS hiK hiσ hK hlσ hσ hin huniq hcS hce hch hcl
    refine ⟨_, hswap, _, hU, exchange_iff_erase_insert.mpr ⟨c, hcS, _, hfS i, rfl⟩, ?_⟩
    have hKS : K.image e ⊆ S \ T := fun a ha => by
      obtain ⟨x, -, rfl⟩ := mem_image.mp ha
      exact x.2
    have d1 : insert (f i) (S.erase c) \
        ((S \ insert c (K.image e)) ∪ (insert i K).image f) = K.image e := by
      ext a
      simp only [mem_sdiff, mem_insert, mem_erase, mem_union, not_or, not_and, not_not]
      constructor
      · rintro ⟨h1 | ⟨h1, h2⟩, h3, h4⟩
        · exact absurd (mem_image.mpr ⟨i, mem_insert_self _ _, h1.symm⟩) h4
        · exact h3 h2 h1
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        refine ⟨Or.inr ⟨(hce x).symm, heS x⟩, fun _ _ => ha, fun hm => ?_⟩
        obtain ⟨y, -, hy⟩ := mem_image.mp hm
        exact hfS y (hy ▸ heS x)
    have d2 : ((S \ insert c (K.image e)) ∪ (insert i K).image f) \ T =
        (S \ T) \ K.image e := by
      ext a
      simp only [mem_sdiff, mem_insert, mem_union, not_or]
      constructor
      · rintro ⟨⟨h1, -, h2⟩ | h1, h3⟩
        · exact ⟨⟨h1, h3⟩, h2⟩
        · obtain ⟨y, -, hy⟩ := mem_image.mp h1
          exact absurd (hy ▸ hfT y) h3
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨Or.inl ⟨h1, fun hac => h3 (hac ▸ hcT), h2⟩, h3⟩
    have hKc : K.card < (S \ T).card := by
      rw [← hcard, ← card_univ]
      exact card_lt_card ((ssubset_iff_of_subset (subset_univ K)).mpr ⟨i, mem_univ i, hiK⟩)
    have hKp : 1 ≤ K.card := card_pos.mpr ⟨_, hiσ⟩
    have h6 := card_sdiff_add_card_eq_card hKS
    rw [d1, d2]
    rw [card_image_of_injective _ heinj] at h6 ⊢
    omega
  · left
    have hU := hM.cycle_mem hS heinj hfinj hfS hJσ hσ hin huniq
    have hJS : J.image e ⊆ S \ T := fun a ha => by
      obtain ⟨x, -, rfl⟩ := mem_image.mp ha
      exact x.2
    have d1 : S \ ((S \ J.image e) ∪ J.image f) = J.image e := by
      ext a
      simp only [mem_sdiff, mem_union, not_or, not_and, not_not]
      constructor
      · exact fun h => h.2.1 h.1
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        refine ⟨heS x, fun _ => ha, fun hm => ?_⟩
        obtain ⟨y, -, hy⟩ := mem_image.mp hm
        exact hfS y (hy ▸ heS x)
    have d2 : ((S \ J.image e) ∪ J.image f) \ T = (S \ T) \ J.image e := by
      ext a
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
        · exact ⟨⟨h1, h3⟩, h2⟩
        · obtain ⟨y, -, hy⟩ := mem_image.mp h1
          exact absurd (hy ▸ hfT y) h3
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨Or.inl ⟨h1, h2⟩, h3⟩
    refine ⟨_, hU, ?_⟩
    have hJc : J.card < (S \ T).card := by
      rw [← hcard, ← card_univ]
      exact card_lt_card (ssubset_univ_iff.mpr hJu)
    have hJp : 1 ≤ J.card := card_pos.mpr hJ
    have h6 := card_sdiff_add_card_eq_card hJS
    rw [d1, d2]
    rw [card_image_of_injective _ heinj] at h6 ⊢
    omega

end Multidigraph

/-- The bound in additive form: `l + n ≤ 2 p` for some `n` with `p ≤ k n`. -/
theorem exists_sequence_k {V A : Type*} [Finite V] [DecidableEq V] [DecidableEq A]
    (D : Multidigraph V A) (r : V) {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : ∀ S ∈ D.rootedFamily k r,
      ∀ T ∈ D.rootedFamily k r, (S \ T).card = p →
        ∃ l n, l + n ≤ 2 * p ∧ p ≤ k * n ∧ HasSequence (D.rootedFamily k r) S T l := by
  have := Fintype.ofFinite V
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro S hS T hT hp
    rcases (S \ T).eq_empty_or_nonempty with h0 | hne
    · have hsub : S ⊆ T := sdiff_eq_empty_iff_subset.mp h0
      have hcard := (D.rooted_card hT).trans (D.rooted_card hS).symm
      refine ⟨0, 0, by omega, ?_, hasSequence_zero.mpr ⟨hS, eq_of_subset_of_card_le hsub hcard.le⟩⟩
      rw [← hp, h0, card_empty, mul_zero]
    · rcases D.drop_k hS hT hne with ⟨U, hU, hSU, hc⟩ | ⟨U, hU, h1, h2, hc⟩ |
        ⟨hpk, U₁, hU₁, U, hU, hSU, h1, h2, hc⟩
      · obtain ⟨l, n, hl, hn, hseq⟩ := ih (U \ T).card (by omega) U hU T hT rfl
        refine ⟨l + 1, n + 1, by omega, ?_, hasSequence_succ.mpr ⟨hS, U, hSU, hseq⟩⟩
        rw [mul_add, mul_one]
        omega
      · obtain ⟨l, n, hl, hn, hseq⟩ := ih (S \ U).card (by omega) S hS U hU rfl
        obtain ⟨l', n', hl', hn', hseq'⟩ := ih (U \ T).card (by omega) U hU T hT rfl
        refine ⟨l + l', n + n', by omega, ?_, hseq.trans hseq'⟩
        rw [mul_add]
        omega
      · obtain ⟨l, n, hl, hn, hseq⟩ := ih (U₁ \ U).card (by omega) U₁ hU₁ U hU rfl
        obtain ⟨l', n', hl', hn', hseq'⟩ := ih (U \ T).card (by omega) U hU T hT rfl
        have hn0 : n ≠ 0 := by rintro rfl; omega
        have hn0' : n' ≠ 0 := by rintro rfl; omega
        exact ⟨l + l' + 1, 1, by omega, by omega,
          hasSequence_succ.mpr ⟨hS, U₁, hSU, hseq.trans hseq'⟩⟩

/-- The uniform bound `2 p - ⌈p / k⌉` for every `k ≥ 1` and every `p`. -/
theorem within_k {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : Within k p (2 * p - (p + k - 1) / k) := by
  intro V A _ _ _ _ D r S hS T hT hp
  obtain ⟨l, n, hl, hn, hseq⟩ := exists_sequence_k D r hk p S hS T hT hp
  refine ⟨l, ?_, hseq⟩
  have h1 : (p + k - 1) / k ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    omega
  omega

end ArborescencePacking
