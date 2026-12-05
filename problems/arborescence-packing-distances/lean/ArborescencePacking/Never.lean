import ArborescencePacking.TwoCycle

/-!
# The distance is at most three halves of the difference, for two arborescences

Either one exchange lowers `|S \ T|` by one, or three exchanges lower it by two. Hence
`dist S T ≤ 3 |S \ T| / 2` for `k = 2`, and four exchanges suffice for `|S \ T| = 3`.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

namespace Multidigraph

variable {V A : Type*} [DecidableEq V] [DecidableEq A] [Finite V] {D : Multidigraph V A} {r : V}
  {S T : Finset A}

theorem cutTwo_of_mem (hS : S ∈ D.rootedFamily 2 r) : D.CutTwo r S :=
  (D.mem_rootedFamily_iff.mp hS).2

/-- Lemma 3.3 of the source. -/
theorem swap_mem (hS : S ∈ D.rootedFamily 2 r) {a f : A} (ha : a ∈ S) (hf : f ∉ S)
    (hh : D.head f = D.head a)
    (hZ : ∀ Z, D.Tight r S Z → D.Inside f Z → D.tail a ∈ Z) :
    insert f (S.erase a) ∈ D.rootedFamily 2 r := by
  obtain ⟨hdeg, hcut⟩ := D.mem_rootedFamily_iff.mp hS
  refine D.mem_rootedFamily_iff.mpr ⟨fun v => (D.indegree_swap ha hf hh v).trans (hdeg v), ?_⟩
  intro Z hne hr
  have h1 := D.cut_swap ha hf Z
  have h2 := hcut Z hne hr
  by_contra hlt
  by_cases hea : D.Enters a Z
  · by_cases hef : D.Enters f Z
    · rw [if_pos hea, if_pos hef] at h1
      omega
    · rw [if_pos hea, if_neg hef] at h1
      have hhf : D.head f ∈ Z := hh ▸ hea.2
      have htf : D.tail f ∈ Z := by
        by_contra h
        exact hef ⟨h, hhf⟩
      exact hea.1 (hZ Z ⟨hr, by omega⟩ ⟨htf, hhf⟩)
  · rw [if_neg hea] at h1
    omega

/-- The minimal tight set of an arc whose single exchange is impossible. -/
theorem exists_minTight (hS : S ∈ D.rootedFamily 2 r) {a f : A} (ha : a ∈ S) (hf : f ∉ S)
    (hh : D.head f = D.head a) (hno : insert f (S.erase a) ∉ D.rootedFamily 2 r) :
    ∃ X, D.Tight r S X ∧ D.Inside f X ∧ (∀ Z, D.Tight r S Z → D.Inside f Z → X ⊆ Z) ∧
      D.tail a ∉ X := by
  classical
  have := Fintype.ofFinite V
  have hex : ∃ Z, D.Tight r S Z ∧ D.Inside f Z ∧ D.tail a ∉ Z := by
    by_contra hcon
    push Not at hcon
    exact hno (swap_mem hS ha hf hh hcon)
  obtain ⟨Z₀, hZ₀, hfZ₀, haZ₀⟩ := hex
  obtain ⟨X, hX, hmin⟩ := exists_min_image
    ((univ : Finset (Finset V)).filter fun Z => D.Tight r S Z ∧ D.Inside f Z) card
    ⟨Z₀, mem_filter.mpr ⟨mem_univ _, hZ₀, hfZ₀⟩⟩
  obtain ⟨hXt, hXf⟩ := (mem_filter.mp hX).2
  have hsub : ∀ Z, D.Tight r S Z → D.Inside f Z → X ⊆ Z := by
    intro Z hZ hfZ
    have hu := hXt.uncross (cutTwo_of_mem hS) hZ hXf.2 hfZ.2
    have hle := hmin (X ∩ Z) (mem_filter.mpr ⟨mem_univ _, hu.1,
      mem_inter.mpr ⟨hXf.1, hfZ.1⟩, mem_inter.mpr ⟨hXf.2, hfZ.2⟩⟩)
    have := eq_of_subset_of_card_le inter_subset_left hle
    exact this ▸ inter_subset_right
  exact ⟨X, hXt, hXf, hsub, fun h => haZ₀ (hsub Z₀ hZ₀ hfZ₀ h)⟩

/-- Two exchanges with different heads keep the state when every cut is kept. -/
theorem swap_two_mem (hS : S ∈ D.rootedFamily 2 r) {a b f g : A} (ha : a ∈ S) (hf : f ∉ S)
    (hb : b ∈ S) (hg : g ∉ S) (hba : b ≠ a) (hgf : g ≠ f)
    (hhf : D.head f = D.head a) (hhg : D.head g = D.head b)
    (hZ : ∀ Z, r ∉ Z → 2 ≤ D.cut S Z → D.Enters a Z → ¬ D.Enters f Z → D.cut S Z = 2 →
      (D.Enters b Z ↔ D.Enters g Z) → False)
    (hZ' : ∀ Z, r ∉ Z → 2 ≤ D.cut S Z → D.Enters b Z → ¬ D.Enters g Z → D.cut S Z = 2 →
      (D.Enters a Z ↔ D.Enters f Z) → False)
    (hZ₂ : ∀ Z, r ∉ Z → 2 ≤ D.cut S Z → D.Enters a Z → ¬ D.Enters f Z → D.Enters b Z →
      ¬ D.Enters g Z → D.cut S Z ≤ 3 → False) :
    insert g ((insert f (S.erase a)).erase b) ∈ D.rootedFamily 2 r := by
  obtain ⟨hdeg, hcut⟩ := D.mem_rootedFamily_iff.mp hS
  have hb' : b ∈ insert f (S.erase a) := mem_insert_of_mem (mem_erase.mpr ⟨hba, hb⟩)
  have hg' : g ∉ insert f (S.erase a) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hgf h
    · exact hg (mem_of_mem_erase h)
  refine D.mem_rootedFamily_iff.mpr ⟨fun v => ?_, ?_⟩
  · rw [D.indegree_swap hb' hg' hhg, D.indegree_swap ha hf hhf, hdeg]
  · intro Z hne hr
    have h1 := D.cut_swap ha hf Z
    have h2 := D.cut_swap hb' hg' Z
    have h3 := hcut Z hne hr
    by_contra hlt
    have k1 := hZ Z hr h3
    have k2 := hZ' Z hr h3
    have k3 := hZ₂ Z hr h3
    by_cases ea : D.Enters a Z <;> by_cases ef : D.Enters f Z <;> by_cases eb : D.Enters b Z <;>
      by_cases eg : D.Enters g Z <;> simp only [ea, ef, eb, eg, if_true, if_false] at h1 h2 <;>
      first
        | omega
        | exact k1 ea ef (by omega) (by simp [eb, eg])
        | exact k2 eb eg (by omega) (by simp [ea, ef])
        | exact k3 ea ef eb eg (by omega)

omit [DecidableEq V] [DecidableEq A] [Finite V] in
theorem inside_of_not_enters {a : A} {Z : Finset V} (hh : D.head a ∈ Z) (hn : ¬ D.Enters a Z) :
    D.Inside a Z :=
  ⟨by_contra fun h => hn ⟨h, hh⟩, hh⟩

/-- The data of a two-cycle of the auxiliary digraph. -/
structure TwoCycle (D : Multidigraph V A) (r : V) (S : Finset A) (e₁ f₁ e₂ f₂ : A)
    (X₁ X₂ : Finset V) : Prop where
  he₁ : e₁ ∈ S
  he₂ : e₂ ∈ S
  hf₁ : f₁ ∉ S
  hf₂ : f₂ ∉ S
  head₁ : D.head f₁ = D.head e₁
  head₂ : D.head f₂ = D.head e₂
  ne : D.head e₁ ≠ D.head e₂
  t₁ : D.Tight r S X₁
  t₂ : D.Tight r S X₂
  in₁ : D.Inside f₁ X₁
  in₂ : D.Inside f₂ X₂
  min₁ : ∀ Z, D.Tight r S Z → D.Inside f₁ Z → X₁ ⊆ Z
  min₂ : ∀ Z, D.Tight r S Z → D.Inside f₂ Z → X₂ ⊆ Z
  out₁ : D.tail e₁ ∉ X₁
  out₂ : D.tail e₂ ∉ X₂
  in₁₂ : D.Inside e₂ X₁
  in₂₁ : D.Inside e₁ X₂

variable {e₁ f₁ e₂ f₂ : A} {X₁ X₂ : Finset V}

omit [DecidableEq A] [Finite V] in
theorem TwoCycle.ne_f (h : TwoCycle D r S e₁ f₁ e₂ f₂ X₁ X₂) : f₂ ≠ f₁ := by
  intro hf
  exact h.ne (by rw [← h.head₁, ← h.head₂, hf])

omit [DecidableEq A] [Finite V] in
theorem TwoCycle.ne_e (h : TwoCycle D r S e₁ f₁ e₂ f₂ X₁ X₂) : e₂ ≠ e₁ := by
  intro he
  exact h.ne (by rw [he])

/-- A set entered by at most three arcs of `S` that contains `f` but not all of its minimal tight
set joins that tight set to a tight union. -/
theorem union_tight (hS : S ∈ D.rootedFamily 2 r) {f a : A} {X Z : Finset V}
    (hX : D.Tight r S X) (hfX : D.Inside f X) (hmin : ∀ Z, D.Tight r S Z → D.Inside f Z → X ⊆ Z)
    (hrZ : r ∉ Z) (hZ : D.cut S Z ≤ 3) (hfZ : D.Inside f Z) (haX : D.tail a ∈ X)
    (haZ : D.tail a ∉ Z) :
    D.Tight r S (Z ∪ X) ∧ ∀ a ∈ S, D.Inside a (Z ∪ X) → D.Inside a Z ∨ D.Inside a X := by
  refine hX.uncross_three (cutTwo_of_mem hS) hrZ hZ hfX.2 hfZ.2 fun ht => ?_
  have := hmin _ ht ⟨mem_inter.mpr ⟨hfZ.1, hfX.1⟩, mem_inter.mpr ⟨hfZ.2, hfX.2⟩⟩ haX
  exact haZ (mem_inter.mp this).1

/-- Both pairs of a two-cycle can be exchanged together. -/
theorem TwoCycle.both_mem (hS : S ∈ D.rootedFamily 2 r)
    (h : TwoCycle D r S e₁ f₁ e₂ f₂ X₁ X₂) :
    insert f₂ ((insert f₁ (S.erase e₁)).erase e₂) ∈ D.rootedFamily 2 r := by
  refine swap_two_mem hS h.he₁ h.hf₁ h.he₂ h.hf₂ h.ne_e h.ne_f h.head₁ h.head₂ ?_ ?_ ?_
  · intro Z hr _ ea ef hZ hiff
    have i1 : D.Inside f₁ Z := inside_of_not_enters (h.head₁ ▸ ea.2) ef
    have s1 := h.min₁ Z ⟨hr, hZ⟩ i1
    have hn : ¬ D.Enters f₂ Z := fun he => (hiff.mpr he).1 (s1 h.in₁₂.1)
    have i2 : D.Inside f₂ Z := inside_of_not_enters (h.head₂ ▸ s1 h.in₁₂.2) hn
    exact ea.1 (h.min₂ Z ⟨hr, hZ⟩ i2 h.in₂₁.1)
  · intro Z hr _ eb eg hZ hiff
    have i2 : D.Inside f₂ Z := inside_of_not_enters (h.head₂ ▸ eb.2) eg
    have s2 := h.min₂ Z ⟨hr, hZ⟩ i2
    have hn : ¬ D.Enters f₁ Z := fun he => (hiff.mpr he).1 (s2 h.in₂₁.1)
    have i1 : D.Inside f₁ Z := inside_of_not_enters (h.head₁ ▸ s2 h.in₂₁.2) hn
    exact eb.1 (h.min₁ Z ⟨hr, hZ⟩ i1 h.in₁₂.1)
  · intro Z hr _ ea ef eb eg hZ
    have i1 : D.Inside f₁ Z := inside_of_not_enters (h.head₁ ▸ ea.2) ef
    have i2 : D.Inside f₂ Z := inside_of_not_enters (h.head₂ ▸ eb.2) eg
    have u := union_tight hS h.t₁ h.in₁ h.min₁ hr hZ i1 h.in₁₂.1 eb.1
    have s2 := h.min₂ _ u.1 ⟨mem_union_left _ i2.1, mem_union_left _ i2.2⟩
    rcases mem_union.mp (s2 h.in₂₁.1) with h1 | h1
    · exact ea.1 h1
    · exact h.out₁ h1

/-- The second arc of `S` at the head of `e₁` lies inside both minimal tight sets. -/
theorem TwoCycle.exists_common (hS : S ∈ D.rootedFamily 2 r)
    (h : TwoCycle D r S e₁ f₁ e₂ f₂ X₁ X₂) :
    ∃ c ∈ S, c ≠ e₁ ∧ c ≠ e₂ ∧ D.head c = D.head e₁ ∧ D.tail c ∈ X₁ ∧ D.tail c ∈ X₂ := by
  have hv₁ : D.head e₁ ∈ X₁ := h.head₁ ▸ h.in₁.2
  have hv₂ : D.head e₂ ∈ X₂ := h.head₂ ▸ h.in₂.2
  have hdeg := D.rooted_indegree hS (D.head e₁)
  have hne : D.head e₁ ≠ r := fun he => h.t₁.1 (he ▸ hv₁)
  rw [if_neg hne, indegree] at hdeg
  obtain ⟨c, hc, hce⟩ := exists_mem_ne (by omega :
    1 < (S.filter fun a => D.head a = D.head e₁).card) e₁
  obtain ⟨hcS, hch⟩ := mem_filter.mp hc
  have hc₂ : c ≠ e₂ := by
    rintro rfl
    exact h.ne hch.symm
  have hW := (h.t₁.uncross (cutTwo_of_mem hS) h.t₂ hv₁ h.in₂₁.2).1
  have htc : D.tail c ∈ X₁ ∩ X₂ := by
    by_contra ht
    have hsub : ({c, e₁, e₂} : Finset A) ⊆ S.filter fun w => D.Enters w (X₁ ∩ X₂) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hcS, ht, by rw [hch]; exact mem_inter.mpr ⟨hv₁, h.in₂₁.2⟩⟩
      · exact mem_filter.mpr ⟨h.he₁, fun hm => h.out₁ (mem_inter.mp hm).1,
          mem_inter.mpr ⟨hv₁, h.in₂₁.2⟩⟩
      · exact mem_filter.mpr ⟨h.he₂, fun hm => h.out₂ (mem_inter.mp hm).2,
          mem_inter.mpr ⟨h.in₁₂.2, hv₂⟩⟩
    have hle := card_le_card hsub
    rw [card_eq_three.mpr ⟨c, e₁, e₂, hce, hc₂, h.ne_e.symm, rfl⟩] at hle
    have := hW.2
    unfold cut at this
    omega
  exact ⟨c, hcS, hce, hc₂, hch, (mem_inter.mp htc).1, (mem_inter.mp htc).2⟩

/-- The middle state of the three exchanges. -/
theorem TwoCycle.middle_mem (hS : S ∈ D.rootedFamily 2 r)
    (h : TwoCycle D r S e₁ f₁ e₂ f₂ X₁ X₂) {c : A} (hc : c ∈ S) (hc₂ : c ≠ e₂)
    (hch : D.head c = D.head e₁) (hc1 : D.tail c ∈ X₁) (hc2 : D.tail c ∈ X₂) :
    insert f₂ ((insert f₁ (S.erase c)).erase e₂) ∈ D.rootedFamily 2 r := by
  refine swap_two_mem hS hc h.hf₁ h.he₂ h.hf₂ hc₂.symm h.ne_f (h.head₁.trans hch.symm) h.head₂
    ?_ ?_ ?_
  · intro Z hr _ ea ef hZ _
    have i1 : D.Inside f₁ Z := inside_of_not_enters (by rw [h.head₁, ← hch]; exact ea.2) ef
    exact ea.1 (h.min₁ Z ⟨hr, hZ⟩ i1 hc1)
  · intro Z hr _ eb eg hZ hiff
    have i2 : D.Inside f₂ Z := inside_of_not_enters (h.head₂ ▸ eb.2) eg
    have s2 := h.min₂ Z ⟨hr, hZ⟩ i2
    have hn : ¬ D.Enters f₁ Z := fun he => (hiff.mpr he).1 (s2 hc2)
    have i1 : D.Inside f₁ Z := inside_of_not_enters (h.head₁ ▸ s2 h.in₂₁.2) hn
    exact eb.1 (h.min₁ Z ⟨hr, hZ⟩ i1 h.in₁₂.1)
  · intro Z hr _ ea ef eb eg hZ
    have i1 : D.Inside f₁ Z := inside_of_not_enters (by rw [h.head₁, ← hch]; exact ea.2) ef
    have i2 : D.Inside f₂ Z := inside_of_not_enters (h.head₂ ▸ eb.2) eg
    have u := union_tight hS h.t₂ h.in₂ h.min₂ hr hZ i2 hc2 ea.1
    have s1 := h.min₁ _ u.1 ⟨mem_union_left _ i1.1, mem_union_left _ i1.2⟩
    rcases mem_union.mp (s1 h.in₁₂.1) with h1 | h1
    · exact eb.1 h1
    · exact h.out₂ h1

omit [Finite V] in
/-- The two sets of arcs that differ are paired by their heads. -/
theorem exists_pairing (hS : S ∈ D.rootedFamily 2 r) (hT : T ∈ D.rootedFamily 2 r) :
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

/-- One exchange lowers the difference by one, or three exchanges lower it by two. -/
theorem drop (hS : S ∈ D.rootedFamily 2 r) (hT : T ∈ D.rootedFamily 2 r) (hne : (S \ T).Nonempty) :
    (∃ U ∈ D.rootedFamily 2 r, Exchange S U ∧ (U \ T).card + 1 = (S \ T).card) ∨
    ∃ U₁ ∈ D.rootedFamily 2 r, ∃ U₂ ∈ D.rootedFamily 2 r, ∃ U ∈ D.rootedFamily 2 r,
      Exchange S U₁ ∧ Exchange U₁ U₂ ∧ Exchange U₂ U ∧ (U \ T).card + 2 = (S \ T).card := by
  have single : ∀ a f : A, a ∈ S \ T → f ∈ T \ S →
      Exchange S (insert f (S.erase a)) ∧ insert f (S.erase a) \ T = (S \ T).erase a := by
    intro a f ha hf
    rw [mem_sdiff] at ha hf
    refine ⟨exchange_iff_erase_insert.mpr ⟨a, ha.1, f, hf.2, rfl⟩, ?_⟩
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | h, hx⟩
      · exact absurd hf.1 hx
      · exact ⟨h.1, h.2, hx⟩
    · exact fun h => ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩
  by_cases hex : ∃ a ∈ S \ T, ∃ f ∈ T \ S, insert f (S.erase a) ∈ D.rootedFamily 2 r
  · obtain ⟨a, ha, f, hf, hm⟩ := hex
    obtain ⟨h1, h2⟩ := single a f ha hf
    exact Or.inl ⟨_, hm, h1, by rw [h2]; exact card_erase_add_one ha⟩
  right
  push Not at hex
  obtain ⟨φ, hφ⟩ := exists_pairing hS hT
  let e : {a // a ∈ S \ T} → A := fun i => i.1
  let f : {a // a ∈ S \ T} → A := fun i => (φ i).1
  have heS : ∀ i, e i ∈ S := fun i => (mem_sdiff.mp i.2).1
  have hfS : ∀ i, f i ∉ S := fun i => (mem_sdiff.mp (φ i).2).2
  have hhead : ∀ i, D.head (f i) = D.head (e i) := hφ
  have hmin := fun i => exists_minTight hS (heS i) (hfS i) (hhead i) (hex _ i.2 _ (φ i).2)
  choose X hX using hmin
  have hM : MinTight D r S e f X := ⟨heS, fun i => (hhead i).symm, fun i => (hX i).1,
    fun i => (hX i).2.1, fun i => (hX i).2.2.1, fun i => (hX i).2.2.2⟩
  have hTcut : ∀ (j : {a // a ∈ S \ T}) (Z : Finset V), D.Tight r S Z → D.Enters (e j) Z →
      D.tail (f j) ∈ Z → ∃ l, D.Enters (f l) Z ∧ ¬ D.Enters (e l) Z := by
    intro j Z hZ hj hfj
    by_contra hcon
    push Not at hcon
    let I : Finset {a // a ∈ S \ T} := univ.filter fun i => D.Enters (e i) Z
    have h1 : ((T.filter fun a => D.Enters a Z) \ (S.filter fun a => D.Enters a Z)) ⊆
        (I.erase j).image f := by
      intro a ha
      simp only [mem_sdiff, mem_filter, not_and] at ha
      have haTS : a ∈ T \ S := mem_sdiff.mpr ⟨ha.1.1, fun h => ha.2 h ha.1.2⟩
      have hfa : f (φ.symm ⟨a, haTS⟩) = a := by simp [f]
      refine mem_image.mpr ⟨φ.symm ⟨a, haTS⟩, mem_erase.mpr ⟨?_, ?_⟩, hfa⟩
      · intro he
        rw [he] at hfa
        exact ha.1.2.1 (hfa ▸ hfj)
      · exact mem_filter.mpr ⟨mem_univ _, hcon _ (by rw [hfa]; exact ha.1.2)⟩
    have h2 : I.image e ⊆ (S.filter fun a => D.Enters a Z) \ (T.filter fun a => D.Enters a Z) := by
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
    have h9 := cutTwo_of_mem hT Z ⟨_, hj.2⟩ hZ.1
    unfold cut at h8 h9
    omega
  obtain ⟨i, m, him, hmi⟩ := hM.twoCycle (cutTwo_of_mem hS) hTcut ⟨hne.choose, hne.choose_spec⟩
  have hheads : D.head (e i) ≠ D.head (e m) := by
    intro heq
    refine hex _ m.2 _ (φ i).2 (swap_mem hS (heS m) (hfS i) ((hhead i).trans heq) ?_)
    exact fun Z hZ hin => (hX i).2.2.1 Z hZ hin him.1
  have hC : TwoCycle D r S (e i) (f i) (e m) (f m) (X i) (X m) :=
    ⟨heS i, heS m, hfS i, hfS m, hhead i, hhead m, hheads, (hX i).1, (hX m).1, (hX i).2.1,
      (hX m).2.1, (hX i).2.2.1, (hX m).2.2.1, (hX i).2.2.2, (hX m).2.2.2, him, hmi⟩
  obtain ⟨c, hcS, hce, hc₂, hch, hc1, hc2⟩ := hC.exists_common hS
  have hboth := hC.both_mem hS
  have hmid := hC.middle_mem hS hcS hc₂ hch hc1 hc2
  have hfirst := swap_mem hS hcS (hfS i) ((hhead i).trans hch.symm)
    fun Z hZ hin => (hX i).2.2.1 Z hZ hin hc1
  have neE := hC.ne_e
  have neF := hC.ne_f
  have e1S := heS i
  have e2S := heS m
  have f1S := hfS i
  have f2S := hfS m
  have e1T := (mem_sdiff.mp i.2).2
  have e2T := (mem_sdiff.mp m.2).2
  have f1T : f i ∈ T := (mem_sdiff.mp (φ i).2).1
  have f2T : f m ∈ T := (mem_sdiff.mp (φ m).2).1
  change e i ∉ T at e1T
  change e m ∉ T at e2T
  generalize e i = a at *
  generalize e m = b at *
  generalize f i = g at *
  generalize f m = q at *
  refine ⟨_, hfirst, _, hmid, _, hboth, ?_, ?_, ?_, ?_⟩
  · exact exchange_iff_erase_insert.mpr ⟨c, hcS, g, f1S, rfl⟩
  · refine exchange_iff_erase_insert.mpr ⟨b, ?_, q, ?_, rfl⟩
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hc₂.symm, e2S⟩)
    · intro h
      rcases mem_insert.mp h with h | h
      · exact neF h
      · exact f2S (mem_of_mem_erase h)
  · refine exchange_iff_erase_insert.mpr ⟨a, ?_, c, ?_, ?_⟩
    · exact mem_insert_of_mem (mem_erase.mpr
        ⟨neE.symm, mem_insert_of_mem (mem_erase.mpr ⟨hce.symm, e1S⟩)⟩)
    · intro h
      simp only [mem_insert, mem_erase] at h
      rcases h with rfl | ⟨-, rfl | h⟩
      · exact f2S hcS
      · exact f1S hcS
      · exact h.1 rfl
    · ext x
      simp only [mem_insert, mem_erase]
      by_cases x1 : x = c
      · subst x1; simp [hce, hc₂, hcS]
      by_cases x2 : x = a
      · subst x2
        have : x ≠ q := fun h => f2S (h ▸ e1S)
        have h' : x ≠ g := fun h => f1S (h ▸ e1S)
        simp [hce.symm, this, h']
      · simp [x1, x2]
  · have : insert q ((insert g (S.erase a)).erase b) \ T = ((S \ T).erase a).erase b := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, rfl | h2⟩, hx⟩
        · exact absurd f2T hx
        · exact absurd f1T hx
        · exact ⟨h1, h2.1, h2.2, hx⟩
      · exact fun h => ⟨Or.inr ⟨h.1, Or.inr ⟨h.2.1, h.2.2.1⟩⟩, h.2.2.2⟩
    rw [this]
    have h1 := card_erase_add_one (mem_sdiff.mpr ⟨e1S, e1T⟩)
    have h2 := card_erase_add_one
      (mem_erase.mpr ⟨neE, mem_sdiff.mpr ⟨e2S, e2T⟩⟩ : b ∈ (S \ T).erase a)
    omega

end Multidigraph

/-- For two arborescences the exchange distance is at most `3 |S \ T| / 2`. -/
theorem exists_sequence_two {V A : Type*} [Finite V] [DecidableEq V] [DecidableEq A]
    (D : Multidigraph V A) (r : V) (p : ℕ) : ∀ S ∈ D.rootedFamily 2 r,
      ∀ T ∈ D.rootedFamily 2 r, (S \ T).card = p →
        ∃ l, 2 * l ≤ 3 * p ∧ HasSequence (D.rootedFamily 2 r) S T l := by
  have := Fintype.ofFinite V
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro S hS T hT hp
    rcases (S \ T).eq_empty_or_nonempty with h0 | hne
    · have hsub : S ⊆ T := sdiff_eq_empty_iff_subset.mp h0
      have hcard := (D.rooted_card hT).trans (D.rooted_card hS).symm
      exact ⟨0, by omega, hasSequence_zero.mpr ⟨hS, eq_of_subset_of_card_le hsub hcard.le⟩⟩
    · rcases D.drop hS hT hne with ⟨U, hU, hSU, hc⟩ | ⟨U₁, h1, U₂, h2, U, hU, e1, e2, e3, hc⟩
      · obtain ⟨l, hl, hseq⟩ := ih (U \ T).card (by omega) U hU T hT rfl
        exact ⟨l + 1, by omega, hasSequence_succ.mpr ⟨hS, U, hSU, hseq⟩⟩
      · obtain ⟨l, hl, hseq⟩ := ih (U \ T).card (by omega) U hU T hT rfl
        exact ⟨l + 3, by omega, hasSequence_succ.mpr ⟨hS, U₁, e1, hasSequence_succ.mpr
          ⟨h1, U₂, e2, hasSequence_succ.mpr ⟨h2, U, e3, hseq⟩⟩⟩⟩

/-- The uniform bound for `k = 2` and every `p`. -/
theorem within_two (p : ℕ) : Within 2 p (3 * p / 2) := by
  intro V A _ _ _ _ D r S hS T hT hp
  obtain ⟨l, hl, hseq⟩ := exists_sequence_two D r p S hS T hT hp
  exact ⟨l, by omega, hseq⟩

/-- Four exchanges always suffice for `k = 2` and `|S \ T| = 3`. -/
theorem never : StatementNever := within_two 3

/-- Distance five does not occur. -/
theorem not_attained : ¬ StatementAttained := fun h => attained_never_exclusive ⟨h, never⟩

end ArborescencePacking
