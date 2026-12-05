import ArborescencePacking.Never

/-!
# Simultaneous exchanges along a cycle or a path of the auxiliary digraph

For every `k`: the pairs of a minimal closed set of the auxiliary digraph can be exchanged together.
The same holds for a path that is closed by one auxiliary arc.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

namespace Multidigraph

variable {V A : Type*} [DecidableEq V] (D : Multidigraph V A)

instance (a : A) (X : Finset V) : Decidable (D.Inside a X) := by unfold Inside; infer_instance

/-- The number of arcs of `S` with both ends in `X`. -/
def inner (S : Finset A) (X : Finset V) : ℕ := (S.filter fun a => D.Inside a X).card

theorem cut_add_inner (S : Finset A) (X : Finset V) :
    D.cut S X + D.inner S X = ∑ v ∈ X, D.indegree S v := by
  have h1 : D.cut S X + D.inner S X = (S.filter fun a => D.head a ∈ X).card := by
    simp only [cut, inner, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : D.tail a ∈ X <;> by_cases h2 : D.head a ∈ X <;> simp [Enters, Inside, h1, h2]
  rw [h1, card_eq_sum_card_fiberwise (f := D.head) (t := X)
    fun a ha => by simpa using (mem_filter.mp ha).2]
  refine sum_congr rfl fun v hv => ?_
  unfold indegree
  congr 1
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, hv⟩, rfl⟩

theorem inner_mono {S : Finset A} {X Y : Finset V} (h : X ⊆ Y) : D.inner S X ≤ D.inner S Y :=
  card_le_card fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
    h (mem_filter.mp ha).2.1, h (mem_filter.mp ha).2.2⟩

/-- A set without the root entered by exactly `k` arcs of `S`. -/
def TightK (k : ℕ) (r : V) (S : Finset A) (X : Finset V) : Prop := r ∉ X ∧ D.cut S X = k

/-- The cut condition of `F_{k,r}`. -/
def CutCond (k : ℕ) (r : V) (S : Finset A) : Prop :=
  ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ D.cut S X

variable {D} {k : ℕ} {r : V} {S R : Finset A} {X Y W Z : Finset V}

/-- Lemma 2.2 of the source. -/
theorem TightK.uncross (hS : D.CutCond k r S) (hX : D.TightK k r S X) (hY : D.TightK k r S Y)
    {v : V} (hvX : v ∈ X) (hvY : v ∈ Y) : D.TightK k r S (X ∩ Y) ∧ D.TightK k r S (X ∪ Y) ∧
      ∀ a ∈ S, D.Inside a (X ∪ Y) → D.Inside a X ∨ D.Inside a Y := by
  have hri : r ∉ X ∩ Y := fun h => hX.1 (mem_inter.mp h).1
  have hru : r ∉ X ∪ Y := fun h => (mem_union.mp h).elim hX.1 hY.1
  have h1 := hS (X ∩ Y) ⟨v, mem_inter.mpr ⟨hvX, hvY⟩⟩ hri
  have h2 := hS (X ∪ Y) ⟨v, mem_union_left _ hvX⟩ hru
  have h3 := D.cut_inter_add_cut_union S X Y
  have hX2 := hX.2
  have hY2 := hY.2
  refine ⟨⟨hri, by omega⟩, ⟨hru, by omega⟩, fun a ha hin => ?_⟩
  by_contra hcon
  have h0 := card_eq_zero.mp (by omega : (S.filter fun a => (D.tail a ∈ X \ Y ∧ D.head a ∈ Y \ X) ∨
        (D.tail a ∈ Y \ X ∧ D.head a ∈ X \ Y)).card = 0)
  have : a ∉ S.filter fun a => (D.tail a ∈ X \ Y ∧ D.head a ∈ Y \ X) ∨
        (D.tail a ∈ Y \ X ∧ D.head a ∈ X \ Y) := by rw [h0]; exact notMem_empty a
  apply this
  simp only [Inside, mem_union] at hin hcon
  simp only [mem_filter, mem_sdiff]
  tauto

/-- Adding a tight set: the arcs of `R` that become inner are paid by the cut. -/
theorem add_tight {t : ℕ} (hX : D.TightK k r S X) (hR : R ⊆ S)
    (hcount : (R.filter fun a => D.Inside a X ∧ ¬ D.Inside a W).card + k + t ≤
      D.cut S (W ∩ X)) :
    D.inner R (W ∪ X) + D.cut S (W ∪ X) + t ≤ D.inner R W + D.cut S W := by
  classical
  have h3 := D.cut_inter_add_cut_union S W X
  have hX2 := hX.2
  have hsub : (R.filter fun a => D.Inside a (W ∪ X)) ⊆ (R.filter fun a => D.Inside a W) ∪
      ((R.filter fun a => D.Inside a X ∧ ¬ D.Inside a W) ∪
      (S.filter fun a => (D.tail a ∈ W \ X ∧ D.head a ∈ X \ W) ∨
        (D.tail a ∈ X \ W ∧ D.head a ∈ W \ X))) := by
    intro a ha
    obtain ⟨haR, ha⟩ := mem_filter.mp ha
    have haS := hR haR
    simp only [Inside, mem_union] at ha
    by_cases hW : D.Inside a W
    · exact mem_union_left _ (mem_filter.mpr ⟨haR, hW⟩)
    refine mem_union_right _ ?_
    by_cases hXa : D.Inside a X
    · exact mem_union_left _ (mem_filter.mpr ⟨haR, hXa, hW⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨haS, ?_⟩)
    simp only [Inside] at hW hXa
    simp only [mem_sdiff]
    tauto
  have h1 := card_le_card hsub
  have h2 := card_union_le (R.filter fun a => D.Inside a W)
    ((R.filter fun a => D.Inside a X ∧ ¬ D.Inside a W) ∪
      (S.filter fun a => (D.tail a ∈ W \ X ∧ D.head a ∈ X \ W) ∨
        (D.tail a ∈ X \ W ∧ D.head a ∈ W \ X)))
  have h4 := card_union_le (R.filter fun a => D.Inside a X ∧ ¬ D.Inside a W)
      (S.filter fun a => (D.tail a ∈ W \ X ∧ D.head a ∈ X \ W) ∨
        (D.tail a ∈ X \ W ∧ D.head a ∈ W \ X))
  unfold inner
  omega

/-- Minimal tight sets of the inserted arcs. -/
structure MinTightK {ι : Type*} (D : Multidigraph V A) (k : ℕ) (r : V) (S : Finset A)
    (e f : ι → A) (X : ι → Finset V) : Prop where
  mem : ∀ i, e i ∈ S
  head : ∀ i, D.head (e i) = D.head (f i)
  tight : ∀ i, D.TightK k r S (X i)
  inside : ∀ i, D.Inside (f i) (X i)
  min : ∀ i Z, D.TightK k r S Z → D.Inside (f i) Z → X i ⊆ Z
  out : ∀ i, D.tail (e i) ∉ X i

section Pairs

variable {ι : Type*} {e f : ι → A} {X : ι → Finset V}

theorem MinTightK.headMem (h : MinTightK D k r S e f X) (i : ι) : D.head (e i) ∈ X i :=
  h.head i ▸ (h.inside i).2

/-- The minimal tight set meets a set that misses one of its arcs in a set that is not tight. -/
theorem MinTightK.inter_cut (h : MinTightK D k r S e f X) (hS : D.CutCond k r S) {i : ι}
    (hW : D.Inside (f i) W) : k ≤ D.cut S (W ∩ X i) ∧
      ∀ a, D.Inside a (X i) → ¬ D.Inside a W → k + 1 ≤ D.cut S (W ∩ X i) := by
  have hr : r ∉ W ∩ X i := fun hm => (h.tight i).1 (mem_inter.mp hm).2
  have h1 := hS (W ∩ X i) ⟨_, mem_inter.mpr ⟨hW.2, (h.inside i).2⟩⟩ hr
  refine ⟨h1, fun a ha hn => ?_⟩
  by_contra hlt
  have hsub := h.min i (W ∩ X i) ⟨hr, by omega⟩
    ⟨mem_inter.mpr ⟨hW.1, (h.inside i).1⟩, mem_inter.mpr ⟨hW.2, (h.inside i).2⟩⟩
  exact hn ⟨(mem_inter.mp (hsub ha.1)).1, (mem_inter.mp (hsub ha.2)).1⟩

/-- All minimal tight sets of the arcs inside `Z` can be added without loss. -/
theorem MinTightK.absorb (h : MinTightK D k r S e f X) (hS : D.CutCond k r S)
    (hR : R ⊆ S)
    (F : Finset ι) (hone : ∀ i ∈ F, ∀ a ∈ R, ∀ b ∈ R, D.Inside a (X i) → D.Inside b (X i) → a = b)
    (hrZ : r ∉ Z) (hF : ∀ i ∈ F, D.Inside (f i) Z) :
    ∃ Z', Z ⊆ Z' ∧ r ∉ Z' ∧ (∀ i ∈ F, X i ⊆ Z') ∧
      D.inner R Z' + D.cut S Z' ≤ D.inner R Z + D.cut S Z := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Z, Subset.rfl, hrZ, by simp, le_rfl⟩
  | insert i F hi ih =>
    obtain ⟨W, hZW, hrW, hWF, hle⟩ := ih (fun j hj => hone j (mem_insert_of_mem hj))
      fun j hj => hF j (mem_insert_of_mem hj)
    have hiW : D.Inside (f i) W := by
      have := hF i (mem_insert_self i F)
      exact ⟨hZW this.1, hZW this.2⟩
    obtain ⟨c1, c2⟩ := h.inter_cut hS hiW
    have hcount : (R.filter fun a => D.Inside a (X i) ∧ ¬ D.Inside a W).card + k + 0 ≤
        D.cut S (W ∩ X i) := by
      rcases (R.filter fun a => D.Inside a (X i) ∧ ¬ D.Inside a W).eq_empty_or_nonempty with
        h0 | ⟨a, ha⟩
      · rw [h0, card_empty]
        omega
      · obtain ⟨-, ha1, ha2⟩ := mem_filter.mp ha
        have := c2 a ha1 ha2
        have : (R.filter fun a => D.Inside a (X i) ∧ ¬ D.Inside a W).card ≤ 1 := by
          refine card_le_one.mpr fun b hb b' hb' => ?_
          obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
          obtain ⟨hb1', hb2', -⟩ := mem_filter.mp hb'
          exact hone i (mem_insert_self i F) b hb1 b' hb1' hb2 hb2'
        omega
    have := add_tight (h.tight i) hR hcount
    refine ⟨W ∪ X i, hZW.trans subset_union_left,
      fun hm => (mem_union.mp hm).elim hrW (h.tight i).1, fun j hj => ?_, by omega⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact subset_union_right
    · exact (hWF j hj).trans subset_union_left

theorem inner_image [DecidableEq A] {g : ι → A} {L : Finset ι} (hg : Set.InjOn g L)
    (Z : Finset V) : D.inner (L.image g) Z = (L.filter fun i => D.Inside (g i) Z).card := by
  unfold inner
  rw [filter_image]
  exact card_image_of_injOn (hg.mono fun i hi => (mem_filter.mp hi).1)

theorem indegree_image [DecidableEq A] {g : ι → A} {L : Finset ι} (hg : Set.InjOn g L) (v : V) :
    D.indegree (L.image g) v = (L.filter fun i => D.head (g i) = v).card := by
  unfold indegree
  rw [filter_image]
  exact card_image_of_injOn (hg.mono fun i hi => (mem_filter.mp hi).1)

/-- The state after a simultaneous exchange. -/
theorem exchange_mem [DecidableEq A] [Finite V] (hS : S ∈ D.rootedFamily k r) {G : Finset A}
    (hR : R ⊆ S)
    (hG : Disjoint S G) (hdeg : ∀ v, D.indegree R v = D.indegree G v)
    (hZ : ∀ Z : Finset V, r ∉ Z → k ≤ D.cut S Z → D.inner G Z + k ≤ D.inner R Z + D.cut S Z) :
    (S \ R) ∪ G ∈ D.rootedFamily k r := by
  obtain ⟨hd, hcut⟩ := D.mem_rootedFamily_iff.mp hS
  have hdisj : Disjoint (S \ R) G := hG.mono_left sdiff_subset
  have split : ∀ (p : A → Prop) [DecidablePred p],
      (((S \ R) ∪ G).filter p).card + (R.filter p).card =
        (S.filter p).card + (G.filter p).card := by
    intro p _
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
    have : (S \ R).filter p = S.filter p \ R.filter p := by
      ext a; simp only [mem_filter, mem_sdiff]; tauto
    rw [this]
    have := card_sdiff_add_card_eq_card (filter_subset_filter p hR)
    omega
  have hdeg' : ∀ v, D.indegree ((S \ R) ∪ G) v = D.indegree S v := by
    intro v
    have h1 := split fun a => D.head a = v
    have h2 := hdeg v
    unfold indegree at h2 ⊢
    omega
  refine D.mem_rootedFamily_iff.mpr ⟨fun v => (hdeg' v).trans (hd v), fun Z hne hr => ?_⟩
  have h1 := split fun a => D.Inside a Z
  have h2 := D.cut_add_inner ((S \ R) ∪ G) Z
  have h3 := D.cut_add_inner S Z
  have h5 : ∑ v ∈ Z, D.indegree ((S \ R) ∪ G) v = ∑ v ∈ Z, D.indegree S v :=
    sum_congr rfl fun v _ => hdeg' v
  have h4 := hZ Z hr (hcut Z hne hr)
  unfold inner at h2 h3 h4
  omega

variable [DecidableEq A] [Finite V]

/-- The pairs of a cycle of the auxiliary digraph without chords can be exchanged together. -/
theorem MinTightK.cycle_mem (h : MinTightK D k r S e f X) (hS : S ∈ D.rootedFamily k r)
    (he : Function.Injective e) (hf : Function.Injective f) (hfS : ∀ i, f i ∉ S)
    {J : Finset ι} {σ : ι → ι} (hJ : ∀ i ∈ J, σ i ∈ J) (hσ : Set.InjOn σ J)
    (hin : ∀ i ∈ J, D.Inside (e (σ i)) (X i))
    (huniq : ∀ i ∈ J, ∀ j ∈ J, D.Inside (e j) (X i) → j = σ i) :
    (S \ J.image e) ∪ J.image f ∈ D.rootedFamily k r := by
  have hcut : D.CutCond k r S := (D.mem_rootedFamily_iff.mp hS).2
  have hR : J.image e ⊆ S := fun a ha => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    exact h.mem i
  refine exchange_mem hS hR ?_ ?_ ?_
  · refine disjoint_left.mpr fun a ha ha' => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha'
    exact hfS i ha
  · intro v
    rw [indegree_image he.injOn, indegree_image hf.injOn]
    simp only [h.head]
  · intro Z hr hk
    rw [inner_image hf.injOn]
    obtain ⟨Z', hZ, hr', hX, hle⟩ := h.absorb hcut hR (J.filter fun i => D.Inside (f i) Z)
      (fun i hi a ha b hb ha' hb' => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        have hi := (mem_filter.mp hi).1
        rw [huniq i hi x hx ha', huniq i hi y hy hb']) hr fun i hi => (mem_filter.mp hi).2
    have h1 : (J.filter fun i => D.Inside (f i) Z).card ≤ D.inner (J.image e) Z' := by
      refine card_le_card_of_injOn (fun i => e (σ i)) (fun i hi => ?_) ?_
      · have hiJ := (mem_filter.mp hi).1
        refine mem_filter.mpr ⟨mem_image_of_mem e (hJ i hiJ), ?_, ?_⟩
        · exact hX i hi (hin i hiJ).1
        · exact hX i hi (hin i hiJ).2
      · intro x hx y hy hxy
        exact hσ (mem_filter.mp hx).1 (mem_filter.mp hy).1 (he hxy)
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · have h0 : (J.filter fun i => D.Inside (f i) ∅).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun i _ hi => absurd hi.1 (notMem_empty _)
      omega
    · have := hcut Z' (hne.mono hZ) hr'
      omega

/-- The pairs of a path of the auxiliary digraph, with the arc `c` in place of the first removed
arc, can be exchanged together when `c` lies in the last minimal tight set. -/
theorem MinTightK.path_mem [DecidableEq ι] (h : MinTightK D k r S e f X)
    (hS : S ∈ D.rootedFamily k r)
    (he : Function.Injective e) (hf : Function.Injective f) (hfS : ∀ i, f i ∉ S)
    {K : Finset ι} {σ : ι → ι} {i l : ι} {c : A} (hiK : i ∉ K) (hiσ : σ i ∈ K)
    (hK : ∀ x ∈ K, x ≠ l → σ x ∈ K) (hlσ : σ l ∉ K) (hσ : Function.Injective σ)
    (hin : ∀ x, D.Inside (e (σ x)) (X x))
    (huniq : ∀ x j, D.Inside (e j) (X x) → j = σ x)
    (hcS : c ∈ S) (hce : ∀ x, c ≠ e x) (hch : D.head c = D.head (e i))
    (hcl : D.Inside c (X l)) :
    (S \ insert c (K.image e)) ∪ (insert i K).image f ∈ D.rootedFamily k r := by
  have hcut : D.CutCond k r S := (D.mem_rootedFamily_iff.mp hS).2
  have hR : K.image e ⊆ S := fun a ha => by
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    exact h.mem x
  have hcR : c ∉ K.image e := fun hm => by
    obtain ⟨x, -, hx⟩ := mem_image.mp hm
    exact hce x hx.symm
  refine exchange_mem hS (insert_subset hcS hR) ?_ ?_ ?_
  · refine disjoint_left.mpr fun a ha ha' => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha'
    exact hfS x ha
  · intro v
    rw [indegree_image hf.injOn, filter_insert, ← h.head i, ← hch]
    simp only [← h.head]
    have h1 := indegree_image (D := D) (g := e) (L := K) he.injOn v
    unfold indegree at h1 ⊢
    rw [filter_insert]
    split_ifs
    · rw [card_insert_of_notMem fun hm => hcR (mem_filter.mp hm).1, h1,
        card_insert_of_notMem fun hm => hiK (mem_filter.mp hm).1]
    · exact h1
  · intro Z hr hk
    rw [inner_image hf.injOn]
    set F := (insert i K).filter fun x => D.Inside (f x) Z with hFdef
    have hone : ∀ x ∈ F, ∀ a ∈ K.image e, ∀ b ∈ K.image e, D.Inside a (X x) →
        D.Inside b (X x) → a = b := by
      intro x _ a ha b hb ha' hb'
      obtain ⟨y, -, rfl⟩ := mem_image.mp ha
      obtain ⟨z, -, rfl⟩ := mem_image.mp hb
      rw [huniq x y ha', huniq x z hb']
    have hinR : D.inner (insert c (K.image e)) Z =
        D.inner (K.image e) Z + if D.Inside c Z then 1 else 0 := by
      unfold inner
      rw [filter_insert]
      split_ifs
      · exact card_insert_of_notMem fun hm => hcR (mem_filter.mp hm).1
      · rfl
    have hcard : ∀ Z', (∀ x ∈ F, X x ⊆ Z') → (F.erase l).card ≤ D.inner (K.image e) Z' := by
      intro Z' hX
      refine card_le_card_of_injOn (fun x => e (σ x)) (fun x hx => ?_) ?_
      · obtain ⟨hxl, hxF⟩ := mem_erase.mp hx
        have hxK : σ x ∈ K := by
          rcases mem_insert.mp (mem_filter.mp hxF).1 with rfl | hxK
          · exact hiσ
          · exact hK x hxK hxl
        exact mem_filter.mpr ⟨mem_image_of_mem e hxK, hX x hxF (hin x).1, hX x hxF (hin x).2⟩
      · exact fun x _ y _ hxy => hσ (he hxy)
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · have h0 : F.card = 0 := by
        rw [card_eq_zero, hFdef, filter_eq_empty_iff]
        exact fun x _ hx => absurd hx.1 (notMem_empty _)
      omega
    have hF : ∀ x ∈ F, D.Inside (f x) Z := fun x hx => (mem_filter.mp hx).2
    by_cases hl : l ∈ F
    · have h1 := card_erase_add_one hl
      by_cases hc : D.Inside c Z
      · obtain ⟨Z', hZ, hr', hX, hle⟩ := h.absorb hcut hR F hone hr hF
        have h2 := hcard Z' hX
        have h3 := hcut Z' (hne.mono hZ) hr'
        rw [if_pos hc] at hinR
        omega
      · obtain ⟨-, c2⟩ := h.inter_cut hcut (hF l hl)
        have h4 := c2 c hcl hc
        have h0 : ((K.image e).filter fun a => D.Inside a (X l) ∧ ¬ D.Inside a Z) = ∅ := by
          refine filter_eq_empty_iff.mpr fun a ha hin' => ?_
          obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
          exact hlσ (huniq l y hin'.1 ▸ hy)
        have h5 := add_tight (t := 1) (W := Z) (h.tight l) hR (by rw [h0, card_empty]; omega)
        have hr₂ : r ∉ Z ∪ X l := fun hm => (mem_union.mp hm).elim hr (h.tight l).1
        obtain ⟨Z', hZ, hr', hX, hle⟩ := h.absorb hcut hR F hone hr₂ fun x hx =>
          ⟨mem_union_left _ (hF x hx).1, mem_union_left _ (hF x hx).2⟩
        have h2 := hcard Z' hX
        have h3 := hcut Z' (hne.mono (subset_union_left.trans hZ)) hr'
        rw [if_neg hc] at hinR
        omega
    · obtain ⟨Z', hZ, hr', hX, hle⟩ := h.absorb hcut hR F hone hr hF
      have h2 := hcard Z' hX
      rw [erase_eq_of_notMem hl] at h2
      have h3 := hcut Z' (hne.mono hZ) hr'
      omega

end Pairs

end Multidigraph

/-! ### Minimal closed sets of a relation -/

section Closed

variable {ι : Type*}

/-- A minimal closed set of a finite relation without sinks is a cycle without chords. -/
theorem exists_minimal_cycle [Finite ι] [Nonempty ι] {Q : ι → ι → Prop} (hQ : ∀ i, ∃ j, Q i j) :
    ∃ (J : Finset ι) (σ : ι → ι), J.Nonempty ∧ (∀ i ∈ J, σ i ∈ J) ∧ Set.InjOn σ J ∧
      (∀ i ∈ J, Q i (σ i)) ∧ (∀ i ∈ J, ∀ j ∈ J, Q i j → j = σ i) ∧
      ∀ K ⊆ J, K.Nonempty → (∀ i ∈ K, σ i ∈ K) → K = J := by
  classical
  have := Fintype.ofFinite ι
  let 𝒞 : Finset (Finset ι) := univ.filter fun J => J.Nonempty ∧ ∀ i ∈ J, ∃ j ∈ J, Q i j
  have h𝒞 : 𝒞.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, univ_nonempty,
    fun i _ => (hQ i).imp fun j hj => ⟨mem_univ j, hj⟩⟩⟩
  obtain ⟨J, hJ, hmin⟩ := exists_min_image 𝒞 card h𝒞
  obtain ⟨hne, hcl⟩ := (mem_filter.mp hJ).2
  have hmin' : ∀ K ⊆ J, K.Nonempty → (∀ i ∈ K, ∃ j ∈ K, Q i j) → K = J := fun K hK hKn hKc =>
    eq_of_subset_of_card_le hK (hmin K (mem_filter.mpr ⟨mem_univ _, hKn, hKc⟩))
  have key : ∀ σ : ι → ι, (∀ i ∈ J, σ i ∈ J ∧ Q i (σ i)) → J.image σ = J := by
    intro σ hσ
    refine hmin' _ (image_subset_iff.mpr fun i hi => (hσ i hi).1) (hne.image σ) fun i hi => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact ⟨σ (σ x), mem_image_of_mem σ (hσ x hx).1, (hσ _ (hσ x hx).1).2⟩
  have hch : ∀ i, ∃ j, i ∈ J → j ∈ J ∧ Q i j := fun i => by
    by_cases hi : i ∈ J
    · obtain ⟨j, hj, hq⟩ := hcl i hi
      exact ⟨j, fun _ => ⟨hj, hq⟩⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose σ hσ using hch
  have hinj : Set.InjOn σ J := card_image_iff.mp (by rw [key σ hσ])
  refine ⟨J, σ, hne, fun i hi => (hσ i hi).1, hinj, fun i hi => (hσ i hi).2, ?_, ?_⟩
  · intro i hi j hj hq
    by_contra hne'
    let τ : ι → ι := Function.update σ i j
    have hτ : ∀ x ∈ J, τ x ∈ J ∧ Q x (τ x) := by
      intro x hx
      by_cases hxi : x = i
      · subst hxi
        simp only [τ, Function.update_self]
        exact ⟨hj, hq⟩
      · simp only [τ, Function.update_of_ne hxi]
        exact hσ x hx
    have hmem : σ i ∈ J.image τ := by rw [key τ hτ]; exact (hσ i hi).1
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hmem
    by_cases hxi : x = i
    · subst hxi
      simp only [τ, Function.update_self] at hxe
      exact hne' hxe
    · simp only [τ, Function.update_of_ne hxi] at hxe
      exact hxi (hinj hx hi hxe)
  · exact fun K hK hKn hKσ => hmin' K hK hKn fun i hi => ⟨σ i, hKσ i hi, (hσ i (hK hi)).2⟩

/-- The path of a cyclic permutation from `σ i` to `l`. -/
theorem exists_path [Fintype ι] {σ : ι → ι} (hσ : Function.Injective σ)
    (hc : ∀ K : Finset ι, K.Nonempty → (∀ x ∈ K, σ x ∈ K) → K = univ) {i l : ι} (hl : l ≠ i) :
    ∃ K : Finset ι, i ∉ K ∧ l ∈ K ∧ σ i ∈ K ∧ (∀ x ∈ K, x ≠ l → σ x ∈ K) ∧ σ l ∉ K := by
  classical
  let 𝒞 : Finset (Finset ι) := univ.filter fun K => σ i ∈ K ∧ ∀ x ∈ K, x ≠ l → σ x ∈ K
  obtain ⟨K, hK, hmin⟩ := exists_min_image 𝒞 card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, mem_univ _, fun _ _ _ => mem_univ _⟩⟩
  obtain ⟨hiK, hcl⟩ := (mem_filter.mp hK).2
  have hlK : l ∈ K := by
    by_contra h
    have := hc K ⟨_, hiK⟩ fun x hx => hcl x hx fun e => h (e ▸ hx)
    exact h (this ▸ mem_univ l)
  have hKc : 1 ≤ K.card := card_pos.mpr ⟨_, hiK⟩
  have hsub : insert (σ i) ((K.erase l).image σ) ⊆ K := by
    refine insert_subset hiK (image_subset_iff.mpr fun x hx => ?_)
    obtain ⟨h1, h2⟩ := mem_erase.mp hx
    exact hcl x h2 h1
  have hmem : insert (σ i) ((K.erase l).image σ) ∈ 𝒞 :=
    mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, fun x hx hxl =>
      mem_insert_of_mem (mem_image_of_mem σ (mem_erase.mpr ⟨hxl, hsub hx⟩))⟩
  have hle := hmin _ hmem
  have hcard : ((K.erase l).image σ).card = K.card - 1 := by
    rw [card_image_of_injective _ hσ, card_erase_of_mem hlK]
  have hnot : σ i ∉ (K.erase l).image σ := fun h => by
    rw [insert_eq_of_mem h] at hle
    omega
  have heq := eq_of_subset_of_card_le hsub hle
  refine ⟨K, fun h => hnot (mem_image_of_mem σ (mem_erase.mpr ⟨hl.symm, h⟩)), hlK, hiK, hcl, ?_⟩
  intro h
  rw [← heq] at h
  rcases mem_insert.mp h with h | h
  · exact hl (hσ h)
  · obtain ⟨x, hx, hxe⟩ := mem_image.mp h
    exact (mem_erase.mp hx).1 (hσ hxe)

end Closed

end ArborescencePacking
