import QuantumOutputControl.Topology.Tucker

/-!
# Tucker's lemma: signs, labels and happy simplices

`S σ` is the set of signed coordinates on which `σ` is nonzero (Matoušek's `S(σ)`); labels are
signed coordinates `Fin n × Bool`.
-/

noncomputable section
open Finset

namespace QuantumOutputControl.Topology.BorsukUlam

variable {n : ℕ}

/-- Signed coordinates `±i`. -/
abbrev Lab (n : ℕ) := Fin n × Bool

/-- `±i ↦ ∓i`. -/
def compl (p : Lab n) : Lab n := (p.1, !p.2)

theorem compl_compl (p : Lab n) : compl (compl p) = p := by simp [compl]

theorem compl_ne (p : Lab n) : compl p ≠ p := by
  intro h; have := congrArg Prod.snd h; simp [compl] at this

/-- The signed coordinate of `v` at `i`. -/
def sgnOf (v : Pt n) (i : Fin n) : Lab n := (i, decide (0 < v i))

/-- `S(σ)`: the signed coordinates on which `σ` is nonzero. -/
def S (σ : Finset (Pt n)) : Finset (Lab n) :=
  σ.biUnion fun v => (univ.filter fun i => v i ≠ 0).image (sgnOf v)

theorem mem_S {σ : Finset (Pt n)} {p : Lab n} :
    p ∈ S σ ↔ ∃ v ∈ σ, ∃ i, v i ≠ 0 ∧ sgnOf v i = p := by
  simp only [S, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]

theorem sgnOf_mem_S {σ : Finset (Pt n)} {v : Pt n} (hv : v ∈ σ) {i : Fin n} (h0 : v i ≠ 0) :
    sgnOf v i ∈ S σ := mem_S.2 ⟨v, hv, i, h0, rfl⟩

theorem S_mono {σ τ : Finset (Pt n)} (h : σ ⊆ τ) : S σ ⊆ S τ :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem fst_mem_supp {σ : Finset (Pt n)} {p : Lab n} (hp : p ∈ S σ) : p.1 ∈ supp σ := by
  obtain ⟨v, hv, i, h0, rfl⟩ := mem_S.1 hp
  simp only [supp, mem_filter, mem_univ, true_and]
  exact ⟨v, hv, h0⟩

/-- Comparable points have the same sign where both are nonzero. -/
theorem sign_eq_of_comparable {v w : Pt n} (h : Le1 v w ∨ Le1 w v) {i : Fin n} (hv : v i ≠ 0)
    (hw : w i ≠ 0) : sgnOf v i = sgnOf w i := by
  simp only [sgnOf, Prod.mk.injEq, true_and, decide_eq_decide]
  rcases h with h | h <;> have := h i <;> omega

theorem chain_S_eq {σ : Finset (Pt n)} (hc : IsChain σ) {p q : Lab n} (hp : p ∈ S σ)
    (hq : q ∈ S σ) (h : p.1 = q.1) : p = q := by
  obtain ⟨v, hv, i, hv0, rfl⟩ := mem_S.1 hp
  obtain ⟨w, hw, i', hw0, rfl⟩ := mem_S.1 hq
  simp only [sgnOf] at h
  subst h
  exact sign_eq_of_comparable (hc v hv w hw) hv0 hw0

theorem S_image_fst (σ : Finset (Pt n)) : (S σ).image Prod.fst = supp σ := by
  ext i
  simp only [mem_image, supp, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv, i, h0, rfl⟩ := mem_S.1 hp
    exact ⟨v, hv, h0⟩
  · rintro ⟨v, hv, h0⟩
    exact ⟨sgnOf v i, sgnOf_mem_S hv h0, rfl⟩

theorem card_S {σ : Finset (Pt n)} (hc : IsChain σ) : (S σ).card = (supp σ).card := by
  rw [← S_image_fst, card_image_of_injOn fun p hp q hq h => chain_S_eq hc hp hq h]

/-- Signs of an inserted point on old support coordinates are already present. -/
theorem S_insert {σ : Finset (Pt n)} (w : Pt n) (hw : ∀ v ∈ σ, Le1 v w ∨ Le1 w v) :
    S (insert w σ) = S σ ∪ ((univ.filter fun i => w i ≠ 0 ∧ i ∉ supp σ).image (sgnOf w)) := by
  ext p
  rw [mem_union, mem_S, mem_S, mem_image]
  constructor
  · rintro ⟨v, hv, i, h0, rfl⟩
    rcases mem_insert.1 hv with rfl | hv
    · by_cases hs : i ∈ supp σ
      · left
        simp only [supp, mem_filter, mem_univ, true_and] at hs
        obtain ⟨u, hu, hu0⟩ := hs
        exact ⟨u, hu, i, hu0, sign_eq_of_comparable (hw u hu) hu0 h0⟩
      · right
        exact ⟨i, by simp [h0, hs], rfl⟩
    · left; exact ⟨v, hv, i, h0, rfl⟩
  · rintro (⟨v, hv, i, h0, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨v, mem_insert_of_mem hv, i, h0, rfl⟩
    · simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨w, mem_insert_self _ _, i, hi.1, rfl⟩

theorem sgnOf_neg (v : Pt n) {i : Fin n} (h0 : v i ≠ 0) : sgnOf (-v) i = compl (sgnOf v i) := by
  simp only [sgnOf, compl, Pi.neg_apply, Prod.mk.injEq, true_and]
  by_cases h : 0 < v i <;> simp [h] <;> omega

theorem S_neg (σ : Finset (Pt n)) : S (σ.image Neg.neg) = (S σ).image compl := by
  ext p
  simp only [mem_S, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, i, h0, rfl⟩
    have h0' : v i ≠ 0 := by simpa using h0
    exact ⟨sgnOf v i, ⟨v, hv, i, h0', rfl⟩, (sgnOf_neg v h0').symm⟩
  · rintro ⟨q, ⟨v, hv, i, h0, rfl⟩, rfl⟩
    exact ⟨-v, ⟨v, hv, rfl⟩, i, by simpa using h0, sgnOf_neg v h0⟩

/-! ### Upward insertions in the same cell -/

section Ins
variable (m : ℤ)

/-- `v ∈ ∂G_m`. -/
def OnB (v : Pt n) : Prop := ∃ i, v i = m ∨ v i = -m

open Classical in
/-- Points that can be added to `σ` inside its cell. -/
def Ins (σ : Finset (Pt n)) : Finset (Pt n) :=
  (grid n m).filter fun w => w ∉ σ ∧ (∀ v ∈ σ, Le1 v w ∨ Le1 w v) ∧ supp (insert w σ) ⊆ supp σ

theorem update_mem_grid {m : ℤ} {x : Pt n} (hx : x ∈ grid n m) {j : Fin n} {a : ℤ} (ha1 : -m ≤ a)
    (ha2 : a ≤ m) : Function.update x j a ∈ grid n m := by
  rw [mem_grid] at hx ⊢
  intro i
  by_cases h : i = j
  · subst h; rw [Function.update_self]; exact ⟨ha1, ha2⟩
  · rw [Function.update_of_ne h]; exact hx i

theorem supp_insert_update {σ : Finset (Pt n)} {x : Pt n} (hx : x ∈ σ) {j : Fin n}
    (hj : j ∈ supp σ) (a : ℤ) : supp (insert (Function.update x j a) σ) ⊆ supp σ := by
  intro i hi
  simp only [supp, mem_filter, mem_univ, true_and, mem_insert] at hi
  obtain ⟨v, hv, h0⟩ := hi
  rcases hv with rfl | hv
  · by_cases hij : i = j
    · subst hij; exact hj
    · rw [Function.update_of_ne hij] at h0
      simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨x, hx, h0⟩
  · simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨v, hv, h0⟩

open Classical in
/-- **Pseudomanifold count.** A chain of `k = #supp σ` grid points has two upward insertions in
its cell, one of them replaced by the antipode when `σ ⊆ ∂G_m`. -/
theorem card_Ins {σ : Finset (Pt n)} (hm : 0 < m) (hg : σ ⊆ grid n m) (hc : IsChain σ)
    (hσ : σ.Nonempty) (hk : σ.card = (supp σ).card) :
    (Ins m σ).card + (if ∀ v ∈ σ, OnB m v then 1 else 0) = 2 := by
  have h1 := chain_card_le_ncst hc hσ
  have h2 := card_le_card (ncst_subset_supp σ)
  set b := base σ hσ
  set t := top σ hσ
  have hbt : Le1 b t := base_le1 hc hσ (top_mem hσ)
  have hbg : ∀ i, -m ≤ b i ∧ b i ≤ m := mem_grid.1 (hg (base_mem hσ))
  have htg : ∀ i, -m ≤ t i ∧ t i ≤ m := mem_grid.1 (hg (top_mem hσ))
  by_cases hfull : (ncst σ).card = (supp σ).card
  · -- case II
    have hns : ncst σ = supp σ := eq_of_subset_of_card_le (ncst_subset_supp σ) hfull.ge
    have hnb : ¬ ∀ v ∈ σ, OnB m v := by
      intro h
      obtain ⟨i, hi⟩ := h b (base_mem hσ)
      have hi0 : b i ≠ 0 := by omega
      have : i ∈ supp σ := by
        simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨b, base_mem hσ, hi0⟩
      rw [← hns, mem_ncst_iff hc hσ] at this
      change t i ≠ b i at this
      have := hbt i; have := htg i; omega
    rw [if_neg hnb, add_zero]
    obtain ⟨c, hcσ, c', hc'σ, hcc', hgap', hgap⟩ := gap_exists hc hσ (by rw [hk, hns])
    have hcc'' : Le1 c c' := chain_le1_of_absNorm_le hc hcσ hc'σ (by omega)
    set L := univ.filter fun i => c' i ≠ c i
    have hL : L.card = 2 := by
      have := absNorm_of_le1 hcc''
      change absNorm c' = absNorm c + (L.card : ℤ) at this
      omega
    have hIns : Ins m σ = L.image fun l => Function.update c l (c' l) := by
      ext w
      simp only [Ins, mem_filter, mem_image, L, mem_univ, true_and]
      constructor
      · rintro ⟨_, hwσ, hw, hs⟩
        obtain ⟨l, hl, rfl⟩ := insert_caseII hc hσ hns hcσ hc'σ hcc' hgap hw hwσ hs
        exact ⟨l, hl, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨hcomp, hnorm⟩ := insert_caseII_valid hc hcσ hc'σ hcc' hgap' hl
        have hc'g := mem_grid.1 (hg hc'σ)
        refine ⟨update_mem_grid (hg hcσ) (hc'g l).1 (hc'g l).2, fun hmem => ?_, hcomp, ?_⟩
        · exact hgap' _ hmem hnorm
        · have hl' : l ∈ supp σ := by
            simp only [supp, mem_filter, mem_univ, true_and]
            by_cases h0 : c l = 0
            · exact ⟨c', hc'σ, by omega⟩
            · exact ⟨c, hcσ, h0⟩
          exact supp_insert_update hcσ hl' _
    rw [hIns, card_image_of_injOn, hL]
    intro l hl l' _ h
    by_contra hll
    have := congrFun h l
    simp only at this
    rw [Function.update_self, Function.update_of_ne hll] at this
    simp only [L, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hl
    exact hl this
  · -- case I
    have hcard : (ncst σ).card + 1 = (supp σ).card := by omega
    obtain ⟨j, hjs, hjn⟩ :=
      exists_mem_notMem_of_card_lt_card (by omega : (ncst σ).card < (supp σ).card)
    have htj : t j = b j := coord_eq_base_of_not_ncst hc hσ hjn (top_mem hσ)
    have hc0 : b j ≠ 0 := by
      simp only [supp, mem_filter, mem_univ, true_and] at hjs
      obtain ⟨v, hv, hv0⟩ := hjs
      exact fun h0 => hv0 ((coord_eq_base_of_not_ncst hc hσ hjn hv).trans h0)
    set w1 := Function.update b j (toward (b j))
    set w2 := Function.update t j (away (t j))
    obtain ⟨hv1, hv2⟩ := insert_caseI_valid hc hσ hjn hc0
    have hsupp : supp σ = insert j (ncst σ) := by
      refine (eq_of_subset_of_card_le (insert_subset hjs (ncst_subset_supp σ)) ?_).symm
      rw [card_insert_of_notMem hjn]; omega
    have hbdry : (∀ v ∈ σ, OnB m v) ↔ (b j = m ∨ b j = -m) := by
      constructor
      · intro h
        obtain ⟨i, hi⟩ := h b (base_mem hσ)
        by_cases hij : i = j
        · subst hij; exact hi
        · exfalso
          have hi0 : b i ≠ 0 := by omega
          have : i ∈ supp σ := by
            simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨b, base_mem hσ, hi0⟩
          rw [hsupp, mem_insert] at this
          rcases this with h' | h'
          · exact hij h'
          · rw [mem_ncst_iff hc hσ] at h'
            change t i ≠ b i at h'
            have := hbt i; have := htg i; omega
      · intro h v hv
        exact ⟨j, by rw [coord_eq_base_of_not_ncst hc hσ hjn hv]; exact h⟩
    have hw1 : w1 ∈ Ins m σ := by
      simp only [Ins, mem_filter]
      refine ⟨update_mem_grid (hg (base_mem hσ)) ?_ ?_, fun hmem => ?_,
        fun v hv => Or.inr (hv1 v hv), supp_insert_update (base_mem hσ) hjs _⟩
      · have := hbg j; simp only [toward]; split_ifs <;> omega
      · have := hbg j; simp only [toward]; split_ifs <;> omega
      · have h' : w1 j = b j := coord_eq_base_of_not_ncst hc hσ hjn hmem
        simp only [w1, Function.update_self, toward] at h'
        split_ifs at h' <;> omega
    have hw2 : w2 ∈ Ins m σ ↔ ¬ (b j = m ∨ b j = -m) := by
      constructor
      · intro h hb
        simp only [Ins, mem_filter] at h
        have h' : -m ≤ w2 j ∧ w2 j ≤ m := (mem_grid.1 h.1) j
        simp only [w2, Function.update_self, away, htj] at h'
        split_ifs at h' <;> omega
      · intro hb
        simp only [Ins, mem_filter]
        refine ⟨update_mem_grid (hg (top_mem hσ)) ?_ ?_, fun hmem => ?_,
          fun v hv => Or.inl (hv2 v hv), supp_insert_update (top_mem hσ) hjs _⟩
        · have := hbg j; rw [htj]; simp only [away]; split_ifs <;> omega
        · have := hbg j; rw [htj]; simp only [away]; split_ifs <;> omega
        · have h' : w2 j = b j := coord_eq_base_of_not_ncst hc hσ hjn hmem
          simp only [w2, Function.update_self, away, htj] at h'
          split_ifs at h' <;> omega
    have hsub : Ins m σ ⊆ {w1, w2} := by
      intro w hw
      simp only [Ins, mem_filter] at hw
      obtain ⟨_, hwσ, hwc, hs⟩ := hw
      rcases insert_caseI hc hσ hk hjs hjn hcard hwc hwσ hs with h | h
      · rw [h]; exact mem_insert_self _ _
      · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    have hne : w1 ≠ w2 := by
      intro h
      have h' := congrFun h j
      simp only [w1, w2, Function.update_self, toward, away, htj] at h'
      split_ifs at h' <;> omega
    by_cases hb : b j = m ∨ b j = -m
    · rw [if_pos (hbdry.2 hb)]
      have : Ins m σ = {w1} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hw1, fun w hw => ?_⟩
        rcases mem_insert.1 (hsub hw) with h | h
        · exact h
        · rw [mem_singleton] at h; subst h; exact absurd (hw2.1 hw) (not_not.2 hb)
      rw [this, card_singleton]
    · rw [if_neg (fun h => hb (hbdry.1 h)), add_zero]
      have : Ins m σ = {w1, w2} :=
        Subset.antisymm hsub (insert_subset hw1 (singleton_subset_iff.2 (hw2.2 hb)))
      rw [this, card_pair hne]

end Ins

/-! ### Happy simplices and the graph -/

section Graph
variable (m : ℤ) (lab : Pt n → Lab n)

/-- Happy simplices: `S(σ) ⊆ λ(σ)`. -/
def Happy (σ : Finset (Pt n)) : Prop :=
  σ ⊆ grid n m ∧ σ.Nonempty ∧ IsChain σ ∧ S σ ⊆ σ.image lab

/-- Facet edges `σ ⊂ τ`, `S(τ) ⊆ λ(σ)`. -/
def fE (σ τ : Finset (Pt n)) : Prop := σ ⊆ τ ∧ τ.card = σ.card + 1 ∧ S τ ⊆ σ.image lab

/-- Antipodal edges on the boundary. -/
def aE (σ τ : Finset (Pt n)) : Prop :=
  τ = σ.image Neg.neg ∧ σ.card = (supp σ).card ∧ ∀ v ∈ σ, OnB m v

/-- Adjacency. -/
def Adj' (σ τ : Finset (Pt n)) : Prop := fE lab σ τ ∨ fE lab τ σ ∨ aE m σ τ ∨ aE m τ σ

open Classical in
/-- The happy simplices. -/
def HSet : Finset (Finset (Pt n)) := (grid n m).powerset.filter (Happy m lab)

open Classical in
/-- The neighbours of `σ`. -/
def nbr (σ : Finset (Pt n)) : Finset (Finset (Pt n)) := (HSet m lab).filter (Adj' m lab σ)

theorem mem_HSet {σ : Finset (Pt n)} : σ ∈ HSet m lab ↔ Happy m lab σ := by
  simp only [HSet, mem_filter, mem_powerset, Happy]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_nbr {σ τ : Finset (Pt n)} : τ ∈ nbr m lab σ ↔ Happy m lab τ ∧ Adj' m lab σ τ := by
  simp only [nbr, mem_filter, mem_HSet]

variable {m lab}

theorem Happy.card_bounds {σ : Finset (Pt n)} (h : Happy m lab σ) :
    (supp σ).card ≤ σ.card ∧ σ.card ≤ (supp σ).card + 1 := by
  obtain ⟨_, hne, hc, hS⟩ := h
  refine ⟨?_, chain_card_le_ncst hc hne |>.trans (by
    have := card_le_card (ncst_subset_supp σ); omega)⟩
  rw [← card_S hc]
  exact (card_le_card hS).trans card_image_le

theorem image_lab_eq_S {σ : Finset (Pt n)} (h : Happy m lab σ) (hk : σ.card = (supp σ).card) :
    σ.image lab = S σ := by
  obtain ⟨_, _, hc, hS⟩ := h
  refine (eq_of_subset_of_card_le hS ?_).symm
  rw [card_S hc, ← hk]
  exact card_image_le

theorem neg_mem_grid {m : ℤ} {x : Pt n} (hx : x ∈ grid n m) : -x ∈ grid n m := by
  rw [mem_grid] at hx ⊢
  intro i; have := hx i; simp only [Pi.neg_apply]; omega

theorem onB_neg {x : Pt n} (hx : OnB m x) : OnB m (-x) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, by simp only [Pi.neg_apply]; omega⟩

/-- The antipode of a happy boundary simplex is happy. -/
theorem happy_neg (hanti : ∀ x ∈ grid n m, OnB m x → lab (-x) = compl (lab x))
    {σ : Finset (Pt n)} (h : Happy m lab σ) (hb : ∀ v ∈ σ, OnB m v) :
    Happy m lab (σ.image Neg.neg) := by
  obtain ⟨hg, hne, hc, hS⟩ := h
  refine ⟨?_, hne.image _, chain_neg hc, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact neg_mem_grid (hg hv)
  · rw [S_neg, image_image]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (hS hq)
    exact mem_image.2 ⟨v, hv, by simp [hanti v (hg hv) (hb v hv)]⟩

/-- **Degree two for `|σ| = |S(σ)|`.** -/
theorem card_nbr_A (hm : 0 < m) (hanti : ∀ x ∈ grid n m, OnB m x → lab (-x) = compl (lab x))
    {σ : Finset (Pt n)} (h : Happy m lab σ) (hk : σ.card = (supp σ).card) :
    (nbr m lab σ).card = 2 := by
  classical
  obtain ⟨hg, hne, hc, hS⟩ := h
  have hl := image_lab_eq_S ⟨hg, hne, hc, hS⟩ hk
  set bd := ∀ v ∈ σ, OnB m v
  have hsplit : nbr m lab σ = (Ins m σ).image (fun w => insert w σ) ∪
      (if bd then {σ.image Neg.neg} else ∅) := by
    ext τ
    rw [mem_nbr, mem_union, mem_image]
    constructor
    · rintro ⟨hτ, hadj⟩
      rcases hadj with ⟨hστ, hcard, hSτ⟩ | ⟨hτσ, hcard, hSσ⟩ | ⟨rfl, _, hb⟩ | ⟨hτ', hk', hb⟩
      · left
        obtain ⟨w, hwσ, rfl⟩ := exists_eq_insert_iff.2 ⟨hστ, hcard.symm⟩
        refine ⟨w, ?_, rfl⟩
        simp only [Ins, mem_filter]
        refine ⟨hτ.1 (mem_insert_self _ _), hwσ, fun v hv => hτ.2.2.1 v (mem_insert_of_mem hv) w
          (mem_insert_self _ _), ?_⟩
        rw [← S_image_fst, ← S_image_fst]
        exact image_subset_image (hSτ.trans hl.le)
      · exfalso
        have h1 := card_le_card hSσ
        rw [card_S hc] at h1
        have := card_image_le (s := τ) (f := lab)
        omega
      · right; rw [if_pos hb]; exact mem_singleton_self _
      · right
        have hb' : bd := by
          intro v hv
          rw [hτ'] at hv
          obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
          exact onB_neg (hb u hu)
        rw [if_pos hb', mem_singleton, hτ', neg_neg_image]
    · rintro (⟨w, hw, rfl⟩ | hτ)
      · simp only [Ins, mem_filter] at hw
        obtain ⟨hwg, hwσ, hwc, hs⟩ := hw
        have hSeq : S (insert w σ) = S σ := by
          rw [S_insert w hwc]
          refine union_eq_left.2 fun p hp => ?_
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
          simp only [mem_filter, mem_univ, true_and] at hi
          exfalso; apply hi.2; apply hs
          simp only [supp, mem_filter, mem_univ, true_and]
          exact ⟨w, mem_insert_self _ _, hi.1⟩
        refine ⟨⟨insert_subset hwg hg, insert_nonempty _ _, chain_insert hc hwc, ?_⟩,
          Or.inl ⟨subset_insert _ _, card_insert_of_notMem hwσ, ?_⟩⟩
        · rw [hSeq, ← hl]; exact image_subset_image (subset_insert _ _)
        · rw [hSeq, hl]
      · by_cases hb : bd
        · rw [if_pos hb, mem_singleton] at hτ
          subst hτ
          exact ⟨happy_neg hanti ⟨hg, hne, hc, hS⟩ hb, Or.inr (Or.inr (Or.inl ⟨rfl, hk, hb⟩))⟩
        · rw [if_neg hb] at hτ; exact absurd hτ (notMem_empty _)
  rw [hsplit, card_union_of_disjoint]
  · rw [card_image_of_injOn]
    · have := card_Ins m hm hg hc hne hk
      by_cases hb : bd
      · rw [if_pos hb, card_singleton]; rw [if_pos hb] at this; omega
      · rw [if_neg hb, card_empty]; rw [if_neg hb] at this; omega
    · intro w hw w' hw' hww
      simp only [Ins, coe_filter, Set.mem_ofPred_eq] at hw hw'
      have : w ∈ insert w' σ := by
        have h := mem_insert_self w σ
        simp only at hww
        rwa [hww] at h
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd h hw.2.1
  · rw [disjoint_left]
    intro τ hτ hτ'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hτ
    split_ifs at hτ' with hb
    · rw [mem_singleton] at hτ'
      have h1 := congrArg card hτ'
      simp only [Ins, mem_filter] at hw
      rw [card_insert_of_notMem hw.2.1, card_neg] at h1
      omega
    · exact notMem_empty _ hτ'

end Graph

theorem chain_card_le_supp {τ : Finset (Pt n)} (hc : IsChain τ) (hne : τ.Nonempty) :
    τ.card ≤ (supp τ).card + 1 :=
  (chain_card_le_ncst hc hne).trans (by have := card_le_card (ncst_subset_supp τ); omega)

theorem image_erase_of_injOn {σ : Finset (Pt n)} {f : Pt n → Lab n}
    (hf : Set.InjOn f (σ : Set (Pt n))) {v : Pt n} (hv : v ∈ σ) :
    (σ.erase v).image f = (σ.image f).erase (f v) := by
  classical
  ext p
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨u, ⟨huv, hu⟩, rfl⟩
    exact ⟨fun h => huv (hf hu hv h), u, hu, rfl⟩
  · rintro ⟨hp, u, hu, rfl⟩
    exact ⟨u, ⟨fun h => hp (h ▸ rfl), hu⟩, rfl⟩

section GraphB
variable {m : ℤ} {lab : Pt n → Lab n}

open Classical in
/-- **Degrees for `|σ| = |S(σ)| + 1`:** two, except `1` at `σ = {0}`. -/
theorem card_nbr_B (hm : 0 < m)
    (hno : ∀ x ∈ grid n m, ∀ y ∈ grid n m, Le1 x y → lab y ≠ compl (lab x))
    {σ : Finset (Pt n)} (h : Happy m lab σ) (hk : σ.card = (supp σ).card + 1) :
    (nbr m lab σ).card = if (supp σ).card = 0 then 1 else 2 := by
  obtain ⟨hg, hne, hc, hS⟩ := h
  have hSk : (S σ).card = (supp σ).card := card_S hc
  set D := σ.filter fun v => (σ.erase v).Nonempty ∧ S σ ⊆ (σ.erase v).image lab
  set U := (grid n m).filter fun w =>
    w ∉ σ ∧ (∀ v ∈ σ, Le1 v w ∨ Le1 w v) ∧ S (insert w σ) ⊆ (σ.image lab)
  have hsplit : nbr m lab σ = D.image (σ.erase ·) ∪ U.image (insert · σ) := by
    ext τ
    rw [mem_nbr, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨hτ, hadj⟩
      rcases hadj with ⟨hστ, hcard, hSτ⟩ | ⟨hτσ, hcard, hSσ⟩ | ⟨_, hk', _⟩ | ⟨hτ', hk', _⟩
      · right
        obtain ⟨w, hwσ, rfl⟩ := exists_eq_insert_iff.2 ⟨hστ, hcard.symm⟩
        exact ⟨w, mem_filter.2 ⟨hτ.1 (mem_insert_self _ _), hwσ,
          fun v hv => hτ.2.2.1 v (mem_insert_of_mem hv) w (mem_insert_self _ _), hSτ⟩, rfl⟩
      · left
        have hsd : (σ \ τ).card = 1 := by rw [card_sdiff_of_subset hτσ]; omega
        obtain ⟨v, hv⟩ := card_eq_one.1 hsd
        have hvσ : v ∈ σ := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
        have hτe : τ = σ.erase v := by
          ext u
          rw [mem_erase]
          constructor
          · intro hu
            refine ⟨fun huv => ?_, hτσ hu⟩
            subst huv
            exact (mem_sdiff.1 (hv ▸ mem_singleton_self u)).2 hu
          · rintro ⟨huv, hu⟩
            by_contra hnu
            have : u ∈ σ \ τ := mem_sdiff.2 ⟨hu, hnu⟩
            rw [hv, mem_singleton] at this
            exact huv this
        subst hτe
        exact ⟨v, mem_filter.2 ⟨hvσ, hτ.2.1, hSσ⟩, rfl⟩
      · omega
      · exfalso
        have h1 : σ.card = τ.card := by rw [hτ', card_neg]
        have h2 : supp σ = supp τ := by rw [hτ', supp_neg]
        have h3 : (supp σ).card = (supp τ).card := by rw [h2]
        omega
    · rintro (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨hvσ, hne', hSv⟩ := mem_filter.1 hv
        refine ⟨⟨(erase_subset v σ).trans hg, hne', chain_subset hc (erase_subset v σ),
          (S_mono (erase_subset v σ)).trans hSv⟩, Or.inr (Or.inl ⟨erase_subset v σ, ?_, hSv⟩)⟩
        rw [card_erase_of_mem hvσ]
        have : 0 < σ.card := card_pos.2 hne
        omega
      · obtain ⟨hwg, hwσ, hwc, hSw⟩ := mem_filter.1 hw
        exact ⟨⟨insert_subset hwg hg, insert_nonempty _ _, chain_insert hc hwc,
          hSw.trans (image_subset_image (subset_insert _ _))⟩,
          Or.inl ⟨subset_insert _ _, card_insert_of_notMem hwσ, hSw⟩⟩
  have hdisj : Disjoint (D.image (σ.erase ·)) (U.image (insert · σ)) := by
    rw [disjoint_left]
    intro τ h1 h2
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨w, hw, hτ⟩ := mem_image.1 h2
    have c1 := card_erase_of_mem (mem_filter.1 hv).1
    have c2 := card_insert_of_notMem (mem_filter.1 hw).2.1
    rw [hτ] at c2
    have : 0 < σ.card := card_pos.2 hne
    omega
  have hcardD : (D.image (σ.erase ·)).card = D.card :=
    card_image_of_injOn fun v hv v' hv' h => by
      have hv1 := (mem_filter.1 (mem_coe.1 hv)).1
      have hv1' := (mem_filter.1 (mem_coe.1 hv')).1
      by_contra hvv
      have : v' ∈ σ.erase v := mem_erase.2 ⟨Ne.symm hvv, hv1'⟩
      rw [h] at this
      exact (mem_erase.1 this).1 rfl
  have hcardU : (U.image (insert · σ)).card = U.card :=
    card_image_of_injOn fun w hw w' hw' h => by
      have hw1 := (mem_filter.1 (mem_coe.1 hw)).2.1
      have : w ∈ insert w' σ := h ▸ mem_insert_self w σ
      rcases mem_insert.1 this with h' | h'
      · exact h'
      · exact absurd h' hw1
  rw [hsplit, card_union_of_disjoint hdisj, hcardD, hcardU]
  -- the upward count is controlled by the size of `S (insert w σ)`
  have hUbig : ∀ w ∈ U, (supp σ).card + 1 ≤ (S (insert w σ)).card := fun w hw => by
    obtain ⟨_, hwσ, hwc, _⟩ := mem_filter.1 hw
    have := chain_card_le_supp (chain_insert hc hwc) (insert_nonempty w σ)
    rw [card_insert_of_notMem hwσ, ← card_S (chain_insert hc hwc)] at this
    omega
  by_cases hinj : (σ.image lab).card = σ.card
  · -- injective labels: one new label `ℓ`
    have hlinj : Set.InjOn lab (σ : Set (Pt n)) := injOn_of_card_image_eq hinj
    have hsd : ((σ.image lab) \ S σ).card = 1 := by rw [card_sdiff_of_subset hS]; omega
    obtain ⟨ℓ, hℓ⟩ := card_eq_one.1 hsd
    have hℓmem : ℓ ∈ (σ.image lab) \ S σ := hℓ ▸ mem_singleton_self ℓ
    obtain ⟨hℓl, hℓS⟩ := mem_sdiff.1 hℓmem
    obtain ⟨vℓ, hvℓ, hlvℓ⟩ := mem_image.1 hℓl
    have hlσ : ∀ p ∈ (σ.image lab), p ∉ S σ → p = ℓ := fun p hp hpS => by
      have : p ∈ (σ.image lab) \ S σ := mem_sdiff.2 ⟨hp, hpS⟩
      rwa [hℓ, mem_singleton] at this
    -- the downward facets
    have hD : D = if (supp σ).card = 0 then ∅ else {vℓ} := by
      ext v
      simp only [D, mem_filter]
      constructor
      · rintro ⟨hv, hne', hSv⟩
        have hk0 : (supp σ).card ≠ 0 := by
          intro h0
          obtain ⟨u, hu⟩ := hne'
          have h2 : σ.card = 1 := by omega
          obtain ⟨a, ha⟩ := card_eq_one.1 h2
          have hu' := mem_erase.1 hu
          rw [ha, mem_singleton] at hv hu'
          exact hu'.1 (hu'.2.trans hv.symm)
        rw [if_neg hk0, mem_singleton]
        rw [image_erase_of_injOn hlinj hv] at hSv
        have hlv : lab v ∉ S σ := fun h' => (mem_erase.1 (hSv h')).1 rfl
        exact hlinj hv hvℓ ((hlσ _ (mem_image_of_mem _ hv) hlv).trans hlvℓ.symm)
      · intro hv'
        split_ifs at hv' with hk0
        · exact absurd hv' (notMem_empty _)
        · rw [mem_singleton] at hv'
          subst hv'
          refine ⟨hvℓ, ?_, ?_⟩
          · rw [← card_pos, card_erase_of_mem hvℓ]; omega
          · rw [image_erase_of_injOn hlinj hvℓ]
            intro p hp
            refine mem_erase.2 ⟨fun h' => ?_, hS hp⟩
            rw [h', hlvℓ] at hp
            exact hℓS hp
    -- the new coordinate is outside the support (no complementary pair)
    set j := ℓ.1
    have hj : j ∉ supp σ := by
      intro hjs
      rw [← S_image_fst] at hjs
      obtain ⟨p, hp, hpj⟩ := mem_image.1 hjs
      have hpℓ : p = compl ℓ := by
        have hp2 : p.2 ≠ ℓ.2 := fun h2 => hℓS (by
          have : p = ℓ := Prod.ext hpj h2
          rwa [← this])
        refine Prod.ext (by simpa [compl] using hpj) ?_
        simp only [compl]; cases hp' : p.2 <;> cases hl' : ℓ.2 <;> simp_all
      obtain ⟨u, hu, hlu⟩ := mem_image.1 (hS hp)
      rcases hc u hu vℓ hvℓ with h' | h'
      · exact hno u (hg hu) vℓ (hg hvℓ) h' (by rw [hlvℓ, hlu, hpℓ, compl_compl])
      · exact hno vℓ (hg hvℓ) u (hg hu) h' (by rw [hlvℓ, hlu, hpℓ])
    have hns : ncst σ = supp σ := by
      refine eq_of_subset_of_card_le (ncst_subset_supp σ) ?_
      have := chain_card_le_ncst hc hne; omega
    set sgn : ℤ := if ℓ.2 then 1 else -1
    have hsgn : sgn = 1 ∨ sgn = -1 := by simp only [sgn]; split_ifs <;> simp
    set wℓ := Function.update (top σ hne) j sgn
    have hnew : ∀ w ∈ U, w = wℓ := fun w hw => by
      obtain ⟨_, hwσ, hwc, hSw⟩ := mem_filter.1 hw
      rw [S_insert w hwc] at hSw
      have hbig := hUbig w hw
      rw [S_insert w hwc] at hbig
      have hnewℓ : ∀ i, w i ≠ 0 → i ∉ supp σ → sgnOf w i = ℓ := fun i hi0 his =>
        hlσ _ (hSw (mem_union_right _ (mem_image.2 ⟨i, by simp [hi0, his], rfl⟩)))
          fun h' => his (by have := fst_mem_supp h'; simpa [sgnOf] using this)
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 ∧ i ∉ supp σ := by
        by_contra hnone
        push Not at hnone
        have : (univ.filter fun i => w i ≠ 0 ∧ i ∉ supp σ) = ∅ := by
          ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro h0 h1; exact h1 (hnone i h0)
        rw [this, image_empty, union_empty] at hbig
        omega
      have hij : i = j := congrArg Prod.fst (hnewℓ i hi.1 hi.2)
      subst hij
      have hzero : ∀ i', i' ∉ supp σ → i' ≠ ℓ.1 → w i' = 0 := fun i' hi' hne' => by
        by_contra h0
        have := hnewℓ i' h0 hi'
        exact hne' (congrArg Prod.fst this)
      obtain ⟨hweq, hw1⟩ := insert_new hc hne hns hj hwc hi.1 hzero
      rw [hweq]
      congr 1
      have := hnewℓ _ hi.1 hi.2
      simp only [sgnOf, sgn] at this ⊢
      rw [← this]
      rcases hw1 with h1 | h1 <;> simp [h1]
    have hwℓU : wℓ ∈ U := by
      have htg := mem_grid.1 (hg (top_mem hne))
      have hvalid := insert_new_valid hc hne hj hsgn
      have hwσ : wℓ ∉ σ := fun hmem => by
        have := coord_zero_of_not_supp hj hmem
        simp only [wℓ, Function.update_self] at this
        rcases hsgn with h1 | h1 <;> omega
      refine mem_filter.2 ⟨update_mem_grid (hg (top_mem hne)) (by rcases hsgn with h1 | h1 <;>
          omega)
        (by rcases hsgn with h1 | h1 <;> omega), hwσ, fun v hv => Or.inl (hvalid v hv), ?_⟩
      rw [S_insert wℓ fun v hv => Or.inl (hvalid v hv)]
      refine union_subset hS fun p hp => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      simp only [mem_filter, mem_univ, true_and] at hi
      have hij : i = j := by
        by_contra hij
        simp only [wℓ, Function.update_of_ne hij] at hi
        exact hi.2 (by
          simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨_, top_mem hne, hi.1⟩)
      subst hij
      have : sgnOf wℓ ℓ.1 = ℓ := by
        refine Prod.ext rfl ?_
        change decide (0 < Function.update (top σ hne) j sgn j) = ℓ.2
        rw [Function.update_self]
        cases h' : ℓ.2 <;> simp [sgn, h']
      rw [this]; exact hℓl
    have hU : U = {wℓ} := eq_singleton_iff_unique_mem.2 ⟨hwℓU, hnew⟩
    rw [hD, hU, card_singleton]
    split_ifs <;> simp
  · -- a duplicated label: two facets, nothing upward
    have hlσk : (σ.image lab).card = (supp σ).card := by
      have h1 : (σ.image lab).card < σ.card := lt_of_le_of_ne card_image_le hinj
      have h2 := card_le_card hS
      omega
    have hlσS : (σ.image lab) = S σ := (eq_of_subset_of_card_le hS (by omega)).symm
    have hU : U = ∅ := by
      ext w
      simp only [notMem_empty, iff_false]
      intro hw
      have h1 := hUbig w hw
      have h2 := card_le_card (mem_filter.1 hw).2.2.2
      omega
    obtain ⟨u, hu, v, hv, huv, hl⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (t := (σ.image lab)) (by omega) fun x hx =>
          mem_image_of_mem lab hx
    have hk0 : (supp σ).card ≠ 0 := by
      intro h0
      have : (σ.image lab).card ≠ 0 := (card_pos.2 (hne.image _)).ne'
      omega
    have hinj' : Set.InjOn lab ((σ.erase u : Finset (Pt n)) : Set (Pt n)) := by
      refine injOn_of_card_image_eq ?_
      refine le_antisymm card_image_le ?_
      have hsub : (σ.image lab) ⊆ (σ.erase u).image lab := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        by_cases hxu : x = u
        · subst hxu; exact mem_image.2 ⟨v, mem_erase.2 ⟨Ne.symm huv, hv⟩, hl.symm⟩
        · exact mem_image_of_mem _ (mem_erase.2 ⟨hxu, hx⟩)
      have := card_le_card hsub
      rw [card_erase_of_mem hu]
      omega
    have hD : D = {u, v} := by
      ext x
      simp only [D, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, _, hSx⟩
        by_contra hxuv
        push Not at hxuv
        have hlx : lab x ∈ (σ.erase x).image lab := hSx (hlσS ▸ mem_image_of_mem lab hx)
        obtain ⟨x', hx', hlx'⟩ := mem_image.1 hlx
        obtain ⟨hx'x, hx'σ⟩ := mem_erase.1 hx'
        by_cases hx'u : x' = u
        · subst hx'u
          exact hxuv.2 (hinj' (mem_erase.2 ⟨hxuv.1, hx⟩) (mem_erase.2 ⟨Ne.symm huv, hv⟩)
            (by rw [← hlx', hl]))
        · exact hx'x (hinj' (mem_erase.2 ⟨hx'u, hx'σ⟩) (mem_erase.2 ⟨hxuv.1, hx⟩) hlx')
      · rintro (rfl | rfl)
        · refine ⟨hu, ⟨v, mem_erase.2 ⟨Ne.symm huv, hv⟩⟩, fun p hp => ?_⟩
          rw [← hlσS] at hp
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          by_cases hyx : y = x
          · subst hyx; exact mem_image.2 ⟨v, mem_erase.2 ⟨Ne.symm huv, hv⟩, hl.symm⟩
          · exact mem_image_of_mem _ (mem_erase.2 ⟨hyx, hy⟩)
        · refine ⟨hv, ⟨u, mem_erase.2 ⟨huv, hu⟩⟩, fun p hp => ?_⟩
          rw [← hlσS] at hp
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
          by_cases hyx : y = x
          · subst hyx; exact mem_image.2 ⟨u, mem_erase.2 ⟨huv, hu⟩, hl⟩
          · exact mem_image_of_mem _ (mem_erase.2 ⟨hyx, hy⟩)
    rw [hD, hU, card_pair huv, card_empty, if_neg hk0]

end GraphB

/-! ### Tucker's lemma -/

section Tucker
variable {m : ℤ} {lab : Pt n → Lab n}

theorem adj'_symm {σ τ : Finset (Pt n)} (h : Adj' m lab σ τ) : Adj' m lab τ σ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem not_adj'_self (hm : 0 < m) {σ : Finset (Pt n)} (hσ : Happy m lab σ) :
    ¬ Adj' m lab σ σ := by
  rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, hb⟩ | ⟨h, _, hb⟩) <;> try omega
  all_goals
    obtain ⟨v, hv⟩ := hσ.2.1
    have hv' : -v ∈ σ := by rw [h]; exact mem_image_of_mem _ hv
    have hv0 : v = 0 := by
      funext i
      rcases hσ.2.2.1 v hv (-v) hv' with h1 | h1 <;> have := h1 i <;>
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢ <;> omega
    obtain ⟨i, hi⟩ := hb v hv
    rw [hv0] at hi
    simp only [Pi.zero_apply] at hi
    omega

open Classical in
theorem card_nbr (hm : 0 < m) (hanti : ∀ x ∈ grid n m, OnB m x → lab (-x) = compl (lab x))
    (hno : ∀ x ∈ grid n m, ∀ y ∈ grid n m, Le1 x y → lab y ≠ compl (lab x))
    {σ : Finset (Pt n)} (h : Happy m lab σ) :
    (nbr m lab σ).card = if (supp σ).card = 0 then 1 else 2 := by
  obtain ⟨h1, h2⟩ := h.card_bounds
  by_cases hk : σ.card = (supp σ).card
  · rw [card_nbr_A hm hanti h hk, if_neg]
    have := card_pos.2 h.2.1; omega
  · exact card_nbr_B hm hno h (by omega)

theorem eq_zero_of_supp {σ : Finset (Pt n)} (hne : σ.Nonempty) (h : (supp σ).card = 0) :
    σ = {0} := by
  rw [card_eq_zero] at h
  refine eq_singleton_iff_unique_mem.2 ⟨?_, fun v hv => funext fun i =>
    coord_zero_of_not_supp (by rw [h]; exact notMem_empty i) hv⟩
  obtain ⟨v, hv⟩ := hne
  have : v = 0 := funext fun i => coord_zero_of_not_supp (by rw [h]; exact notMem_empty i) hv
  rwa [← this]

/-- **Tucker's lemma.** An antipodal labelling of the boundary of `G_m` has a complementary
`≼`-edge. -/
theorem tucker (hm : 0 < m) (hanti : ∀ x ∈ grid n m, OnB m x → lab (-x) = compl (lab x)) :
    ∃ x ∈ grid n m, ∃ y ∈ grid n m, Le1 x y ∧ lab y = compl (lab x) := by
  classical
  by_contra hcon
  push Not at hcon
  have hno : ∀ x ∈ grid n m, ∀ y ∈ grid n m, Le1 x y → lab y ≠ compl (lab x) := hcon
  let V := {σ // σ ∈ HSet m lab}
  let G : SimpleGraph V :=
    { Adj := fun a b => Adj' m lab a.1 b.1
      symm := ⟨fun _ _ h => adj'_symm h⟩
      loopless := ⟨fun a h => not_adj'_self hm ((mem_HSet m lab).1 a.2) h⟩ }
  have hdeg : ∀ a : V, G.degree a = (nbr m lab a.1).card := fun a => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext τ
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, nbr]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
    · rintro ⟨hτ, hadj⟩; exact ⟨⟨τ, hτ⟩, hadj, rfl⟩
  have h0 : ({0} : Finset (Pt n)) ∈ HSet m lab := by
    rw [mem_HSet]
    refine ⟨?_, singleton_nonempty _, ?_, ?_⟩
    · rw [singleton_subset_iff, mem_grid]; intro i; simp; omega
    · intro x hx y hy; rw [mem_singleton] at hx hy; subst hx hy; exact Or.inl (le1_refl _)
    · intro p hp; obtain ⟨v, hv, i, h0, _⟩ := mem_S.1 hp
      rw [mem_singleton] at hv; subst hv; exact absurd rfl h0
  have hodd : (univ.filter fun a : V => Odd (G.degree a)) = {⟨{0}, h0⟩} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [hdeg, card_nbr hm hanti hno ((mem_HSet m lab).1 a.2)]
    constructor
    · intro h
      split_ifs at h with hk
      · exact Subtype.ext (eq_zero_of_supp ((mem_HSet m lab).1 a.2).2.1 hk)
      · exact absurd h (by decide)
    · rintro rfl
      rw [if_pos]
      · decide
      · rw [card_eq_zero]
        ext i
        simp [supp]
  have := G.even_card_odd_degree_vertices
  rw [hodd, card_singleton] at this
  exact absurd this (by decide)

end Tucker

end QuantumOutputControl.Topology.BorsukUlam
