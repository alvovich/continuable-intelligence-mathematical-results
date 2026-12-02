import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# Tucker's lemma

Pure finite combinatorics on the grid `G_m = {x : Fin n → ℤ | ∀ i, |x i| ≤ m}`.
`x ≼ y` (`Le1 x y`) means that `y` arises from `x` by moving some coordinates one step away from
`0`. Finite sets pairwise comparable under `≼` are the simplices of the Kuhn triangulation of every
orthant cell; the triangulation is antipodally symmetric.

**Tucker's lemma.** If `λ : G_m → {±1, …, ±n}` is antipodal on the boundary, two `≼`-comparable
grid points carry complementary labels. Proof of Freund and Todd (Matoušek, *Using the
Borsuk–Ulam theorem*, §2.3): the graph of happy simplices has exactly one vertex of odd degree.
-/

noncomputable section
open Finset

namespace QuantumOutputControl.Topology.BorsukUlam

/-- Grid points. -/
abbrev Pt (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

/-- `x ≼ y`: every coordinate stays or moves one step away from `0`. -/
def Le1 (x y : Pt n) : Prop :=
  ∀ i, y i = x i ∨ (0 ≤ x i ∧ y i = x i + 1) ∨ (x i ≤ 0 ∧ y i = x i - 1)

/-- `‖x‖₁`. -/
def absNorm (x : Pt n) : ℤ := ∑ i, |x i|

theorem le1_refl (x : Pt n) : Le1 x x := fun _ => Or.inl rfl

theorem le1_abs {x y : Pt n} (h : Le1 x y) (i : Fin n) :
    (y i = x i) ∨ (y i ≠ x i ∧ |y i| = |x i| + 1) := by
  rcases h i with h1 | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl h1
  · right; refine ⟨by omega, ?_⟩
    rw [h1, abs_of_nonneg h0, abs_of_nonneg (by omega)]
  · right; refine ⟨by omega, ?_⟩
    rw [h1, abs_of_nonpos h0, abs_of_nonpos (by omega)]; omega

/-- `‖y‖₁ = ‖x‖₁ + #{i | y i ≠ x i}` along `≼`. -/
theorem absNorm_of_le1 {x y : Pt n} (h : Le1 x y) :
    absNorm y = absNorm x + (univ.filter fun i => y i ≠ x i).card := by
  rw [absNorm, absNorm, card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le1_abs h i with h1 | ⟨h1, h2⟩
  · simp [h1]
  · simp [h1, h2]

theorem absNorm_le_of_le1 {x y : Pt n} (h : Le1 x y) : absNorm x ≤ absNorm y := by
  rw [absNorm_of_le1 h]; omega

theorem eq_of_le1_of_absNorm_le {x y : Pt n} (h : Le1 x y) (hn : absNorm y ≤ absNorm x) :
    x = y := by
  rw [absNorm_of_le1 h] at hn
  have h0 : (univ.filter fun i => y i ≠ x i).card = 0 := by omega
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  funext i
  have := h0 (mem_univ i)
  exact (not_not.1 this).symm

theorem le1_antisymm {x y : Pt n} (h : Le1 x y) (h' : Le1 y x) : x = y :=
  eq_of_le1_of_absNorm_le h (absNorm_le_of_le1 h')

/-- Pairwise comparable finite sets: the simplices of the triangulation. -/
def IsChain (σ : Finset (Pt n)) : Prop := ∀ x ∈ σ, ∀ y ∈ σ, Le1 x y ∨ Le1 y x

theorem chain_le1_of_absNorm_le {σ : Finset (Pt n)} (hσ : IsChain σ) {x y : Pt n}
    (hx : x ∈ σ) (hy : y ∈ σ) (h : absNorm x ≤ absNorm y) : Le1 x y := by
  rcases hσ x hx y hy with h1 | h1
  · exact h1
  · have := eq_of_le1_of_absNorm_le h1 h
    subst this; exact le1_refl _

theorem chain_injOn_absNorm {σ : Finset (Pt n)} (hσ : IsChain σ) :
    Set.InjOn absNorm (σ : Set (Pt n)) := fun _ hx _ hy h =>
  eq_of_le1_of_absNorm_le (chain_le1_of_absNorm_le hσ hx hy h.le) h.ge

theorem chain_subset {σ τ : Finset (Pt n)} (hτ : IsChain τ) (h : σ ⊆ τ) : IsChain σ :=
  fun x hx y hy => hτ x (h hx) y (h hy)

/-- The vertex of least norm. -/
def base (σ : Finset (Pt n)) (hσ : σ.Nonempty) : Pt n :=
  (σ.exists_min_image absNorm hσ).choose

/-- The vertex of greatest norm. -/
def top (σ : Finset (Pt n)) (hσ : σ.Nonempty) : Pt n :=
  (σ.exists_max_image absNorm hσ).choose

theorem base_mem {σ : Finset (Pt n)} (hσ : σ.Nonempty) : base σ hσ ∈ σ :=
  (σ.exists_min_image absNorm hσ).choose_spec.1

theorem top_mem {σ : Finset (Pt n)} (hσ : σ.Nonempty) : top σ hσ ∈ σ :=
  (σ.exists_max_image absNorm hσ).choose_spec.1

theorem base_le1 {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) {v : Pt n} (hv : v ∈ σ) :
    Le1 (base σ hσ) v :=
  chain_le1_of_absNorm_le hc (base_mem hσ) hv ((σ.exists_min_image absNorm hσ).choose_spec.2 v hv)

theorem le1_top {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) {v : Pt n} (hv : v ∈ σ) :
    Le1 v (top σ hσ) :=
  chain_le1_of_absNorm_le hc hv (top_mem hσ) ((σ.exists_max_image absNorm hσ).choose_spec.2 v hv)

/-- Coordinates that are nonzero somewhere on `σ`. -/
def supp (σ : Finset (Pt n)) : Finset (Fin n) := univ.filter fun i => ∃ v ∈ σ, v i ≠ 0

/-- `|σ| ≤ #supp σ + 1` for a chain. -/
theorem chain_card_le {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) :
    σ.card ≤ (supp σ).card + 1 := by
  set b := base σ hσ
  set t := top σ hσ
  have hbt : Le1 b t := base_le1 hc hσ (top_mem hσ)
  have hD : (univ.filter fun i => t i ≠ b i) ⊆ supp σ := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [supp, mem_filter, mem_univ, true_and]
    refine ⟨t, top_mem hσ, fun h0 => ?_⟩
    rcases le1_abs hbt i with h1 | ⟨_, h2⟩
    · exact hi h1
    · rw [h0] at h2; simp at h2; have := abs_nonneg (b i); omega
  have hnorm := absNorm_of_le1 hbt
  have himg : σ.image absNorm ⊆ Icc (absNorm b) (absNorm t) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
    exact mem_Icc.2 ⟨absNorm_le_of_le1 (base_le1 hc hσ hv), absNorm_le_of_le1 (le1_top hc hσ hv)⟩
  have h1 := card_le_card himg
  rw [card_image_of_injOn (chain_injOn_absNorm hc), Int.card_Icc] at h1
  have h2 := card_le_card hD
  omega

/-! ### Grid, non-constant coordinates, insertion -/

/-- The grid `G_m`. -/
def grid (n : ℕ) (m : ℤ) : Finset (Pt n) := Fintype.piFinset fun _ => Icc (-m) m

theorem mem_grid {m : ℤ} {x : Pt n} : x ∈ grid n m ↔ ∀ i, -m ≤ x i ∧ x i ≤ m := by
  simp [grid, Fintype.mem_piFinset]

/-- Coordinates on which `σ` is not constant. -/
def ncst (σ : Finset (Pt n)) : Finset (Fin n) := univ.filter fun i => ∃ v ∈ σ, ∃ w ∈ σ, v i ≠ w i

theorem ncst_subset_supp (σ : Finset (Pt n)) : ncst σ ⊆ supp σ := by
  intro i hi
  simp only [ncst, supp, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨v, hv, w, hw, h⟩ := hi
  by_cases h0 : v i = 0
  · exact ⟨w, hw, fun h1 => h (h0.trans h1.symm)⟩
  · exact ⟨v, hv, h0⟩

theorem supp_mono {σ τ : Finset (Pt n)} (h : σ ⊆ τ) : supp σ ⊆ supp τ := by
  intro i hi
  simp only [supp, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨v, hv, h0⟩ := hi
  exact ⟨v, h hv, h0⟩

/-- `|σ| ≤ #ncst σ + 1` for a chain. -/
theorem chain_card_le_ncst {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) :
    σ.card ≤ (ncst σ).card + 1 := by
  set b := base σ hσ
  set t := top σ hσ
  have hbt : Le1 b t := base_le1 hc hσ (top_mem hσ)
  have hD : (univ.filter fun i => t i ≠ b i) ⊆ ncst σ := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [ncst, mem_filter, mem_univ, true_and]
    exact ⟨t, top_mem hσ, b, base_mem hσ, hi⟩
  have hnorm := absNorm_of_le1 hbt
  have himg : σ.image absNorm ⊆ Icc (absNorm b) (absNorm t) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
    exact mem_Icc.2 ⟨absNorm_le_of_le1 (base_le1 hc hσ hv), absNorm_le_of_le1 (le1_top hc hσ hv)⟩
  have h1 := card_le_card himg
  rw [card_image_of_injOn (chain_injOn_absNorm hc), Int.card_Icc] at h1
  have h2 := card_le_card hD
  omega

/-- In a chain every coordinate takes the base value or the top value. -/
theorem chain_coord {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) {v : Pt n} (hv : v ∈ σ)
    (i : Fin n) : v i = base σ hσ i ∨ v i = top σ hσ i := by
  have h1 := base_le1 hc hσ hv i
  have h2 := le1_top hc hσ hv i
  have h3 := base_le1 hc hσ (top_mem hσ) i
  omega

/-- Insertion keeps a chain when the new point is comparable with every vertex. -/
theorem chain_insert {σ : Finset (Pt n)} (hc : IsChain σ) {w : Pt n}
    (hw : ∀ v ∈ σ, Le1 v w ∨ Le1 w v) : IsChain (insert w σ) := by
  intro x hx y hy
  rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
  · subst hx' hy'; exact Or.inl (le1_refl _)
  · subst hx'; exact (hw y hy').symm
  · subst hy'; exact hw x hx'
  · exact hc x hx' y hy'

/-- Coordinatewise interpolation between two upper bounds stays an upper bound. -/
theorem le1_of_between {v c c' w : Pt n} (h1 : Le1 v c) (h2 : Le1 v c')
    (hw : ∀ i, w i = c i ∨ w i = c' i) : Le1 v w := fun i => by
  rcases hw i with h | h <;> rw [h]
  · exact h1 i
  · exact h2 i

/-- Coordinatewise interpolation between two lower bounds stays a lower bound. -/
theorem le1_of_between' {u c c' w : Pt n} (h1 : Le1 c u) (h2 : Le1 c' u)
    (hw : ∀ i, w i = c i ∨ w i = c' i) : Le1 w u := fun i => by
  rcases hw i with h | h <;> rw [h]
  · exact h1 i
  · exact h2 i

theorem mem_ncst_iff {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) (i : Fin n) :
    i ∈ ncst σ ↔ top σ hσ i ≠ base σ hσ i := by
  simp only [ncst, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, w, hw, h⟩ h'
    rcases chain_coord hc hσ hv i with h1 | h1 <;> rcases chain_coord hc hσ hw i with h2 | h2 <;>
      simp_all
  · intro h
    exact ⟨top σ hσ, top_mem hσ, base σ hσ, base_mem hσ, h⟩

theorem coord_eq_base_of_not_ncst {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) {i : Fin n}
    (hi : i ∉ ncst σ) {v : Pt n} (hv : v ∈ σ) : v i = base σ hσ i := by
  rw [mem_ncst_iff hc hσ, not_not] at hi
  rcases chain_coord hc hσ hv i with h | h
  · exact h
  · rw [h, hi]

theorem coord_zero_of_not_supp {σ : Finset (Pt n)} {i : Fin n} (hi : i ∉ supp σ) {v : Pt n}
    (hv : v ∈ σ) : v i = 0 := by
  simp only [supp, mem_filter, mem_univ, true_and, not_exists, not_and, not_not] at hi
  exact hi v hv

theorem absNorm_top {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) :
    absNorm (top σ hσ) = absNorm (base σ hσ) + (ncst σ).card := by
  have : (univ.filter fun i => top σ hσ i ≠ base σ hσ i) = ncst σ := by
    ext i; rw [mem_ncst_iff hc hσ]; simp
  rw [absNorm_of_le1 (base_le1 hc hσ (top_mem hσ)), this]

/-- One step away from `0`. -/
def away (a : ℤ) : ℤ := if 0 < a then a + 1 else a - 1

/-- One step toward `0`. -/
def toward (a : ℤ) : ℤ := if 0 < a then a - 1 else a + 1

/-! #### Upward insertion, `|σ| = |supp σ|`, base and top differ in all but one support coordinate
    -/

theorem insert_caseI {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty)
    (hk : σ.card = (supp σ).card) {j : Fin n} (hjs : j ∈ supp σ) (hjn : j ∉ ncst σ)
    (hcard : (ncst σ).card + 1 = (supp σ).card) {w : Pt n} (hw : ∀ v ∈ σ, Le1 v w ∨ Le1 w v)
    (hwσ : w ∉ σ) (hs : supp (insert w σ) ⊆ supp σ) :
    w = Function.update (base σ hσ) j (toward (base σ hσ j)) ∨
      w = Function.update (top σ hσ) j (away (top σ hσ j)) := by
  set b := base σ hσ
  set t := top σ hσ
  have hsupp : supp σ = insert j (ncst σ) := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset hjs (ncst_subset_supp σ)
    · rw [card_insert_of_notMem hjn]; omega
  have hc0 : b j ≠ 0 := by
    intro h0
    simp only [supp, mem_filter, mem_univ, true_and] at hjs
    obtain ⟨v, hv, hv0⟩ := hjs
    exact hv0 ((coord_eq_base_of_not_ncst hc hσ hjn hv).trans h0)
  have htj : t j = b j := coord_eq_base_of_not_ncst hc hσ hjn (top_mem hσ)
  -- the new point moves the coordinate `j`
  have hwj : w j ≠ b j := by
    intro hwj
    have hτc : IsChain (insert w σ) := chain_insert hc hw
    have hsub : ncst (insert w σ) ⊆ (supp σ).erase j := by
      intro i hi
      refine mem_erase.2 ⟨?_, hs (ncst_subset_supp _ hi)⟩
      rintro rfl
      simp only [ncst, mem_filter, mem_univ, true_and] at hi
      obtain ⟨x, hx, y, hy, hxy⟩ := hi
      have hval : ∀ z ∈ insert w σ, z i = b i := fun z hz => by
        rcases mem_insert.1 hz with rfl | hz
        · exact hwj
        · exact coord_eq_base_of_not_ncst hc hσ hjn hz
      exact hxy ((hval x hx).trans (hval y hy).symm)
    have h1 := chain_card_le_ncst hτc (insert_nonempty w σ)
    have h2 := card_le_card hsub
    rw [card_insert_of_notMem hwσ, card_erase_of_mem hjs] at *
    omega
  have hzero : ∀ i, i ≠ j → i ∉ ncst σ → b i = 0 ∧ t i = 0 ∧ w i = 0 := fun i hij hin => by
    have hni : i ∉ supp σ := by rw [hsupp]; simp [hij, hin]
    refine ⟨coord_zero_of_not_supp hni (base_mem hσ), coord_zero_of_not_supp hni (top_mem hσ), ?_⟩
    by_contra h0
    apply hni
    apply hs
    simp only [supp, mem_filter, mem_univ, true_and]
    exact ⟨w, mem_insert_self _ _, h0⟩
  have hbt : Le1 b t := base_le1 hc hσ (top_mem hσ)
  rcases hw b (base_mem hσ) with hbw | hwb
  · -- `w` lies above the whole chain
    right
    have htw : Le1 t w := by
      rcases hw t (top_mem hσ) with h | h
      · exact h
      · exfalso; have h1 := h j; have h2 := hbw j; rw [htj] at h1; omega
    funext i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, htj]
      have := hbw i
      simp only [away]; split_ifs <;> omega
    · rw [Function.update_of_ne hij]
      by_cases hin : i ∈ ncst σ
      · rw [mem_ncst_iff hc hσ] at hin
        change t i ≠ b i at hin
        have h1 := hbw i; have h2 := htw i; have h3 := hbt i
        omega
      · obtain ⟨_, h2, h3⟩ := hzero i hij hin
        rw [h2, h3]
  · -- `w` lies below the whole chain
    left
    have hwt : Le1 w t := by
      rcases hw t (top_mem hσ) with h | h
      · exfalso; have h1 := h j; have h2 := hwb j; rw [htj] at h1; omega
      · exact h
    funext i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have := hwb i
      simp only [toward]; split_ifs <;> omega
    · rw [Function.update_of_ne hij]
      by_cases hin : i ∈ ncst σ
      · rw [mem_ncst_iff hc hσ] at hin
        change t i ≠ b i at hin
        have h1 := hwb i; have h2 := hwt i; have h3 := hbt i
        omega
      · obtain ⟨h1, _, h3⟩ := hzero i hij hin
        rw [h1, h3]

/-! #### Upward insertion, base and top differ in every support coordinate -/

/-- The norms of a chain with `|σ| = #ncst σ` miss exactly one value, strictly inside. -/
theorem gap_exists {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty)
    (hk : σ.card = (ncst σ).card) :
    ∃ c ∈ σ, ∃ c' ∈ σ, absNorm c' = absNorm c + 2 ∧ (∀ v ∈ σ, absNorm v ≠ absNorm c + 1) ∧
      ∀ z, absNorm (base σ hσ) ≤ z → z ≤ absNorm (top σ hσ) → (∀ v ∈ σ, absNorm v ≠ z) →
        z = absNorm c + 1 := by
  set b := base σ hσ
  set t := top σ hσ
  have hnt : absNorm t = absNorm b + (ncst σ).card := absNorm_top hc hσ
  set I := Icc (absNorm b) (absNorm t)
  set M := σ.image absNorm
  have hMI : M ⊆ I := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
    exact mem_Icc.2 ⟨absNorm_le_of_le1 (base_le1 hc hσ hv), absNorm_le_of_le1 (le1_top hc hσ hv)⟩
  have hcardM : M.card = (ncst σ).card := by
    rw [card_image_of_injOn (chain_injOn_absNorm hc), hk]
  have hcardI : I.card = (ncst σ).card + 1 := by
    rw [Int.card_Icc, hnt]; omega
  have hsd : (I \ M).card = 1 := by
    rw [card_sdiff_of_subset hMI]; omega
  obtain ⟨g, hg⟩ := card_eq_one.1 hsd
  have hgI : g ∈ I \ M := by rw [hg]; exact mem_singleton_self g
  rw [mem_sdiff] at hgI
  obtain ⟨hgI, hgM⟩ := hgI
  have hgb : g ≠ absNorm b := fun h => hgM (mem_image.2 ⟨b, base_mem hσ, h.symm⟩)
  have hgt : g ≠ absNorm t := fun h => hgM (mem_image.2 ⟨t, top_mem hσ, h.symm⟩)
  rw [mem_Icc] at hgI
  have hin : ∀ z ∈ I, z ≠ g → z ∈ M := fun z hz hzg => by
    by_contra hzM
    have : z ∈ I \ M := mem_sdiff.2 ⟨hz, hzM⟩
    rw [hg, mem_singleton] at this
    exact hzg this
  obtain ⟨c, hc1, hc2⟩ := mem_image.1 (hin (g - 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega))
  obtain ⟨c', hc1', hc2'⟩ := mem_image.1 (hin (g + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega))
  refine ⟨c, hc1, c', hc1', by omega, fun v hv h => hgM (mem_image.2 ⟨v, hv, by omega⟩),
    fun z hz1 hz2 hz3 => ?_⟩
  by_contra hzg
  obtain ⟨v, hv, hvz⟩ := mem_image.1 (hin z (mem_Icc.2 ⟨hz1, hz2⟩) (by omega))
  exact hz3 v hv hvz

theorem insert_caseII {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty)
    (hns : ncst σ = supp σ) {c c' : Pt n} (hcσ : c ∈ σ) (hc'σ : c' ∈ σ)
    (hcc' : absNorm c' = absNorm c + 2)
    (hgap : ∀ z, absNorm (base σ hσ) ≤ z → z ≤ absNorm (top σ hσ) → (∀ v ∈ σ, absNorm v ≠ z) →
      z = absNorm c + 1)
    {w : Pt n} (hw : ∀ v ∈ σ, Le1 v w ∨ Le1 w v) (hwσ : w ∉ σ)
    (hs : supp (insert w σ) ⊆ supp σ) :
    ∃ l, c' l ≠ c l ∧ w = Function.update c l (c' l) := by
  set b := base σ hσ
  set t := top σ hσ
  have hbt : Le1 b t := base_le1 hc hσ (top_mem hσ)
  have hns' : ∀ i, b i ≠ 0 → t i ≠ b i := fun i hi => by
    have : i ∈ supp σ := by
      simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨b, base_mem hσ, hi⟩
    rw [← hns, mem_ncst_iff hc hσ] at this
    exact this
  have hnsT : ∀ i, t i ≠ 0 → t i ≠ b i := fun i hi => by
    have : i ∈ supp σ := by
      simp only [supp, mem_filter, mem_univ, true_and]; exact ⟨t, top_mem hσ, hi⟩
    rw [← hns, mem_ncst_iff hc hσ] at this
    exact this
  have hbw : Le1 b w := by
    rcases hw b (base_mem hσ) with h | h
    · exact h
    · exfalso
      have hne : w ≠ b := fun h' => hwσ (h' ▸ base_mem hσ)
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ b i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have h1 := h i
      have hbi : b i ≠ 0 := by omega
      have h2 := hns' i hbi
      have h3 := hbt i
      rcases hw t (top_mem hσ) with h4 | h4
      · have := h4 i; omega
      · have := h4 i; omega
  have hwt : Le1 w t := by
    rcases hw t (top_mem hσ) with h | h
    · exfalso
      have hne : w ≠ t := fun h' => hwσ (h' ▸ top_mem hσ)
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ t i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have h1 := h i
      have h3 := hbt i
      have h4 := hbw i
      by_cases hti : t i = 0
      · have hwi : w i ≠ 0 := by omega
        have hmem : i ∈ supp σ := hs (by
          simp only [supp, mem_filter, mem_univ, true_and]
          exact ⟨w, mem_insert_self _ _, hwi⟩)
        rw [← hns, mem_ncst_iff hc hσ] at hmem
        change t i ≠ b i at hmem
        omega
      · have h2 := hnsT i hti
        omega
    · exact h
  have hnorm : absNorm w = absNorm c + 1 :=
    hgap _ (absNorm_le_of_le1 hbw) (absNorm_le_of_le1 hwt) fun v hv h =>
      hwσ (by
        rcases hw v hv with h' | h'
        · rw [← eq_of_le1_of_absNorm_le h' h.ge]; exact hv
        · rw [eq_of_le1_of_absNorm_le h' h.le]; exact hv)
  have hcw : Le1 c w := by
    rcases hw c hcσ with h | h
    · exact h
    · have := absNorm_le_of_le1 h; omega
  have hwc' : Le1 w c' := by
    rcases hw c' hc'σ with h | h
    · have := absNorm_le_of_le1 h; omega
    · exact h
  have hcc'' : Le1 c c' := chain_le1_of_absNorm_le hc hcσ hc'σ (by omega)
  have h1 := absNorm_of_le1 hcw
  rw [hnorm] at h1
  have hone : (univ.filter fun i => w i ≠ c i).card = 1 := by omega
  obtain ⟨l, hl⟩ := card_eq_one.1 hone
  have hoth : ∀ i, i ≠ l → w i = c i := fun i hil => by
    by_contra h'
    have : i ∈ univ.filter fun i => w i ≠ c i := by simp [h']
    rw [hl, mem_singleton] at this
    exact hil this
  have hwl : w l ≠ c l := by
    have : l ∈ univ.filter fun i => w i ≠ c i := by rw [hl]; exact mem_singleton_self l
    simpa using this
  have a1 := hcw l; have a2 := hwc' l; have a3 := hcc'' l
  have hcl : c' l ≠ c l := by omega
  refine ⟨l, hcl, funext fun i => ?_⟩
  by_cases hil : i = l
  · subst hil; rw [Function.update_self]; omega
  · rw [Function.update_of_ne hil, hoth i hil]

/-- The two insertions of case II are genuine. -/
theorem insert_caseII_valid {σ : Finset (Pt n)} (hc : IsChain σ) {c c' : Pt n} (hcσ : c ∈ σ)
    (hc'σ : c' ∈ σ) (hcc' : absNorm c' = absNorm c + 2) (hgap : ∀ v ∈ σ, absNorm v ≠ absNorm c + 1)
    {l : Fin n} (hl : c' l ≠ c l) :
    (∀ v ∈ σ, Le1 v (Function.update c l (c' l)) ∨ Le1 (Function.update c l (c' l)) v) ∧
      absNorm (Function.update c l (c' l)) = absNorm c + 1 := by
  have hcc'' : Le1 c c' := chain_le1_of_absNorm_le hc hcσ hc'σ (by omega)
  set w := Function.update c l (c' l)
  have hwv : ∀ i, w i = c i ∨ w i = c' i := fun i => by
    by_cases h : i = l
    · subst h; right; exact Function.update_self ..
    · left; exact Function.update_of_ne h ..
  have hcw : Le1 c w := le1_of_between (le1_refl c) hcc'' hwv
  have hnorm : absNorm w = absNorm c + 1 := by
    rw [absNorm_of_le1 hcw]
    have : (univ.filter fun i => w i ≠ c i) = {l} := by
      ext i
      by_cases h : i = l
      · subst h; simp [w, hl]
      · simp [w, h]
    rw [this, card_singleton]; rfl
  refine ⟨fun v hv => ?_, hnorm⟩
  by_cases hvn : absNorm v ≤ absNorm c
  · left
    exact le1_of_between (chain_le1_of_absNorm_le hc hv hcσ hvn)
      (chain_le1_of_absNorm_le hc hv hc'σ (by omega)) hwv
  · right
    have := hgap v hv
    exact le1_of_between' (chain_le1_of_absNorm_le hc hcσ hv (by omega))
      (chain_le1_of_absNorm_le hc hc'σ hv (by omega)) hwv

/-- The two insertions of case I are genuine (the upper one inside the grid when `|c| < m`). -/
theorem insert_caseI_valid {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) {j : Fin n}
    (hjn : j ∉ ncst σ) (hc0 : base σ hσ j ≠ 0) :
    (∀ v ∈ σ, Le1 (Function.update (base σ hσ) j (toward (base σ hσ j))) v) ∧
      (∀ v ∈ σ, Le1 v (Function.update (top σ hσ) j (away (top σ hσ j)))) := by
  have htj : top σ hσ j = base σ hσ j := coord_eq_base_of_not_ncst hc hσ hjn (top_mem hσ)
  refine ⟨fun v hv i => ?_, fun v hv i => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [Function.update_self, coord_eq_base_of_not_ncst hc hσ hjn hv]
      simp only [toward]; split_ifs <;> omega
    · rw [Function.update_of_ne hij]; exact base_le1 hc hσ hv i
  · by_cases hij : i = j
    · subst hij
      rw [Function.update_self, htj, coord_eq_base_of_not_ncst hc hσ hjn hv]
      simp only [away]; split_ifs <;> omega
    · rw [Function.update_of_ne hij]; exact le1_top hc hσ hv i

/-! #### Upward insertion into a new coordinate -/

theorem insert_new {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty)
    (hns : ncst σ = supp σ) {j : Fin n} (hj : j ∉ supp σ) {w : Pt n}
    (hw : ∀ v ∈ σ, Le1 v w ∨ Le1 w v) (hwj : w j ≠ 0)
    (hs : ∀ i, i ∉ supp σ → i ≠ j → w i = 0) :
    w = Function.update (top σ hσ) j (w j) ∧ (w j = 1 ∨ w j = -1) := by
  set b := base σ hσ
  set t := top σ hσ
  have hbt : Le1 b t := base_le1 hc hσ (top_mem hσ)
  have hvj : ∀ v ∈ σ, v j = 0 := fun v hv => coord_zero_of_not_supp hj hv
  have hup : ∀ v ∈ σ, Le1 v w := fun v hv => by
    rcases hw v hv with h | h
    · exact h
    · exfalso; have := h j; rw [hvj v hv] at this; omega
  have hbw := hup b (base_mem hσ)
  have htw := hup t (top_mem hσ)
  refine ⟨funext fun i => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne hij]
      by_cases his : i ∈ supp σ
      · rw [← hns, mem_ncst_iff hc hσ] at his
        change t i ≠ b i at his
        have h1 := hbw i; have h2 := htw i; have h3 := hbt i
        omega
      · rw [hs i his hij]; exact (coord_zero_of_not_supp his (top_mem hσ)).symm
  · have := hbw j; rw [hvj b (base_mem hσ)] at this; omega

theorem insert_new_valid {σ : Finset (Pt n)} (hc : IsChain σ) (hσ : σ.Nonempty) {j : Fin n}
    (hj : j ∉ supp σ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ v ∈ σ, Le1 v (Function.update (top σ hσ) j s) := fun v hv i => by
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, coord_zero_of_not_supp hj hv]
    omega
  · rw [Function.update_of_ne hij]; exact le1_top hc hσ hv i

/-! #### Antipodes -/

theorem le1_neg {x y : Pt n} : Le1 (-x) (-y) ↔ Le1 x y := by
  constructor <;> intro h i <;> have := h i <;> simp only [Pi.neg_apply] at * <;> omega

theorem chain_neg {σ : Finset (Pt n)} (hc : IsChain σ) : IsChain (σ.image Neg.neg) := by
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
  rw [le1_neg, le1_neg]
  exact hc x' hx' y' hy'

theorem supp_neg (σ : Finset (Pt n)) : supp (σ.image Neg.neg) = supp σ := by
  ext i
  simp only [supp, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩; exact ⟨v, hv, by simpa using h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨-v, ⟨v, hv, rfl⟩, by simpa using h⟩

theorem card_neg (σ : Finset (Pt n)) : (σ.image Neg.neg).card = σ.card :=
  card_image_of_injective _ neg_injective

theorem neg_neg_image (σ : Finset (Pt n)) : (σ.image Neg.neg).image Neg.neg = σ := by
  rw [image_image]; simp

end QuantumOutputControl.Topology.BorsukUlam
