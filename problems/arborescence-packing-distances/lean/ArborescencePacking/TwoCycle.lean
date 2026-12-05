import ArborescencePacking.Edmonds

/-!
# Tight sets and a two-cycle of the auxiliary digraph

`S` and `T` are two states with `k = 2`, the arcs of `S \ T` and `T \ S` are paired by their heads,
and no single pair can be exchanged in `S`. Then the minimal tight sets of two pairs contain the
removed arcs of each other.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

namespace Multidigraph

variable {V A : Type*} [DecidableEq V] (D : Multidigraph V A)

/-- Both ends of `a` lie in `X`. -/
def Inside (a : A) (X : Finset V) : Prop := D.tail a ∈ X ∧ D.head a ∈ X

/-- A set without the root entered by exactly two arcs of `S`. -/
def Tight (r : V) (S : Finset A) (X : Finset V) : Prop := r ∉ X ∧ D.cut S X = 2

/-- The cut condition of `F_{2,r}`. -/
def CutTwo (r : V) (S : Finset A) : Prop :=
  ∀ X : Finset V, X.Nonempty → r ∉ X → 2 ≤ D.cut S X

variable {D} {r : V} {S : Finset A} {X Y Z : Finset V}

/-- Lemma 2.2 of the source. -/
theorem Tight.uncross (hS : D.CutTwo r S) (hX : D.Tight r S X) (hY : D.Tight r S Y) {v : V}
    (hvX : v ∈ X) (hvY : v ∈ Y) : D.Tight r S (X ∩ Y) ∧ D.Tight r S (X ∪ Y) ∧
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

/-- The same for a set with three entering arcs whose intersection with `X` is not tight. -/
theorem Tight.uncross_three (hS : D.CutTwo r S) (hX : D.Tight r S X) (hrZ : r ∉ Z)
    (hZ : D.cut S Z ≤ 3) {v : V} (hvX : v ∈ X) (hvZ : v ∈ Z) (hn : ¬ D.Tight r S (Z ∩ X)) :
    D.Tight r S (Z ∪ X) ∧ ∀ a ∈ S, D.Inside a (Z ∪ X) → D.Inside a Z ∨ D.Inside a X := by
  have hri : r ∉ Z ∩ X := fun h => hX.1 (mem_inter.mp h).2
  have hru : r ∉ Z ∪ X := fun h => (mem_union.mp h).elim hrZ hX.1
  have h1 := hS (Z ∩ X) ⟨v, mem_inter.mpr ⟨hvZ, hvX⟩⟩ hri
  have h2 := hS (Z ∪ X) ⟨v, mem_union_left _ hvZ⟩ hru
  have h3 := D.cut_inter_add_cut_union S Z X
  have hX2 := hX.2
  have hne : D.cut S (Z ∩ X) ≠ 2 := fun h => hn ⟨hri, h⟩
  refine ⟨⟨hru, by omega⟩, fun a ha hin => ?_⟩
  by_contra hcon
  have h0 := card_eq_zero.mp (by omega : (S.filter fun a => (D.tail a ∈ Z \ X ∧ D.head a ∈ X \ Z) ∨
        (D.tail a ∈ X \ Z ∧ D.head a ∈ Z \ X)).card = 0)
  have : a ∉ S.filter fun a => (D.tail a ∈ Z \ X ∧ D.head a ∈ X \ Z) ∨
        (D.tail a ∈ X \ Z ∧ D.head a ∈ Z \ X) := by rw [h0]; exact notMem_empty a
  apply this
  simp only [Inside, mem_union] at hin hcon
  simp only [mem_filter, mem_sdiff]
  tauto

/-- Three tight sets cannot each own the tail of an arc that enters the union of the other two:
the union would be entered by three arcs. This is Lemma 4.1 of the source for three blocks. -/
theorem no_three_blocks {B C : Finset V} {a b c : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hXB : D.cut S (X ∪ B) = 2) (hXC : D.cut S (X ∪ C) = 2) (hBC : D.cut S (B ∪ C) = 2)
    (hZ : D.cut S (X ∪ B ∪ C) = 2)
    (ha1 : D.tail a ∈ X) (ha2 : D.Enters a (B ∪ C))
    (hb1 : D.tail b ∈ B) (hb2 : D.Enters b (X ∪ C))
    (hc1 : D.tail c ∈ C) (hc2 : D.Enters c (X ∪ B)) : False := by
  have key : ∀ (P Q : Finset V) (x : A), x ∈ S → D.cut S Q = 2 → X ∪ B ∪ C = P ∪ Q →
      D.tail x ∈ P → D.Enters x Q →
      ∃ y ∈ S, D.Enters y (X ∪ B ∪ C) ∧ D.head y ∉ Q := by
    intro P Q x hx hQ hPQ hxP hxQ
    by_contra hcon
    push Not at hcon
    have hss : (S.filter fun y => D.Enters y (X ∪ B ∪ C)) ⊂ S.filter fun y => D.Enters y Q := by
      refine (ssubset_iff_of_subset fun y hy => ?_).mpr ⟨x, mem_filter.mpr ⟨hx, hxQ⟩, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨h1, fun ht => h2.1 ?_, hcon y h1 h2⟩
        rw [hPQ]
        exact mem_union_right _ ht
      · have h2 := (mem_filter.mp h).2.1
        rw [hPQ] at h2
        exact h2 (mem_union_left _ hxP)
    have := card_lt_card hss
    change D.cut S (X ∪ B ∪ C) < D.cut S Q at this
    omega
  obtain ⟨x, hxS, hx, hx'⟩ := key X (B ∪ C) a ha hBC (union_assoc _ _ _) ha1 ha2
  obtain ⟨y, hyS, hy, hy'⟩ := key B (X ∪ C) b hb hXC (by rw [union_comm X B, union_assoc]) hb1 hb2
  obtain ⟨z, hzS, hz, hz'⟩ := key C (X ∪ B) c hc hXB (union_comm _ _) hc1 hc2
  have hxy : x ≠ y := by
    rintro rfl
    have h1 := hx.2
    simp only [mem_union] at h1 hx' hy'
    tauto
  have hxz : x ≠ z := by
    rintro rfl
    have h1 := hx.2
    simp only [mem_union] at h1 hx' hz'
    tauto
  have hyz : y ≠ z := by
    rintro rfl
    have h1 := hy.2
    simp only [mem_union] at h1 hy' hz'
    tauto
  classical
  have hsub : ({x, y, z} : Finset A) ⊆ S.filter fun w => D.Enters w (X ∪ B ∪ C) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hxS, hx⟩
    · exact mem_filter.mpr ⟨hyS, hy⟩
    · exact mem_filter.mpr ⟨hzS, hz⟩
  have := card_le_card hsub
  rw [card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at this
  change 3 ≤ D.cut S (X ∪ B ∪ C) at this
  omega

section Pairs

variable {ι : Type*} {e f : ι → A} {X : ι → Finset V}

/-- Minimal tight sets of the inserted arcs, entered by the removed arcs of their pairs. -/
structure MinTight (D : Multidigraph V A) (r : V) (S : Finset A) (e f : ι → A)
    (X : ι → Finset V) : Prop where
  mem : ∀ i, e i ∈ S
  head : ∀ i, D.head (e i) = D.head (f i)
  tight : ∀ i, D.Tight r S (X i)
  inside : ∀ i, D.Inside (f i) (X i)
  min : ∀ i Z, D.Tight r S Z → D.Inside (f i) Z → X i ⊆ Z
  out : ∀ i, D.tail (e i) ∉ X i

variable (h : MinTight D r S e f X)
include h

theorem MinTight.headMem (i : ι) : D.head (e i) ∈ X i := h.head i ▸ (h.inside i).2

/-- Unions of minimal tight sets along the auxiliary digraph, started at `j` and not yet containing
the arc `e j`. -/
inductive Grow (D : Multidigraph V A) (e : ι → A) (X : ι → Finset V) (j : ι) : Finset V → Prop
  | base : Grow D e X j (X j)
  | step {C : Finset V} (n : ι) : Grow D e X j C → D.Inside (e n) C →
      ¬ D.Inside (e j) (C ∪ X n) → Grow D e X j (C ∪ X n)

theorem Grow.facts (hS : D.CutTwo r S) {j : ι} {C : Finset V} (hC : Grow D e X j C) :
    D.Tight r S C ∧ X j ⊆ C ∧ ¬ D.Inside (e j) C := by
  induction hC with
  | base => exact ⟨h.tight j, Subset.rfl, fun hin => h.out j hin.1⟩
  | step n _ hn hj ih =>
    exact ⟨(ih.1.uncross hS (h.tight n) hn.2 (h.headMem n)).2.1,
      ih.2.1.trans subset_union_left, hj⟩

/-- If a grown set is closed up through `l`, some two pairs form a two-cycle. -/
theorem Grow.twoCycle (hS : D.CutTwo r S) {j : ι} {C : Finset V} (hC : Grow D e X j C) :
    ∀ l, D.Inside (e l) C → D.Inside (e j) (X l) →
      ∃ i m, D.Inside (e m) (X i) ∧ D.Inside (e i) (X m) := by
  induction hC with
  | base => exact fun l hl hj => ⟨j, l, hl, hj⟩
  | @step C n hC hn hjn ih =>
    intro l hl hj
    obtain ⟨tC, hjC, -⟩ := Grow.facts h hS hC
    have tA := h.tight l
    have tB := h.tight n
    have CB := tC.uncross hS tB hn.2 (h.headMem n)
    have hjj : D.head (e j) ∈ C := hjC (h.headMem j)
    have AC := tA.uncross hS tC hj.2 hjj
    by_cases hlC : D.Inside (e l) C
    · exact ih l hlC hj
    have hlB : D.Inside (e l) (X n) := (CB.2.2 _ (h.mem l) hl).resolve_left hlC
    have AB := tA.uncross hS tB (h.headMem l) hlB.2
    by_cases hnA : D.Inside (e n) (X l)
    · exact ⟨n, l, hlB, hnA⟩
    exfalso
    have tZ := AB.2.1.uncross hS tC (mem_union_left _ hj.2) hjj
    refine no_three_blocks (S := S) (X := X l) (B := X n) (C := C) (h.mem j) (h.mem l) (h.mem n)
      AB.2.1.2 AC.2.1.2 (union_comm C (X n) ▸ CB.2.1.2) tZ.2.1.2 hj.1 ⟨fun ht => ?_, ?_⟩ hlB.1
      ⟨fun ht => ?_, ?_⟩ hn.1 ⟨fun ht => ?_, ?_⟩
    · exact hjn ⟨by rwa [union_comm], mem_union_left _ hjj⟩
    · exact mem_union_right _ hjj
    · rcases AC.2.2 _ (h.mem l) ⟨ht, mem_union_left _ (h.headMem l)⟩ with h1 | h1
      · exact h.out l h1.1
      · exact hlC h1
    · exact mem_union_left _ (h.headMem l)
    · rcases AB.2.2 _ (h.mem n) ⟨ht, mem_union_right _ (h.headMem n)⟩ with h1 | h1
      · exact hnA h1
      · exact h.out n h1.1
    · exact mem_union_right _ (h.headMem n)

/-- A two-cycle exists as soon as the growth can always be continued. -/
theorem MinTight.twoCycle [Finite V] (hS : D.CutTwo r S)
    (hT : ∀ (j : ι) (Z : Finset V), D.Tight r S Z → D.Enters (e j) Z → D.tail (f j) ∈ Z →
      ∃ l, D.Enters (f l) Z ∧ ¬ D.Enters (e l) Z) (j : ι) :
    ∃ i m, D.Inside (e m) (X i) ∧ D.Inside (e i) (X m) := by
  classical
  have := Fintype.ofFinite V
  let 𝒢 : Finset (Finset V) := univ.filter fun C => Grow D e X j C
  obtain ⟨C, hC, hmax⟩ := exists_max_image 𝒢 card ⟨X j, mem_filter.mpr ⟨mem_univ _, .base⟩⟩
  have hC := (mem_filter.mp hC).2
  obtain ⟨tC, hjC, hjn⟩ := Grow.facts h hS hC
  have hjj : D.head (e j) ∈ C := hjC (h.headMem j)
  obtain ⟨l, hl1, hl2⟩ := hT j C tC ⟨fun ht => hjn ⟨ht, hjj⟩, hjj⟩ (hjC (h.inside j).1)
  have hlC : D.Inside (e l) C := by
    have := h.head l
    have h2 := hl1.2
    rw [← this] at h2
    refine ⟨?_, h2⟩
    by_contra ht
    exact hl2 ⟨ht, h2⟩
  have hun := tC.uncross hS (h.tight l) hlC.2 (h.headMem l)
  by_cases hj : D.Inside (e j) (C ∪ X l)
  · exact Grow.twoCycle h hS hC l hlC ((hun.2.2 _ (h.mem j) hj).resolve_left hjn)
  · have := hmax _ (mem_filter.mpr ⟨mem_univ _, .step l hC hlC hj⟩)
    have hss : C ⊂ C ∪ X l :=
      (ssubset_iff_of_subset subset_union_left).mpr
        ⟨D.tail (f l), mem_union_right _ (h.inside l).1, hl1.1⟩
    exact absurd this (not_le.mpr (card_lt_card hss))

end Pairs

end Multidigraph

end ArborescencePacking
