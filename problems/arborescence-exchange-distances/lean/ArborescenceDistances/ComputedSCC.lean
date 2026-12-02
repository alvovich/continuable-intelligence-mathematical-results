import ArborescenceDistances.BreadthSearch
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-! # Computing the ordered SCCs directly from the input arc list -/

namespace ArborescenceDistances

open Finset Relation

section SCC
variable {V A : Type*} [LinearOrder V] [Fintype V] [Fintype A]
variable (tail head : A → V)

def inputEdge (x y : V) : Bool := decide (∃ a, tail a = x ∧ head a = y)

/-- Explicit bounded reachability in the original graph. -/
def inputReach (x y : V) : Bool :=
  decide (x ∈ reachLayer (inputEdge tail head) y (Fintype.card V))

theorem inputReach_correct (x y : V) :
    inputReach tail head x y = true ↔ FullReaches tail head x y := by
  rw [inputReach, decide_eq_true_eq, mem_last_reachLayer]
  constructor
  · rintro ⟨n, route⟩
    induction route with
    | nil => exact .refl
    | cons e _ ih => exact ih.head (of_decide_eq_true e.2)
  · intro h
    induction h with
    | refl => exact ⟨0, Walk.refl _⟩
    | tail _ e ih =>
      obtain ⟨n, route⟩ := ih
      exact ⟨n + 1, route.snoc (decide_eq_true e)⟩

/-- Original vertices in the same SCC. -/
def mutualReach (x : V) : Finset V :=
  univ.filter fun y => inputReach tail head x y && inputReach tail head y x

theorem mem_mutualReach {x y : V} :
    y ∈ mutualReach tail head x ↔ FullReaches tail head x y ∧ FullReaches tail head y x := by
  simp only [mutualReach, mem_filter, mem_univ, true_and, Bool.and_eq_true, inputReach_correct]

private theorem mutualRefl (x : V) : x ∈ mutualReach tail head x :=
  (mem_mutualReach tail head).mpr ⟨.refl, .refl⟩

/-- Canonical label chosen by the input order. -/
def sccRepresentative (x : V) : V :=
  (mutualReach tail head x).min' ⟨x, mutualRefl tail head x⟩

theorem sccRepresentative_correct (x y : V) :
    sccRepresentative tail head x = sccRepresentative tail head y ↔
      FullReaches tail head x y ∧ FullReaches tail head y x := by
  have hm (v : V) : sccRepresentative tail head v ∈ mutualReach tail head v :=
    min'_mem _ _
  constructor
  · intro eq
    obtain ⟨xp, px⟩ := (mem_mutualReach tail head).mp (hm x)
    obtain ⟨yp, py⟩ := (mem_mutualReach tail head).mp (hm y)
    rw [← eq] at yp py
    exact ⟨xp.trans py, yp.trans px⟩
  · rintro ⟨xy, yx⟩
    have eqS : mutualReach tail head x = mutualReach tail head y := by
      ext v
      simp only [mem_mutualReach]
      exact ⟨fun ⟨xv, vx⟩ => ⟨yx.trans xv, vx.trans xy⟩,
        fun ⟨yv, vy⟩ => ⟨xy.trans yv, vy.trans yx⟩⟩
    refine le_antisymm ?_ ?_
    · exact min'_le _ _ (eqS.symm ▸ hm y)
    · exact min'_le _ _ (eqS ▸ hm x)

/-- Original predecessor set as computed by bounded breadth layers. -/
def predecessors (x : V) : Finset V :=
  univ.filter fun y => inputReach tail head y x

private theorem mem_predecessors {x y : V} :
    y ∈ predecessors tail head x ↔ FullReaches tail head y x := by
  simp only [predecessors, mem_filter, mem_univ, true_and, inputReach_correct]

private theorem predecessor_mono {x y : V} (xy : FullReaches tail head x y) :
    predecessors tail head x ⊆ predecessors tail head y := by
  intro v hv
  exact (mem_predecessors tail head).mpr (((mem_predecessors tail head).mp hv).trans xy)

private theorem predecessor_strict {x y : V} (xy : FullReaches tail head x y)
    (yx : ¬ FullReaches tail head y x) :
    (predecessors tail head x).card < (predecessors tail head y).card := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨predecessor_mono tail head xy, ?_⟩)
  intro h
  apply yx
  apply (mem_predecessors tail head).mp
  rw [h]
  exact (mem_predecessors tail head).mpr .refl

/-- Predecessor count is constant on an SCC and strictly grows across a distinct-component arc. -/
def sccCode (x : V) : ℕ ×ₗ V :=
  toLex ((predecessors tail head x).card, sccRepresentative tail head x)

theorem sccCode_iff (x y : V) :
    sccCode tail head x = sccCode tail head y ↔
      FullReaches tail head x y ∧ FullReaches tail head y x := by
  constructor
  · intro h
    exact (sccRepresentative_correct tail head x y).mp (congrArg (fun p => (ofLex p).2) h)
  · rintro ⟨xy, yx⟩
    have same := le_antisymm (predecessor_mono tail head xy) (predecessor_mono tail head yx)
    have sameRep := (sccRepresentative_correct tail head x y).mpr ⟨xy, yx⟩
    simp [sccCode, same, sameRep]

private theorem sccCode_mono {x y : V} (xy : FullReaches tail head x y) :
    sccCode tail head x ≤ sccCode tail head y := by
  by_cases h : FullReaches tail head y x
  · exact ((sccCode_iff tail head x y).mpr ⟨xy, h⟩).le
  · apply le_of_lt
    exact Prod.Lex.left _ _ (predecessor_strict tail head xy h)

/-- Sorted distinct SCC codes, with no oracle for SCC membership or sorting. -/
def sccList : List (ℕ ×ₗ V) := (univ.image (sccCode tail head)).sort

private theorem sccList_mem (x : V) : sccCode tail head x ∈ sccList tail head := by
  simp [sccList]

private theorem sccList_sorted : (sccList tail head).SortedLT := sortedLT_sort _

private theorem sccList_nodup : (sccList tail head).Nodup := sort_nodup _ _

variable [Nonempty V]

/-- Numbering by sorted distinct components, internally counting the last index from zero. -/
def sccLast : ℕ := (sccList tail head).length - 1

private theorem sccList_length : (sccList tail head).length = sccLast tail head + 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have pos := List.length_pos_of_mem (sccList_mem tail head v)
  unfold sccLast
  omega

/-- Executable SCC index of an original vertex. -/
def sccIndex (x : V) : Fin (sccLast tail head + 1) :=
  ⟨(sccList tail head).idxOf (sccCode tail head x),
    sccList_length tail head ▸ List.idxOf_lt_length_of_mem (sccList_mem tail head x)⟩

theorem sccIndex_correct (x y : V) :
    sccIndex tail head x = sccIndex tail head y ↔
      FullReaches tail head x y ∧ FullReaches tail head y x := by
  rw [Fin.ext_iff]
  change (sccList tail head).idxOf (sccCode tail head x) =
    (sccList tail head).idxOf (sccCode tail head y) ↔ _
  rw [List.idxOf_inj (sccList_mem tail head x), sccCode_iff]

private theorem sccIndex_surjective : Function.Surjective (sccIndex tail head) := by
  intro i
  let L := sccList tail head
  let j : Fin L.length := Fin.cast (sccList_length tail head).symm i
  have hj := List.get_mem L j
  obtain ⟨v, _, hv⟩ := mem_image.mp ((mem_sort (r := (· ≤ ·))).mp hj)
  exact ⟨v, Fin.ext <| by
    change L.idxOf (sccCode tail head v) = j.val
    rw [hv, List.get_idxOf (sccList_nodup tail head)]⟩

private theorem sccIndex_ordered (a : A) :
    sccIndex tail head (tail a) ≤ sccIndex tail head (head a) := by
  have h := sccCode_mono tail head (ReflTransGen.single ⟨a, rfl, rfl⟩)
  by_contra! opp
  let l := sccList tail head
  let j : Fin l.length := ⟨l.idxOf (sccCode tail head (tail a)), List.idxOf_lt_length_of_mem
    (sccList_mem tail head (tail a))⟩
  let i : Fin l.length := ⟨l.idxOf (sccCode tail head (head a)), List.idxOf_lt_length_of_mem
    (sccList_mem tail head (head a))⟩
  have hlt : l.get i < l.get j := (sccList_sorted tail head).pairwise.rel_get_of_lt
    (show i < j from opp)
  have heq (v : V) : l[l.idxOf (sccCode tail head v)]'(List.idxOf_lt_length_of_mem
      (sccList_mem tail head v)) = sccCode tail head v := List.getElem_idxOf _
  have hi : l.get i = sccCode tail head (head a) := heq _
  have hj : l.get j = sccCode tail head (tail a) := heq _
  rw [hi, hj] at hlt
  exact (not_lt_of_ge h) hlt

/-- The ordered digraph used by the factor algorithm is obtained by finite computations. -/
def computeOrderedDigraph : Digraph V A (sccLast tail head) :=
  ⟨tail, head, sccIndex tail head, sccIndex_surjective tail head, sccIndex_ordered tail head⟩

end SCC
end ArborescenceDistances
