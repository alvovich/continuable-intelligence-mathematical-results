import TwoMoveBipartite.TraversalExecution
import TwoMoveBipartite.Threshold

/-! # Executable operations on indexed vertex membership masks -/

namespace TwoMoveBipartite

open Finset
open scoped symmDiff

variable {n : ℕ}

namespace Mask

def union (X Y : Mask n) : Mask n := Vector.ofFn fun v => X.has v || Y.has v

def intersection (X Y : Mask n) : Mask n := Vector.ofFn fun v => X.has v && Y.has v

def difference (X Y : Mask n) : Mask n := Vector.ofFn fun v => X.has v && !Y.has v

def flipped (X Y : Mask n) : Mask n := Vector.ofFn fun v => xor (X.has v) (Y.has v)

def opposite (X : Mask n) : Mask n := Vector.ofFn fun v => !X.has v

@[simp] theorem union_selected (X Y : Mask n) :
    (X.union Y).selected = X.selected ∪ Y.selected := by
  ext v
  simp [union, has]

@[simp] theorem intersection_selected (X Y : Mask n) :
    (X.intersection Y).selected = X.selected ∩ Y.selected := by
  ext v
  simp [intersection, has]

@[simp] theorem difference_selected (X Y : Mask n) :
    (X.difference Y).selected = X.selected \ Y.selected := by
  ext v
  simp [difference, has]

@[simp] theorem flipped_selected (X Y : Mask n) :
    (X.flipped Y).selected = X.selected ∆ Y.selected := by
  ext v
  simp only [mem_selected, flipped, has, Vector.getElem_ofFn, mem_symmDiff]
  cases X[v.1] <;> cases Y[v.1] <;> decide

@[simp] theorem opposite_selected (X : Mask n) :
    X.opposite.selected = outside X.selected := by
  ext v
  simp [opposite, has, mem_outside]

/-- Compare two masks with a single full vertex scan. -/
def subsetOf (X Y : Mask n) : Bool :=
  (List.finRange n).all fun v => !X.has v || Y.has v

theorem subsetOf_correct (X Y : Mask n) :
    X.subsetOf Y = true ↔ X.selected ⊆ Y.selected := by
  simp only [subsetOf, List.all_eq_true, List.mem_finRange, forall_const, Finset.subset_iff,
    mem_selected, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact forall_congr' fun _ => by tauto

def same (X Y : Mask n) : Bool := X.subsetOf Y && Y.subsetOf X

theorem same_correct (X Y : Mask n) :
    X.same Y = true ↔ X.selected = Y.selected := by
  simp only [same, Bool.and_eq_true, subsetOf_correct]
  exact ⟨fun h => Subset.antisymm h.1 h.2, fun e => ⟨e.le, e.ge⟩⟩

/-- The first element is used only as an anchor in nonempty supports. -/
def first (X : Mask n) : Option (Fin n) := (List.finRange n).find? X.has

theorem first_some {X : Mask n} {v : Fin n} (h : X.first = some v) : v ∈ X.selected :=
  (mem_selected _ _).mpr (List.find?_some (p := X.has) h)

theorem first_none {X : Mask n} : X.first = none ↔ X.selected = ∅ := by
  rw [first, List.find?_eq_none, eq_empty_iff_forall_notMem]
  constructor
  · intro h v hv
    exact h v (List.mem_finRange _) ((mem_selected _ _).mp hv)
  · intro h v _ hv
    exact h v ((mem_selected _ _).mpr hv)

theorem first_exists {X : Mask n} (h : X.selected.Nonempty) : ∃ v, X.first = some v := by
  exact Option.ne_none_iff_exists'.mp (fun eq => h.ne_empty (first_none.mp eq))

/-- A nonempty induced connectedness test on the actual listed graph. -/
def connected (g : ListedGraph n) (X : Mask n) : Bool :=
  match X.first with
  | none => false
  | some v => X.subsetOf (listedComponent g X v)

theorem connected_correct (g : ListedGraph n) (X : Mask n) :
    X.connected g = true ↔ Connected g.toSimpleGraph X.selected := by
  unfold connected
  cases he : X.first with
  | none =>
    rw [first_none.mp he]
    simp [Connected]
  | some v =>
    rw [subsetOf_correct, listedComponent_correct]
    have hv := first_some he
    constructor
    · exact fun h => ⟨v, hv, fun x hx => mem_component.mp (h hx)⟩
    · exact fun h x hx => mem_component.mpr (h.from hv hx)

end Mask

end TwoMoveBipartite
