import ArborescenceDistances.ComputedSCC
import ArborescenceDistances.LocalSearch

/-! # An executable shortest-distance algorithm for the original graph -/

namespace ArborescenceDistances

open Finset

/-- Sum local lengths, returning failure if any factor has no route. -/
def totalLengths (xs : List (Option ℕ)) : Option ℕ :=
  List.rec (motive := fun _ => Unit → Option ℕ)
    (fun _ => some 0) (fun x _ rec _ => x.bind fun n => (rec ()).map (n + ·)) xs ()

theorem totalLengths_cons (x : Option ℕ) (xs : List (Option ℕ)) :
    totalLengths (x :: xs) = x.bind (fun n => (totalLengths xs).map (n + ·)) := rfl

/-- Interpret failed search as infinite distance. -/
def asDistance : Option ℕ → ℕ∞
  | none => ⊤
  | some n => ↑n

theorem totalLengths_distance (xs : List (Option ℕ)) :
    asDistance (totalLengths xs) = (xs.map asDistance).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [totalLengths_cons, asDistance]
    | some n =>
      cases h : totalLengths xs with
      | none => simp [totalLengths_cons, asDistance, ← ih, h]
      | some m => simp [totalLengths_cons, asDistance, ← ih, h]

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [LinearOrder V] [Fintype V] [LinearOrder A] [Fintype A]

omit [LinearOrder V] [LinearOrder A] [Fintype A] in
private theorem source_nonempty :
    ((univ : Finset V).filter fun v => D.block v = 0).Nonempty := by
  obtain ⟨v, h⟩ := D.nonemptyBlock 0
  exact ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩

/-- Explicit first original vertex of the computed source block. -/
def sourceBase : D.SourceVertex :=
  let F := (univ : Finset V).filter fun v => D.block v = 0
  ⟨F.min' D.source_nonempty, (mem_filter.mp (min'_mem F D.source_nonempty)).2⟩

omit [LinearOrder A] [Fintype A] [Fintype V] in
theorem fixed_root_in_source {k : ℕ} {fixed : Option V} (hk : 0 < k)
    (S : InputState D.tail D.head k fixed) :
    ∀ v, fixed = some v → D.block v = 0 := by
  intro r h
  obtain ⟨trees, _, hp⟩ := S.2
  obtain ⟨v, hv, ht⟩ := hp ⟨0, hk⟩
  rw [← hv r h]
  exact D.input_root_in_zero ht

/-- Shortest global length, using one exact finite search per original SCC. -/
def shortestLength (k : ℕ) (fixed : Option V) (S T : Finset A) : Option ℕ :=
  totalLengths <| (List.finRange (b + 1)).map fun c =>
    D.localShortestLength D.sourceBase c k fixed (D.restrict S c) (D.restrict T c)

theorem shortestLength_eq_distance {k : ℕ} {fixed : Option V} (hk : 0 < k)
    (S T : InputState D.tail D.head k fixed) :
    asDistance (D.shortestLength k fixed S.1 T.1) =
      routeDistance (fun x y : InputState D.tail D.head k fixed => Exchange x.1 y.1) S T := by
  rw [shortestLength, totalLengths_distance, D.input_routeDistance_eq_sum S T]
  simp only [List.map_map]
  let f (c : Fin (b + 1)) := routeDistance
    (fun x y : D.LocalState k fixed c => Exchange x.1 y.1)
    (D.inputSplit k fixed S c) (D.inputSplit k fixed T c)
  have localEq (c : Fin (b + 1)) :
      asDistance (D.localShortestLength D.sourceBase c k fixed (D.restrict S.1 c)
        (D.restrict T.1 c)) = f c :=
    D.localShortestLength_eq_distance D.sourceBase (D.fixed_root_in_source hk S)
      (D.inputSplit k fixed S c) (D.inputSplit k fixed T c)
  have listEq :
      (List.finRange (b + 1)).map
        (asDistance ∘ fun c => D.localShortestLength D.sourceBase c k fixed
          (D.restrict S.1 c) (D.restrict T.1 c)) = (List.finRange (b + 1)).map f := by
    exact List.map_congr_left (fun c _ => localEq c)
  rw [listEq]
  rw [← List.ofFn_eq_map]
  exact List.sum_ofFn

end Digraph

variable {V A : Type*} [LinearOrder V] [Fintype V] [Nonempty V] [LinearOrder A] [Fintype A]

/-- Only the original arc incidences and the two selected arc sets are required. -/
def inputShortestLength (tail head : A → V) (k : ℕ) (fixed : Option V) (S T : Finset A) :
    Option ℕ :=
  (computeOrderedDigraph tail head).shortestLength k fixed S T

theorem inputShortestLength_eq_distance (tail head : A → V) {k : ℕ} {fixed : Option V}
    (hk : 0 < k) (S T : InputState tail head k fixed) :
    asDistance (inputShortestLength tail head k fixed S.1 T.1) =
      routeDistance (fun x y : InputState tail head k fixed => Exchange x.1 y.1) S T :=
  (computeOrderedDigraph tail head).shortestLength_eq_distance hk S T

end ArborescenceDistances
