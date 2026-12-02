import ResidualFlow.BreadthTrace

/-! # Count breadth probes -/

namespace ResidualFlow

open Finset

section Breadth
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Instrument the same list scan used by the distance computation.
A probe is a candidate ordered pair tested by a layer or a tested search depth. -/
def measuredDepths (edge : X → X → Bool) (s t : X) (depths : List ℕ) : ℕ × Option ℕ :=
  List.rec (motive := fun _ => Unit → ℕ × Option ℕ)
    (fun _ => (0, none)) (fun d _ rec _ =>
      let layer := measuredReachLayer edge t d
      if s ∈ layer.2 then (layer.1 + 1, some d)
      else
        let rest := rec ()
        (layer.1 + 1 + rest.1, rest.2)) depths ()

theorem measuredDepths_cons (edge : X → X → Bool) (s t : X) (d : ℕ) (ds : List ℕ) :
    measuredDepths edge s t (d :: ds) =
      let layer := measuredReachLayer edge t d
      if s ∈ layer.2 then (layer.1 + 1, some d)
      else
        let rest := measuredDepths edge s t ds
        (layer.1 + 1 + rest.1, rest.2) := rfl

theorem measuredDepths_result (edge : X → X → Bool) (s t : X) (depths : List ℕ) :
    (measuredDepths edge s t depths).2 =
      depths.find? (fun d => decide (s ∈ reachLayer edge t d)) := by
  induction depths with
  | nil => rfl
  | cons d ds ih =>
    rw [measuredDepths_cons]
    dsimp only []
    rw [measuredReachLayer_same, List.find?_cons]
    by_cases h : s ∈ reachLayer edge t d
    · rw [if_pos h, decide_eq_true h]
    · rw [if_neg h, decide_eq_false h]
      exact ih

theorem measuredDepths_budget (edge : X → X → Bool) (s t : X) (depths : List ℕ) (cap : ℕ)
    (bounded : ∀ d ∈ depths, d ≤ cap) :
    (measuredDepths edge s t depths).1 ≤
      depths.length * (cap * (Fintype.card X * Fintype.card X) + 1) := by
  induction depths with
  | nil => simp [measuredDepths]
  | cons d ds ih =>
    have hd : d ≤ cap := bounded _ (List.mem_cons_self ..)
    have h := (measuredReachLayer_probes edge t d).trans (Nat.mul_le_mul_right _ hd)
    rw [measuredDepths_cons, List.length_cons, Nat.add_mul, one_mul]
    dsimp only []
    split
    · exact (Nat.add_le_add_right h 1).trans (Nat.le_add_left _ _)
    · have hn := ih fun n hn => bounded n (List.mem_cons_of_mem _ hn)
      exact (Nat.add_le_add (Nat.add_le_add_right h 1) hn).trans (Nat.add_comm ..).le

/-- The instrumented breadth search has the same output as the actual search. -/
def measuredFirstReach (edge : X → X → Bool) (s t : X) : ℕ × Option ℕ :=
  measuredDepths edge s t (List.range' 0 (Fintype.card X + 1))

theorem measuredFirstReach_result (edge : X → X → Bool) (s t : X) :
    (measuredFirstReach edge s t).2 = firstReach edge s t :=
  measuredDepths_result edge s t _

theorem measuredFirstReach_budget (edge : X → X → Bool) (s t : X) :
    (measuredFirstReach edge s t).1 ≤
      (Fintype.card X + 1) * (Fintype.card X * (Fintype.card X * Fintype.card X) + 1) := by
  unfold measuredFirstReach
  simpa only [List.length_range'] using
    measuredDepths_budget edge s t (List.range' 0 (Fintype.card X + 1))
      (Fintype.card X) (fun d h => by
        have hh := (List.mem_range'_1.mp h).2
        omega)

theorem firstReach_some_le_card (edge : X → X → Bool) (s t : X) {n : ℕ}
    (h : firstReach edge s t = some n) : n ≤ Fintype.card X := by
  have hm := List.mem_of_find?_eq_some h
  have hz := (List.mem_range'_1.mp hm).2
  omega

end Breadth

section Proposals
variable {X : Type*}

/-- Instrument list selection, counting every predicate evaluation until first success. -/
def measuredFind (p : X → Bool) (xs : List X) : ℕ × Option X :=
  List.rec (motive := fun _ => Unit → ℕ × Option X)
    (fun _ => (0, none)) (fun x _ rec _ => if p x then (1, some x)
      else let next := rec (); (next.1 + 1, next.2)) xs ()

theorem measuredFind_cons (p : X → Bool) (x : X) (xs : List X) :
    measuredFind p (x :: xs) = if p x then (1, some x)
      else let next := measuredFind p xs; (next.1 + 1, next.2) := rfl

theorem measuredFind_result (p : X → Bool) (xs : List X) :
    (measuredFind p xs).2 = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [measuredFind_cons, List.find?_cons]
    cases p x <;> simp [ih]

theorem measuredFind_budget (p : X → Bool) (xs : List X) :
    (measuredFind p xs).1 ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [measuredFind_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

end Proposals

end ResidualFlow
