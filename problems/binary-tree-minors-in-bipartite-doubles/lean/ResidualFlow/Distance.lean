import ResidualFlow.WalkModel

namespace ResidualFlow

open Finset

/-- A walk of exactly the specified length, using the exact-cost walk with unit edge costs. -/
abbrev Walk {X : Type*} (edge : X → X → Prop) : ℕ → X → X → Prop :=
  WeightedWalk.Walk (fun w u v ↦ w = 1 ∧ edge u v)

theorem Walk.refl {X : Type*} {edge : X → X → Prop} (x : X) : Walk edge 0 x x :=
  WeightedWalk.Walk.nil x

theorem Walk.snoc {X : Type*} {edge : X → X → Prop}
    {n : ℕ} {x y z : X} (p : Walk edge n x y) (q : edge y z) : Walk edge (n + 1) x z := by
  have step : Walk edge 1 y z := WeightedWalk.Walk.cons ⟨rfl, q⟩ (.nil z)
  exact WeightedWalk.Walk.append p step

theorem Walk.append {X : Type*} {edge : X → X → Prop} {m n : ℕ} {x y z : X}
    (p : Walk edge m x y) (q : Walk edge n y z) : Walk edge (m + n) x z :=
  WeightedWalk.Walk.append p q

theorem Walk.map {X Y : Type*} {edge : X → X → Prop} {edge' : Y → Y → Prop}
    {n : ℕ} {x y : X} (p : Walk edge n x y) (f : X → Y)
    (h : ∀ {u v}, edge u v → edge' (f u) (f v)) : Walk edge' n (f x) (f y) := by
  induction p with
  | nil => exact Walk.refl _
  | cons e _ ih => exact WeightedWalk.Walk.cons ⟨e.1, h e.2⟩ ih

def Shortest {Y : Type*} (r : Y → Y → Prop) (n : ℕ) (s t : Y) : Prop :=
  WeightedWalk.ExactDistance (fun w u v ↦ w = 1 ∧ r u v) s t n

def Within {X : Type*} (edge : X → X → Prop) (n : ℕ) (s t : X) : Prop := ∃ m ≤ n, Walk edge m s t

end ResidualFlow
