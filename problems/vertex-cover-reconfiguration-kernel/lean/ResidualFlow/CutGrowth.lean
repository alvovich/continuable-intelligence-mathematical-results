import ResidualFlow.WalkModel

/-! # Incoming directed cuts -/

namespace ResidualFlow

open Finset

variable {V A : Type*} [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Incoming cut of a vertex set, with parallel arcs counted separately. -/
def enteringArcs (R : Finset A) (X : Finset V) : Finset A :=
  R.filter fun a => head a ∈ X ∧ tail a ∉ X

omit [DecidableEq A] in
@[simp] theorem mem_enteringArcs {R : Finset A} {X : Finset V} {a : A} :
    a ∈ enteringArcs tail head R X ↔ a ∈ R ∧ head a ∈ X ∧ tail a ∉ X := by
  simp [enteringArcs]

end ResidualFlow
