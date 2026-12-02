import WignerDilation.OperatorProofs.RetainedTreeFace

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

variable {D : Type*} [Fintype D] [DecidableEq D] {a sigma : Perm D}

omit [Fintype D] [DecidableEq D] in
private theorem card_orbits_eq_of_surjective {E : Type*} (p : Perm D) (f : D → E)
    (h : ∀ x y, p.SameCycle x y ↔ f x = f y) (hs : Function.Surjective f) :
    Nat.card (RotationVertex p) = Nat.card E := by
  let q : RotationVertex p → E := Quotient.lift f (fun x y hr ↦ (h x y).mp hr)
  have hq : Function.Bijective q := by
    constructor
    · intro x y he
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((h _ _).mpr he)
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨rotationVertex p x, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective q hq)

/-- The retained pairing along the tree has exactly the maximal rotation orbit count. -/
theorem retainedRibbonDarts_maximal_orbits [Nontrivial (RotationVertex sigma)]
    (ha : IsWickPair a) (T : SimpleGraph (RotationVertex sigma))
    (hT : T ≤ ribbonSimpleGraph ha.1) (ht : T.IsTree) :
    Nat.card (RotationVertex (retainedRotation sigma (retainedRibbonDarts ha T hT))) =
      Nat.card T.edgeSet + 1 := by
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [card_orbits_eq_of_surjective _ _
    (retainedRotation_sameCycle sigma (retainedRibbonDarts ha T hT))
    (retainedRibbonDarts_rotation_surjective ha T hT ht)]
  omega

end WignerDilation.OperatorProofs
