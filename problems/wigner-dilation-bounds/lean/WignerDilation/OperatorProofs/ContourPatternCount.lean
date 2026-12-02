import WignerDilation.OperatorProofs.ContourBlockPattern
import WignerDilation.OperatorProofs.WickPairCount

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D ι : Type*} [LinearOrder D]

def CompatibleContourPair (blocks : List (ContourBlock D)) (a : Perm D × (D → ι)) : Prop :=
  IsWickPair a.1 ∧ AdjacentPairRemoval a.1 (blocks.flatMap ContourBlock.darts) ∧
    (∀ x, a.2 (a.1 x) = a.2 x) ∧ (∀ x ∈ blocks, x.sharedColor a.2)

omit [LinearOrder D] in
private theorem involutive_of_isWickPair {a : Perm D} (ha : IsWickPair a) :
    Function.Involutive a := by
  intro x
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
    congrArg (fun f : Perm D ↦ f x) ha.1

/-- The sharp Fock cardinal estimate for all colored matchings of a prescribed contour. -/
theorem realCard_compatibleContourPairs_le [Finite D] [Fintype ι] [Nonempty ι]
    (blocks : List (ContourBlock D)) (hall : ∀ x, x ∈ blocks.flatMap ContourBlock.darts)
    (s : ℕ) (hs : (blocks.map ContourBlock.isPair).count false ≤ s) :
    (Nat.card {a : Perm D × (D → ι) // CompatibleContourPair blocks a} : ℝ) ≤
      (1 + Real.sqrt (Fintype.card ι)) ^ (blocks.flatMap ContourBlock.darts).length *
        (2 : ℝ) ^ s := by
  classical
  let w := blocks.map ContourBlock.isPair
  let f (a : {a : Perm D × (D → ι) // CompatibleContourPair blocks a}) :
      {x : ContourWordChoice ι w // ReturningContourChoice w x} :=
    ⟨contourPatternChoice blocks a.val.2 (fun x ↦ decide (¬ x < a.val.1 x)),
      contourPatternChoice_returning blocks a.val.1 a.prop.2.1
        (involutive_of_isWickPair a.prop.1) a.val.2 a.prop.2.2.1 a.prop.2.2.2⟩
  have hf : Function.Injective f := by
    intro a b he
    have h :=
      (contourPatternChoice_eq_iff blocks a.val.1 b.val.1 a.val.2 b.val.2 hall
        a.prop.2.1 b.prop.2.1 (involutive_of_isWickPair a.prop.1)
        (involutive_of_isWickPair b.prop.1) a.prop.1.2 a.prop.2.2.2 b.prop.2.2.2).mp
        (congrArg Subtype.val he)
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hcard := Nat.card_le_card_of_injective f hf
  have hbound := card_returningContourChoice_le (ι := ι) w s hs
  rw [length_contourBlockDarts]
  exact (Nat.cast_le.mpr hcard).trans hbound

end WignerDilation.OperatorProofs
