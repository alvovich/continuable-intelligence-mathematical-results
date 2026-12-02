import WignerDilation.OperatorProofs.MaximalContourFin
import WignerDilation.OperatorProofs.TreeContourMaximal

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

variable {D : Type*} [Fintype D] [DecidableEq D] {a sigma : Perm D}
variable (ha : IsWickPair a) (T : SimpleGraph (RotationVertex sigma))
variable (hT : T ≤ ribbonSimpleGraph ha.1)

local notation "S" => retainedRibbonDarts ha T hT
local notation "E" => ↥S
local notation "b" => retainedPairing a S (retainedRibbonDarts_iff_partner ha T hT)
local notation "f" => (retainedRotation sigma S * b)

/-- In any chart following the actual retained contour, the original Wick pairings admit
leaf removal. -/
theorem retainedWickChart_adjacentPairRemoval [Nontrivial (RotationVertex sigma)]
    (ht : T.IsTree) {n : ℕ} (e : Fin n ≃ E) (hchart : ∀ i, e (finRotate n i) = f (e i)) :
    AdjacentPairRemoval (e.symm.permCongr b) (List.finRange n) := by
  have heq : e.symm.permCongr f = finRotate n := by
    apply Perm.ext
    intro i
    rw [permCongr_apply, symm_symm]
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hchart i).symm
  have hW := retainedPairing_isWickPair a S (retainedRibbonDarts_iff_partner ha T hT) ha
  have hfc := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe, card_retainedRibbonDarts] at hfc
  have horig : f * b = retainedRotation sigma S := by
    rw [mul_assoc, ← pow_two, hW.1, mul_one]
  have hcong : finRotate n * e.symm.permCongr b =
      e.symm.permCongr (retainedRotation sigma S) := by
    rw [← heq, ← permCongr_mul, horig]
  refine finRotate_adjacentPairRemoval_of_maximal_orbits _ (isWickPair_permCongr e.symm b hW) hfc ?_
  rw [hcong, ← Nat.card_congr (rotationVertex_permCongr e.symm (retainedRotation sigma S))]
  exact retainedRibbonDarts_maximal_orbits ha T hT ht

end WignerDilation.OperatorProofs
