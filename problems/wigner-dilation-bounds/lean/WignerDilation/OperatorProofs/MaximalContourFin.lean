import WignerDilation.OperatorProofs.MaximalContour
import WignerDilation.OperatorProofs.ContourConjugation
import Mathlib.Data.List.OfFn

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

/-- A full finite contour chart translates a zero-deficit Wick pairing into a leaf-removal word. -/
theorem finRotate_adjacentPairRemoval_of_maximal_orbits {n p : ℕ} (a : Perm (Fin n))
    (ha : IsWickPair a) (hn : n = 2 * p)
    (horbits : Nat.card (RotationVertex (finRotate n * a)) = p + 1) :
    AdjacentPairRemoval a (List.finRange n) := by
  refine adjacentPairRemoval_of_maximal_orbits a (List.finRange n) ha
    (by simpa only [Fintype.card_fin] using hn) List.mem_finRange ?_ ?_
  · rw [List.finRange, List.pairwise_ofFn]
    exact fun _ _ h ↦ h
  · rwa [formPerm_finRange]

end WignerDilation.OperatorProofs
