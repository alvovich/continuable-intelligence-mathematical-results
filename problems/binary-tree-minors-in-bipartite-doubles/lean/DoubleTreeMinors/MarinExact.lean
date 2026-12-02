import DoubleTreeMinors.Marin
import DoubleTreeMinors.BinaryUpper

/-! # Exact minimum buffer on the original binary tree family -/

open Finset

namespace DoubleTreeMinors.Binary

/-- The number of original base vertices. -/
theorem node_card (h : ℕ) : Fintype.card (Node h) = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have c : Fintype.card (Node (h + 1)) = Fintype.card (Option (Bool × Node h)) :=
      Fintype.card_congr (Equiv.refl (Option (Bool × Node h)))
    rw [c, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    have pos : 0 < (2 : ℕ) ^ (h + 1) := pow_pos (by decide) _
    omega

/-- Each of the two maximum independent sets contains one vertex for every base vertex. -/
theorem marin_side_card (h : ℕ) (b : Bool) :
    (marinSide h b).card = 2 ^ (h + 1) - 1 := by
  rw [← node_card]
  simp [marinSide, side]

/-- The exact TAR loss for the original two maximum sets is one plus half-height rounded up. -/
theorem marin_exact_buffer (h b : ℕ) :
    TarReach (marinGraph h) ((marinSide h false).card - b)
      (marinSide h false) (marinSide h true) ↔ 1 + (h + 1) / 2 ≤ b := by
  have count : (marinSide h false).card = Fintype.card (Node h) :=
    (marin_side_card h false).trans (node_card h).symm
  rw [count, marinSide, marinSide, tar_map_iso_iff, side_tar_iff_pathwidth, exact_pathwidth]
  omega

end DoubleTreeMinors.Binary
