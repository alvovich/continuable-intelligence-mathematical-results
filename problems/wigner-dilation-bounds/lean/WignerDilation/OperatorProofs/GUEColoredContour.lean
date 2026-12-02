import WignerDilation.OperatorProofs.AdjacentColorPairs
import WignerDilation.OperatorProofs.ContourTreeSize
import WignerDilation.OperatorProofs.ContourOverrides
import Mathlib.GroupTheory.Perm.Fin

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

/-- A Wick pairing with original square-factor colors, constant along every Wick pair. -/
abbrev ColoredGUEWick (p d : ℕ) :=
  {X : (Perm (Fin (2 * p))) × (Fin p → Fin d) //
    IsWickPair X.1 ∧ ∀ x, doubledColor X.2 (X.1 x) = doubledColor X.2 x}

variable {p d : ℕ}

def coloredGUEWickRotation (X : ColoredGUEWick p d) : Perm (Fin (2 * p)) :=
  finRotate (2 * p) * X.val.1

noncomputable def coloredGUEWickDeficit (X : ColoredGUEWick p d) : ℕ :=
  p + 1 - Nat.card (RotationVertex (coloredGUEWickRotation X))

theorem finRotate_sameCycle_of_positive_pair_count (hp : 0 < p) (u v : Fin (2 * p)) :
    (finRotate (2 * p)).SameCycle u v := by
  have h₂ : 2 ≤ 2 * p := by omega
  have hn (i : Fin (2 * p)) : finRotate (2 * p) i ≠ i := by
    rw [← Perm.mem_support, support_finRotate_of_le h₂]
    exact Finset.mem_univ _
  exact (isCycle_finRotate_of_le h₂).sameCycle (hn u) (hn v)

noncomputable def coloredGUEWickTree (hp : 0 < p) (X : ColoredGUEWick p d) :
    {T : SimpleGraph (RotationVertex (coloredGUEWickRotation X)) //
      T ≤ ribbonSimpleGraph X.prop.1.1 ∧ T.IsTree} := by
  let : Nonempty (Fin (2 * p)) := ⟨⟨0, by omega⟩⟩
  let h := exists_ribbon_spanningTree X.prop.1.1
    (finRotate_sameCycle_of_positive_pair_count hp)
  exact ⟨h.choose, h.choose_spec⟩

noncomputable def coloredGUEWickRetained (hp : 0 < p) (X : ColoredGUEWick p d) :
    Finset (Fin (2 * p)) :=
  retainedRibbonDarts X.prop.1 (coloredGUEWickTree hp X).val (coloredGUEWickTree hp X).prop.1

/-- The spanning tree removes exactly twice the original rotation orbit deficit. -/
theorem card_coloredGUEWickRemoved (hp : 0 < p) (X : ColoredGUEWick p d) :
    (coloredGUEWickRetained hp X)ᶜ.card = 2 * coloredGUEWickDeficit X := by
  unfold coloredGUEWickRetained coloredGUEWickDeficit
  have h := card_removed_ribbonDarts (Fintype.card_fin _) X.prop.1
    (coloredGUEWickTree hp X).val (coloredGUEWickTree hp X).prop.1
    (coloredGUEWickTree hp X).prop.2
  convert h using 2
  ext x
  simp only [Finset.mem_compl]

theorem mem_coloredGUEWickRetained_iff (hp : 0 < p) (X : ColoredGUEWick p d) (x : Fin (2 * p)) :
    x ∈ coloredGUEWickRetained hp X ↔ X.val.1 x ∈ coloredGUEWickRetained hp X :=
  retainedRibbonDarts_iff_partner X.prop.1 (coloredGUEWickTree hp X).val
    (coloredGUEWickTree hp X).prop.1 x

noncomputable def coloredGUEWickRetainedPairing (hp : 0 < p) (X : ColoredGUEWick p d) :
    Perm ↥(coloredGUEWickRetained hp X) :=
  retainedPairing X.val.1 _ (mem_coloredGUEWickRetained_iff hp X)

noncomputable def coloredGUEWickFace (hp : 0 < p) (X : ColoredGUEWick p d) :
    Perm ↥(coloredGUEWickRetained hp X) :=
  retainedRotation (coloredGUEWickRotation X) _ * coloredGUEWickRetainedPairing hp X

theorem nontrivial_coloredGUEWickRotation_of_retained_nonempty (hp : 0 < p)
    (X : ColoredGUEWick p d) (hS : (coloredGUEWickRetained hp X).Nonempty) :
    Nontrivial (RotationVertex (coloredGUEWickRotation X)) := by
  let T := coloredGUEWickTree hp X
  let : Fintype (RotationVertex (coloredGUEWickRotation X)) := Fintype.ofFinite _
  have h := Fintype.one_lt_card_iff_nontrivial
    (α := RotationVertex (coloredGUEWickRotation X))
  apply h.mp
  have hC := (SimpleGraph.isTree_iff_connected_and_card.mp T.prop.2).2
  have hR := card_retainedRibbonDarts X.prop.1 T.val T.prop.1
  have hP := Finset.card_pos.mpr hS
  change 0 < (retainedRibbonDarts X.prop.1 T.val T.prop.1).card at hP
  rw [hR] at hP
  rw [← Nat.card_eq_fintype_card]
  omega

open Classical in
/-- The contour permutation only changes at the verified number of sparse successor entries. -/
theorem card_coloredGUEWickFace_changes (hp : 0 < p) (X : ColoredGUEWick p d) :
    Fintype.card {x : ↥(coloredGUEWickRetained hp X) //
      coloredGUEWickFace hp X x ≠
        retainedRotation (finRotate (2 * p)) (coloredGUEWickRetained hp X) x} ≤
      (coloredGUEWickRetained hp X)ᶜ.card := by
  classical
  rw [Fintype.card_subtype]
  have h := card_retained_face_overrides_le X.val.1 (finRotate (2 * p))
    (coloredGUEWickRetained hp X) X.prop.1 (mem_coloredGUEWickRetained_iff hp X)
  convert h using 1
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Subtype.ext_iff]
  rfl

end WignerDilation.OperatorProofs
