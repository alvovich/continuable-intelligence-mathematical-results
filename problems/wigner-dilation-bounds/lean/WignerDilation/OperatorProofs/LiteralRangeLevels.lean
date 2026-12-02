import WignerDilation.OperatorProofs.PencilSupportCone
import WignerDilation.OperatorProofs.AffinePencilMembership
import WignerDilation.OperatorProofs.RangeFiniteness

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The support levels are the literal generated UCP levels -/

open Filter Finset Metric Set TopologicalSpace
open scoped Topology CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

open HermitianTraceDuality FiniteMatrixDuality

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d n : ℕ}

/-- Regard a tuple of Hermitian matrices as its tuple of matrices, without changing the norm. -/
def hermitianTupleCoe (X : Fin d → Herm (Fin n)) : Fin d → Matrix (Fin n) (Fin n) ℂ :=
  fun i => (X i).val

@[simp] theorem hermitianTupleCoe_apply (X : Fin d → Herm (Fin n)) (i : Fin d) :
    hermitianTupleCoe X i = (X i).val := rfl

theorem hermitianTupleCoe_norm (X : Fin d → Herm (Fin n)) : ‖hermitianTupleCoe X‖ = ‖X‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (hermitianTupleCoe X))).mpr fun i => ?_)
  · exact norm_le_pi_norm X i
  · exact norm_le_pi_norm (hermitianTupleCoe X) i

theorem hermitianTupleCoe_isometry :
    Isometry (hermitianTupleCoe (d := d) (n := n)) := by
  apply Isometry.of_dist_eq
  intro X Y
  rw [dist_eq_norm, dist_eq_norm]
  exact hermitianTupleCoe_norm (X - Y)

/-- The same matrix range using its canonical Hermitian representatives. -/
def hermitianGeneratedLevel (Y : Fin d → A) (n : ℕ) : Set (Fin d → Herm (Fin n)) :=
  hermitianTupleCoe ⁻¹' generatedMatrixRange Y n

theorem hermitianGeneratedLevel_image {Y : Fin d → A} (self : ∀ i, IsSelfAdjoint (Y i)) :
    hermitianTupleCoe '' hermitianGeneratedLevel Y n = generatedMatrixRange Y n := by
  refine Set.image_preimage_eq_of_subset ?_
  rintro X ⟨φ, hφ⟩
  have hX (i : Fin d) : (X i).IsHermitian := by
    rw [← hφ i]
    exact φ.map_hermitian (self i)
  exact ⟨fun i => ⟨X i, hX i⟩, rfl⟩

theorem hermitianGeneratedLevel_eq_dual {Y : Fin d → A} (self : ∀ i, IsSelfAdjoint (Y i))
    (positive : 0 < n) :
    hermitianGeneratedLevel Y n = dualFeasible (pencilSupportCone (Q := Fin n) Y) := by
  ext X
  change hermitianTupleCoe X ∈ generatedMatrixRange Y n ↔
    ∀ v ∈ pencilSupportCone (Q := Fin n) Y, v.1 X ≤ v.2
  rw [generatedMatrixRange_iff_pencilTest Y self n positive (hermitianTupleCoe X)
      (fun i => (X i).property)]
  constructor
  · rintro law ⟨f, r⟩ ⟨B, hB, ht⟩
    have hp := law ⟨supportCoefficients (B, f), supportCoefficients_selfAdjoint _⟩ hB
    change 0 ≤ (diagonalPairing (supportPencil (fun i => (X i).val) (B, f))).re at hp
    rw [diagonalPairing_supportPencil] at hp
    exact (sub_nonneg.mp hp).trans ht
  · intro valid C pos
    obtain ⟨⟨B, f⟩, eq⟩ := supportCoefficients_surj_selfAdjoint C.val C.property
    have hp : 0 ≤ supportPencil Y (B, f) := by
      change 0 ≤ affineMatrixPencil Y (supportCoefficients (B, f))
      rwa [eq]
    have h := valid (f, hermTrace B) ⟨B, hp, le_rfl⟩
    rw [← eq]
    change 0 ≤ (diagonalPairing (supportPencil (fun i => (X i).val) (B, f))).re
    rw [diagonalPairing_supportPencil]
    exact sub_nonneg.mpr h

theorem hermitianGeneratedLevel_isCompact {Y : Fin d → A} (self : ∀ i, IsSelfAdjoint (Y i))
    (positive : 0 < n) : IsCompact (hermitianGeneratedLevel Y n) := by
  have closed : IsClosed (hermitianGeneratedLevel Y n) := by
    rw [hermitianGeneratedLevel_eq_dual self positive]
    exact dualFeasible_isClosed _
  apply (isCompact_closedBall (0 : Fin d → Herm (Fin n)) (3 * ‖Y‖)).of_isClosed_subset closed
  intro X hX
  apply mem_closedBall_zero_iff.mpr
  rw [← hermitianTupleCoe_norm]
  exact generatedMatrixRange_norm_bound self hX

theorem hermitianGeneratedLevel_nonempty [Nontrivial A] {Y : Fin d → A}
    (self : ∀ i, IsSelfAdjoint (Y i)) (positive : 0 < n) :
    (hermitianGeneratedLevel Y n).Nonempty := by
  rw [hermitianGeneratedLevel_eq_dual self positive]
  exact dualFeasible_pencilSupportCone_nonempty self

/-- The literal level as a nonempty compact set, available at every positive level. -/
noncomputable def compactHermitianGeneratedLevel [Nontrivial A] {Y : Fin d → A}
    (self : ∀ i, IsSelfAdjoint (Y i)) (positive : 0 < n) :
    NonemptyCompacts (Fin d → Herm (Fin n)) where
  carrier := hermitianGeneratedLevel Y n
  isCompact' := hermitianGeneratedLevel_isCompact self positive
  nonempty' := hermitianGeneratedLevel_nonempty self positive

end WignerDilation.OperatorProofs
