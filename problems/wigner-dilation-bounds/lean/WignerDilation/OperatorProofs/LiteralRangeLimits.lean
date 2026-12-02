import WignerDilation.OperatorProofs.LiteralRangeLevels
import WignerDilation.OperatorProofs.RationalPencils
import WignerDilation.OperatorProofs.PencilSupportLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Fixed-level Hausdorff convergence of the actual generated matrix ranges -/

open Filter Finset Metric Set TopologicalSpace
open scoped Topology CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

open HermitianTraceDuality

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {Aseq : ℕ → Type*} [∀ k, CStarAlgebra (Aseq k)] [∀ k, PartialOrder (Aseq k)]
  [∀ k, StarOrderedRing (Aseq k)] {d n : ℕ}

private def singleCoordinatePencil (i : Fin d) : HermitianPencilCoefficients (Fin d) (Fin n) :=
  ⟨Pi.single (some i) 1, by
    funext j
    by_cases hj : j = some i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]⟩

omit [PartialOrder A] [StarOrderedRing A] in
private theorem singleCoordinatePencil_apply (Y : Fin d → A) (i : Fin d) (q : Fin n) :
    affineMatrixPencil Y (singleCoordinatePencil (n := n) i).val q q = Y i := by
  rw [affineMatrixPencil_apply]
  let C : Option (Fin d) → Matrix (Fin n) (Fin n) ℂ := Pi.single (some i) 1
  change C none q q • (1 : A) + ∑ j, C (some j) q q • Y j = Y i
  have hzero : C none = 0 := Pi.single_eq_of_ne (by simp : none ≠ some i) _
  have hone : C (some i) = 1 := Pi.single_eq_same _ _
  rw [hzero, Finset.sum_eq_single i]
  · simp [hone]
  · intro j _ neq
    have h : C (some j) = 0 := Pi.single_eq_of_ne (fun eq => neq (Option.some.inj eq)) _
    simp [h]
  · simp

private theorem tuple_bound_of_pencils {Y : (k : ℕ) → Fin d → Aseq k} {Z : Fin d → A}
    (positive : 0 < n) (norms : ∀ C : HermitianPencilCoefficients (Fin d) (Fin n),
      Tendsto (fun k => ‖affineMatrixPencil (Y k) C.val‖) atTop
        (𝓝 ‖affineMatrixPencil Z C.val‖)) :
    ∃ R : ℝ, ∀ k, ‖Y k‖ ≤ R := by
  let q : Fin n := ⟨0, positive⟩
  have coord (i : Fin d) : ∃ r : ℝ, ∀ k, ‖Y k i‖ ≤ r := by
    let C := singleCoordinatePencil (n := n) i
    obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto _ (norms C)).exists_norm_le
    refine ⟨r, fun k => ?_⟩
    have hk : ‖affineMatrixPencil (Y k) C.val q q‖ ≤ ‖affineMatrixPencil (Y k) C.val‖ :=
      CStarMatrix.norm_entry_le_norm
    have eq : affineMatrixPencil (Y k) C.val q q = Y k i :=
      singleCoordinatePencil_apply _ _ _
    rw [eq] at hk
    exact hk.trans ((Real.le_norm_self _).trans (hr _ ⟨k, rfl⟩))
  choose r hr using coord
  let R := ∑ i, r i
  have nonneg (i : Fin d) : 0 ≤ r i := (norm_nonneg (Y 0 i)).trans (hr i 0)
  refine ⟨R, fun k => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => nonneg i)).mpr
    (fun i => (hr i k).trans ?_)⟩
  exact Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)

variable [Nontrivial A] [∀ k, Nontrivial (Aseq k)]

/-- At every fixed positive level, convergence of all affine self-adjoint pencil norms
gives Hausdorff convergence of the literal generated matrix ranges. -/
theorem generatedMatrixRange_hausdorff_of_affine_norms
    {Y : (k : ℕ) → Fin d → Aseq k} {Z : Fin d → A} (positive : 0 < n)
    (selfY : ∀ k i, IsSelfAdjoint (Y k i)) (selfZ : ∀ i, IsSelfAdjoint (Z i))
    (norms : ∀ C : HermitianPencilCoefficients (Fin d) (Fin n),
      Tendsto (fun k => ‖affineMatrixPencil (Y k) C.val‖) atTop
        (𝓝 ‖affineMatrixPencil Z C.val‖)) :
    Tendsto (fun k => Metric.hausdorffDist (generatedMatrixRange (Y k) n)
      (generatedMatrixRange Z n)) atTop (𝓝 0) := by
  let K k := compactHermitianGeneratedLevel (selfY k) positive
  let L := compactHermitianGeneratedLevel selfZ positive
  obtain ⟨R, bounds⟩ := tuple_bound_of_pencils positive norms
  let W := closedBall (0 : Fin d → Herm (Fin n)) (3 * R)
  have small (k : ℕ) : (K k : Set _) ⊆ W := by
    intro X hx
    apply mem_closedBall_zero_iff.mpr
    rw [← hermitianTupleCoe_norm]
    exact (generatedMatrixRange_norm_bound (selfY k) hx).trans
      (mul_le_mul_of_nonneg_left (bounds k) (by norm_num))
  have prenorms (v : Herm (Fin n) × ((Fin d → Herm (Fin n)) →L[ℝ] ℝ)) :
      Tendsto (fun k => ‖supportPencil (Y k) v‖) atTop (𝓝 ‖supportPencil Z v‖) :=
    norms ⟨supportCoefficients v, supportCoefficients_selfAdjoint v⟩
  have h : Tendsto K atTop (𝓝 L) := tendsto_pencil_sets_of_affine_norms selfY selfZ prenorms
    (fun k => hermitianGeneratedLevel_eq_dual (selfY k) positive)
    (hermitianGeneratedLevel_eq_dual selfZ positive) (isCompact_closedBall _ _) small
  have image_dist (k : ℕ) :
      Metric.hausdorffDist (generatedMatrixRange (Y k) n)
        (generatedMatrixRange Z n) = dist (K k) L := by
    rw [← hermitianGeneratedLevel_image (selfY k), ← hermitianGeneratedLevel_image selfZ]
    exact Metric.hausdorffDist_image hermitianTupleCoe_isometry
  simp_rw [image_dist]
  simpa only [dist_self] using h.dist (tendsto_const_nhds (x := L))

end WignerDilation.OperatorProofs
