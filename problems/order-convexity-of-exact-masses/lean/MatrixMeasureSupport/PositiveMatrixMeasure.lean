import MatrixMeasureSupport.ResolventParameters
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Positive matrix-valued measures and their actual vector integrals -/

noncomputable section
namespace MatrixMeasureSupport.PositiveMatrixMeasure
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal NNReal
variable {𝕜 Q X : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]
attribute [local instance] ResolventParameters.matrixRealNormedSpace
  ResolventParameters.matrixRealNormedAlgebra

omit [Fintype Q] in
variable [Finite Q] in
/-- Loewner order is closed in the actual matrix topology. -/
instance matrixOrderClosed : OrderClosedTopology (Matrix Q Q 𝕜) :=
  ⟨isClosed_le_of_isClosed_nonneg (by
    simpa only [Matrix.nonneg_iff_posSemidef] using
      (MatrixParameterCompact.positive_cone_closed (𝕜 := 𝕜) (N := Q)))⟩

/-- Real trace as an actual continuous linear functional. -/
def realTrace : Matrix Q Q 𝕜 →L[ℝ] ℝ :=
  RCLike.reCLM.comp (Matrix.traceLinearMap Q ℝ 𝕜).toContinuousLinearMap

/-- The real trace dominates the Euclidean operator norm on the positive cone. -/
theorem norm_le_real_trace {A : Matrix Q Q 𝕜} (hA : A.PosSemidef) :
    ‖A‖ ≤ RCLike.re A.trace := by
  have he : RCLike.re A.trace = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [he]
  conv_lhs => rw [hA.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.norm_ofReal,
    abs_of_nonneg (hA.eigenvalues_nonneg i)] using
    (Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))

/-- Positivity of a matrix-valued measure is imposed on its measurable events. -/
def Positive (W : VectorMeasure X (Matrix Q Q 𝕜)) : Prop :=
  ∀ s, MeasurableSet s → (W s).PosSemidef

/-- The scalar trace measure used only to establish integrability. -/
def traceSigned (W : VectorMeasure X (Matrix Q Q 𝕜)) : SignedMeasure X :=
  W.mapRange realTrace.toAddMonoidHom realTrace.continuous

omit [DecidableEq Q] in
theorem traceSigned_nonneg {W : VectorMeasure X (Matrix Q Q 𝕜)} (hW : Positive W) :
    0 ≤[univ] traceSigned W := by
  classical
  apply (VectorMeasure.le_restrict_univ_iff_le _ _).mpr
  intro s hs
  change 0 ≤ RCLike.re (W s).trace
  exact (norm_nonneg _).trans (norm_le_real_trace (hW s hs))

/-- A positive matrix measure has finite variation; this is derived, not an extra premise. -/
theorem finite_variation {W : VectorMeasure X (Matrix Q Q 𝕜)} (hW : Positive W) :
    IsFiniteMeasure W.variation := by
  let μ := (traceSigned W).toMeasureOfZeroLE univ MeasurableSet.univ (traceSigned_nonneg hW)
  apply isFiniteMeasure_of_le μ
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  have hm : μ s = ENNReal.ofReal (RCLike.re (W s).trace) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]
    congr 1
    simpa only [measureReal_def, Set.univ_inter] using!
      SignedMeasure.toMeasureOfZeroLE_real_apply (traceSigned W)
        (traceSigned_nonneg hW) MeasurableSet.univ hs
  rw [hm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_real_trace (hW s hs))

end MatrixMeasureSupport.PositiveMatrixMeasure
