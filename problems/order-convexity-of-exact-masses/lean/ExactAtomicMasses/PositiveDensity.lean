import ExactAtomicMasses.FiniteDensity
import MatrixMeasureSupport.PositiveMatrixMeasure
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Topology.Algebra.Module.TopDualPairing

/-! # Positive finite-dimensional measures have positive densities -/

open MeasureTheory Set
open Filter
open scoped ENNReal

namespace ExactAtomicMasses

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positivity of every measurable-set integral in a closed cone forces pointwise
positivity of the density almost everywhere. -/
theorem ae_mem_cone_of_integrals_mem (K : ProperCone ℝ E) {ν : Measure X}
    {f : X → E} (hf : Integrable f ν)
    (hfK : ∀ s, MeasurableSet s → (∫ x in s, f x ∂ν) ∈ K) :
    ∀ᵐ x ∂ν, f x ∈ K := by
  let pair := topDualPairing ℝ E
  let D := ProperCone.dual pair.flip (K : Set E)
  obtain ⟨u, hu, hdu⟩ := TopologicalSpace.exists_countable_dense D
  let := hu.to_subtype
  have H (l : D) : ∀ᵐ x ∂ν, 0 ≤ l.val (f x) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (l.val.integrable_comp hf)
    intro s hs _
    rw [l.val.integral_comp_comm hf.integrableOn]
    exact l.property (hfK s hs)
  have hall : ∀ᵐ x ∂ν, ∀ l : u, 0 ≤ l.val.val (f x) :=
    ae_all_iff.mpr (fun l : u => H l.val)
  filter_upwards [hall] with x hx
  rw [← K.dual_dual_flip pair]
  intro l hl
  let funEval : D → ℝ := fun a => a.val (f x)
  have hclosed : IsClosed {a : D | 0 ≤ funEval a} :=
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ ℝ (f x)).continuous.comp
      continuous_subtype_val)
  exact closure_minimal (fun a ha => hx ⟨a, ha⟩) hclosed (hdu ⟨l, hl⟩)

open MatrixMeasureSupport
open PositiveMatrixMeasure
section MatrixDensity

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Q : Type*} [Fintype Q]
attribute [local instance] ResolventParameters.matrixRealNormedSpace

/-- The scalar trace measure of a positive Hermitian matrix-valued measure. -/
noncomputable def matrixTraceMeasure (W : VectorMeasure X (Matrix Q Q ℂ))
    (hW : Positive W) : Measure X :=
  (traceSigned W).toMeasureOfZeroLE univ MeasurableSet.univ (traceSigned_nonneg hW)

instance (W : VectorMeasure X (Matrix Q Q ℂ)) (hW : Positive W) :
    IsFiniteMeasure (matrixTraceMeasure W hW) := by
  unfold matrixTraceMeasure
  infer_instance

theorem matrixTraceMeasure_real (W : VectorMeasure X (Matrix Q Q ℂ))
    (hW : Positive W) {s : Set X} (hs : MeasurableSet s) :
    (matrixTraceMeasure W hW).real s = realTrace (W s) := by
  rw [matrixTraceMeasure, SignedMeasure.toMeasureOfZeroLE_real_apply _ _
    MeasurableSet.univ hs, Set.univ_inter]
  rfl

private theorem matrixTraceMeasure_ac (W : VectorMeasure X (Matrix Q Q ℂ))
    (hW : Positive W) : W ≪ᵥ (matrixTraceMeasure W hW).toENNRealVectorMeasure := by
  classical
  intro s hs
  by_cases sm : MeasurableSet s
  · have hzero : (matrixTraceMeasure W hW).real s = 0 := by
      rw [MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable sm] at hs
      simp [measureReal_def, hs]
    have hnorm := norm_le_real_trace (hW s sm)
    change ‖W s‖ ≤ realTrace (W s) at hnorm
    rw [← matrixTraceMeasure_real W hW sm, hzero] at hnorm
    exact norm_le_zero_iff.mp hnorm
  · exact W.not_measurable sm

/-- Matrix-measure positivity yields a PSD density of trace one for the actual trace measure. -/
theorem exists_positive_matrix_density [DecidableEq Q] (W : VectorMeasure X (Matrix Q Q ℂ))
    (hW : Positive W) :
    ∃ f : X → Matrix Q Q ℂ, Integrable f (matrixTraceMeasure W hW) ∧
      (matrixTraceMeasure W hW).withDensityᵥ f = W ∧
      ∀ᵐ x ∂matrixTraceMeasure W hW, (f x).PosSemidef ∧ realTrace (f x) = 1 := by
  classical
  let ν := matrixTraceMeasure W hW
  obtain ⟨f, hf, hd⟩ := exists_vectorMeasure_density W ν (matrixTraceMeasure_ac W hW)
  have hset (s : Set X) (hs : MeasurableSet s) : (∫ x in s, f x ∂ν) = W s := by
    rw [← withDensityᵥ_apply hf hs, hd]
  have hp := ae_mem_cone_of_integrals_mem (ProperCone.positive ℝ (Matrix Q Q ℂ)) hf
    (fun s hs => (hset s hs).symm ▸ (hW s hs).nonneg)
  have ht : (fun x => realTrace (f x)) =ᵐ[ν] fun _ => (1 : ℝ) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (realTrace.integrable_comp hf) (integrable_const (1 : ℝ))
    intro s hs _
    rw [realTrace.integral_comp_comm hf.integrableOn, hset s hs, setIntegral_const, smul_eq_mul,
      mul_one]
    exact (matrixTraceMeasure_real W hW hs).symm
  refine ⟨f, hf, hd, ?_⟩
  filter_upwards [hp, ht] with x hpos htrace
  exact ⟨Matrix.nonneg_iff_posSemidef.mp hpos, htrace⟩

end MatrixDensity

end ExactAtomicMasses
