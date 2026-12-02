import ExactAtomicMasses.NormalizedAtoms

/-! # Uniformly positive normalization detects the zero matrix measure -/

open Set MeasureTheory
open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n J : Type*} [MeasurableSpace X] [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

theorem matrix_measure_nonneg_and_zero_normalization (H : J → X → Mat) (j₀ : J)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x)
    {y : J → ℝ} {W : VectorMeasure X Mat} (hW : RepresentsMeasured H y W) :
    0 ≤ y j₀ ∧ (y j₀ = 0 → W = 0) := by
  obtain ⟨hpos, g, hg, hWg, hgy⟩ := hW
  let ν := matrixTraceMeasure W hpos
  obtain ⟨f, hf, hWf, hfpos⟩ := exists_positive_matrix_density W hpos
  have heq := Integrable.ae_eq_of_withDensityᵥ_eq hg hf (hWg.trans hWf.symm)
  have hconv : traceTest (H j₀) g =ᵐ[ν] traceTest (H j₀) f := by
    filter_upwards [heq] with x hx
    simp only [traceTest, hx]
  have hlow : (fun _ : X => ε) ≤ᵐ[ν] traceTest (H j₀) f := by
    filter_upwards [hfpos] with x hx
    have h := positive_test_lower_bound (he x) hx.1
    have ht : pair (1 : Mat) (f x) = 1 := by
      simpa [pair, PositiveMatrixMeasure.realTrace] using hx.2
    simpa only [ht, mul_one, traceTest] using h
  have hval := integral_mono_ae (integrable_const ε) ((integrable_congr hconv).mp (hgy j₀).1) hlow
  rw [← integral_congr_ae hconv, (hgy j₀).2, integral_const, smul_eq_mul] at hval
  refine ⟨(mul_nonneg ENNReal.toReal_nonneg hε.le).trans hval, fun hy => ?_⟩
  rw [hy] at hval
  have hzero : ν.real univ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left hval hε) ENNReal.toReal_nonneg
  have hv : ν = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    by_contra h
    exact (ENNReal.toReal_pos h (measure_ne_top _ _)).ne' hzero
  ext1 s hs
  rw [← hWf, withDensityᵥ_apply hf hs]
  change (∫ x in s, f x ∂ν) = 0
  simp [hv]

end ExactAtomicMasses
