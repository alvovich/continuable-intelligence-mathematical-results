import ExactAtomicMasses.PositiveDensity
import OrderConvexMasses.Boundary
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-! # Reference-independent contraction against actual positive matrix measures -/

namespace OrderConvexMasses

open Matrix MeasureTheory Set
open MatrixMeasureSupport
open ExactAtomicMasses
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n : Type*} [MeasurableSpace X] [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

noncomputable def traceTest (H : X → Mat n) (f : X → Mat n) : X → ℝ :=
  fun x => pair (H x) (f x)

noncomputable def liftedDensity (σ τ : Measure X) (f : X → Mat n) : X → Mat n :=
  fun x => (σ.rnDeriv τ x).toReal • f x

theorem liftedDensity_integrable {σ τ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (ha : σ ≪ τ) {f : X → Mat n} (hf : Integrable f σ) :
    Integrable (liftedDensity σ τ f) τ :=
  (integrable_rnDeriv_smul_iff ha).mpr hf

theorem liftedDensity_vectorMeasure {σ τ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (ha : σ ≪ τ) {f : X → Mat n} (hf : Integrable f σ) :
    τ.withDensityᵥ (liftedDensity σ τ f) = σ.withDensityᵥ f :=
  MeasureTheory.withDensityᵥ_rnDeriv_smul ha hf

omit [DecidableEq n] in
theorem liftedTraceTest_integrable {σ τ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (ha : σ ≪ τ) (H f : X → Mat n) :
    Integrable (traceTest H (liftedDensity σ τ f)) τ ↔ Integrable (traceTest H f) σ := by
  have he : traceTest H (liftedDensity σ τ f) =
      fun x => (σ.rnDeriv τ x).toReal * traceTest H f x := by
    funext x
    exact pair_smul (H x) (f x) (σ.rnDeriv τ x).toReal
  rw [he]
  exact integrable_toReal_rnDeriv_mul_iff ha

omit [DecidableEq n] in
theorem liftedTraceTest_integral {σ τ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (ha : σ ≪ τ) (H f : X → Mat n) :
    ∫ x, traceTest H (liftedDensity σ τ f) x ∂τ = ∫ x, traceTest H f x ∂σ := by
  simp only [traceTest, liftedDensity, pair_smul]
  exact integral_toReal_rnDeriv_mul ha

/-- Contraction integrability and value depend on the represented vector measure alone. -/
theorem traceTest_reference_independent (H : X → Mat n)
    {σ τ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure τ] {f g : X → Mat n}
    (hf : Integrable f σ) (hg : Integrable g τ) (hfg : σ.withDensityᵥ f = τ.withDensityᵥ g) :
    (Integrable (traceTest H f) σ ↔ Integrable (traceTest H g) τ) ∧
      (∫ x, traceTest H f x ∂σ) = ∫ x, traceTest H g x ∂τ := by
  let ρ := σ + τ
  let : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hσ : σ ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hτ : τ ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμ : ρ.withDensityᵥ (liftedDensity σ ρ f) = ρ.withDensityᵥ (liftedDensity τ ρ g) := by
    rw [liftedDensity_vectorMeasure hσ hf, liftedDensity_vectorMeasure hτ hg, hfg]
  have hd := Integrable.ae_eq_of_withDensityᵥ_eq (liftedDensity_integrable hσ hf)
    (liftedDensity_integrable hτ hg) hμ
  have hTest : traceTest H (liftedDensity σ ρ f) =ᵐ[ρ] traceTest H (liftedDensity τ ρ g) := by
    filter_upwards [hd] with x hx
    simp [traceTest, hx]
  exact ⟨(liftedTraceTest_integrable hσ H f).symm.trans
      ((integrable_congr hTest).trans (liftedTraceTest_integrable hτ H g)),
    (liftedTraceTest_integral hσ H f).symm.trans
      ((integral_congr_ae hTest).trans (liftedTraceTest_integral hτ H g))⟩

/-- Exact representation on an arbitrary family of measurable Hermitian tests. The predicate
integrates the contracted scalar density, as in the definition of matricial moment data. -/
def RepresentsMeasured {ι : Type*} (H : ι → X → Mat n) (y : ι → ℝ)
    (W : VectorMeasure X (Mat n)) : Prop :=
  ∃ hW : PositiveMatrixMeasure.Positive W, ∃ f : X → Mat n,
    Integrable f (matrixTraceMeasure W hW) ∧ (matrixTraceMeasure W hW).withDensityᵥ f = W ∧
      ∀ i, Integrable (traceTest (H i) f) (matrixTraceMeasure W hW) ∧
        (∫ x, traceTest (H i) f x ∂matrixTraceMeasure W hW) = y i

/-- An arbitrary finite reference density computes precisely the same original moments. -/
theorem representsMeasured_of_density {ι : Type*} (H : ι → X → Mat n) (y : ι → ℝ)
    (W : VectorMeasure X (Mat n)) (hW : PositiveMatrixMeasure.Positive W)
    {σ : Measure X} [IsFiniteMeasure σ] {f : X → Mat n}
    (hf : Integrable f σ) (hμ : σ.withDensityᵥ f = W)
    (hy : ∀ i, Integrable (traceTest (H i) f) σ ∧ (∫ x, traceTest (H i) f x ∂σ) = y i) :
    RepresentsMeasured H y W := by
  classical
  obtain ⟨g, hg, hWg, _⟩ := exists_positive_matrix_density W hW
  refine ⟨hW,g,hg,hWg,fun i => ?_⟩
  have ht := traceTest_reference_independent (H i) hf hg (hμ.trans hWg.symm)
  exact ⟨ht.1.mp (hy i).1, ht.2.symm.trans (hy i).2⟩

theorem representsMeasured_posDensity {ι : Type*} (H : ι → X → Mat n) (y : ι → ℝ)
    {W : VectorMeasure X (Mat n)} (h : RepresentsMeasured H y W) :
    ∃ hW : PositiveMatrixMeasure.Positive W, ∃ f : X → Mat n,
      Integrable f (matrixTraceMeasure W hW) ∧ (matrixTraceMeasure W hW).withDensityᵥ f = W ∧
      (∀ᵐ x ∂matrixTraceMeasure W hW, 0 ≤ f x) ∧
      ∀ i, Integrable (traceTest (H i) f) (matrixTraceMeasure W hW) ∧
        (∫ x, traceTest (H i) f x ∂matrixTraceMeasure W hW) = y i := by
  classical
  obtain ⟨hW,g,hg,hWg,hh⟩ := h
  obtain ⟨f,hf,hWf,hpos⟩ := exists_positive_matrix_density W hW
  refine ⟨hW,f,hf,hWf,hpos.mono (fun x hx => hx.1.nonneg),fun i => ?_⟩
  have he := Integrable.ae_eq_of_withDensityᵥ_eq hg hf (hWg.trans hWf.symm)
  have he' : traceTest (H i) g =ᵐ[matrixTraceMeasure W hW] traceTest (H i) f := by
    filter_upwards [he] with x hx
    simp [traceTest, hx]
  exact ⟨(integrable_congr he').mp (hh i).1, (integral_congr_ae he').symm.trans (hh i).2⟩

end OrderConvexMasses
