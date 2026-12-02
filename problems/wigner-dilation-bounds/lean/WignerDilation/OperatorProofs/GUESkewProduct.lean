import WignerDilation.OperatorProofs.GUEUnitaryInvariance
import Mathlib.MeasureTheory.Measure.Prod

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {N : ℕ} {α : Type*} [MeasurableSpace α]

private theorem measurable_complex_mk {β : Type*} [MeasurableSpace β]
    {x y : β → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun b ↦ Complex.mk (x b) (y b)) := by
  have h : (fun b ↦ Complex.mk (x b) (y b)) =
      fun b ↦ (x b : ℂ) + (y b : ℂ) * Complex.I := by
    funext b
    apply Complex.ext <;> simp
  rw [h]
  fun_prop

theorem measurable_gueMatrix_entry (i j : Fin N) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦ gueMatrix g i j) := by
  unfold gueMatrix
  split_ifs
  · fun_prop
  · exact measurable_complex_mk (by fun_prop) (by fun_prop)
  · exact measurable_complex_mk (by fun_prop) (by fun_prop)

private theorem measurable_conjugated_gue_entry
    (U : α → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i j, Measurable (fun a ↦ U a i j))
    (i j : Fin N) :
    Measurable (fun p : α × (Fin N × Fin N → ℝ) ↦ (U p.1 * gueMatrix p.2 * (U p.1)ᴴ) i j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hu (k l : Fin N) : Measurable (fun p : α × (Fin N × Fin N → ℝ) ↦ U p.1 k l) :=
    (hU k l).comp measurable_fst
  have hg (k l : Fin N) : Measurable (fun p : α × (Fin N × Fin N → ℝ) ↦ gueMatrix p.2 k l) :=
    (measurable_gueMatrix_entry k l).comp measurable_snd
  fun_prop

/-- The real coordinates of random unitary conjugation are jointly measurable. -/
theorem measurable_gueConjugation
    (U : α → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i j, Measurable (fun a ↦ U a i j)) :
    Measurable (fun p : α × (Fin N × Fin N → ℝ) ↦
      gueCoordinatesOf (U p.1 * gueMatrix p.2 * (U p.1)ᴴ)) := by
  apply measurable_pi_lambda
  rintro ⟨i, j⟩
  have hA (k l : Fin N) := measurable_conjugated_gue_entry U hU k l
  unfold gueCoordinatesOf
  split_ifs
  · exact (Complex.continuous_re.measurable.comp (hA i j)).const_mul _
  · exact (Complex.continuous_re.measurable.comp (hA i j)).const_mul _
  · exact (Complex.continuous_im.measurable.comp (hA j i)).const_mul _

/-- Conditioning on the variable that selects the conjugating unitary preserves the whole
product law. In particular, the transformed GUE remains independent of that variable. -/
theorem measurePreserving_independent_gueConjugation
    (hN : 0 < N) (ν : Measure α) [SFinite ν]
    (U : α → Matrix (Fin N) (Fin N) ℂ) (hm : ∀ i j, Measurable (fun a ↦ U a i j))
    (hL : ∀ a, (U a)ᴴ * U a = 1) (hR : ∀ a, U a * (U a)ᴴ = 1) :
    MeasurePreserving (fun p : α × (Fin N × Fin N → ℝ) ↦
      (p.1, gueCoordinatesOf (U p.1 * gueMatrix p.2 * (U p.1)ᴴ)))
      (ν.prod (standardGaussianCoordinates (Fin N × Fin N)))
      (ν.prod (standardGaussianCoordinates (Fin N × Fin N))) := by
  let : IsProbabilityMeasure (standardGaussianCoordinates (Fin N × Fin N)) := by
    unfold standardGaussianCoordinates
    infer_instance
  exact (MeasurePreserving.id ν).skew_product (measurable_gueConjugation U hm)
    (Filter.Eventually.of_forall fun a ↦
      standardGaussianCoordinates_map_gueConjugation hN (U a) (hL a) (hR a))

end WignerDilation.OperatorProofs
