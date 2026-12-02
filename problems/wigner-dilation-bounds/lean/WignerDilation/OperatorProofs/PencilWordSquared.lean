import WignerDilation.OperatorProofs.PencilWordAdjoint

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

private theorem integrable_normalizedGUEWord_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {d N m n : ℕ}
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) (e : Fin (n + 1) → Fin d) :
    Integrable (fun ω ↦ normalizedGUEWord (fun j ↦ g j ω) c *
      normalizedGUEWord (fun j ↦ g j ω) e) μ := by
  let D := Fin (m + 1) ⊕ Fin (n + 1)
  let color := Sum.elim c e
  let gamma := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
  have h (ω : Ω) : normalizedGUEWord (fun j ↦ g j ω) c *
      normalizedGUEWord (fun j ↦ g j ω) e =
      (((N : ℂ)⁻¹) ^ 2) * (∑ v : D → Fin N, ∏ j,
        gueMatrix (fun s ↦ g (color j, s) ω) (v j) (v (gamma j))) := by
    rw [← trace_twoWord_as_twoFace (fun j ↦ g j ω) c e]
    unfold normalizedGUEWord
    ring
  simp_rw [h]
  refine (integrable_finsetSum _ fun v _ ↦ ?_).const_mul _
  exact integrable_gue_entry_product g hg color v (fun j ↦ v (gamma j))

/-- The variance of one complex trace word is the real part of its covariance
with the reversed word, which is its exact pointwise conjugate. -/
theorem normalizedGUEWord_square_fluctuation_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {d N m : ℕ}
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    let X ω := normalizedGUEWord (fun j ↦ g j ω) c
    let Y ω := normalizedGUEWord (fun j ↦ g j ω) (fun i ↦ c i.rev)
    let C := ∫ ω, X ω ∂μ
    let E := ∫ ω, Y ω ∂μ
    Integrable (fun ω ↦ ‖X ω - C‖ ^ 2) μ ∧
      (∫ ω, ‖X ω - C‖ ^ 2 ∂μ) = ((∫ ω, X ω * Y ω ∂μ) - C * E).re := by
  let : IsProbabilityMeasure μ := hI.isProbabilityMeasure
  let X (ω : Ω) := normalizedGUEWord (fun j ↦ g j ω) c
  let Y (ω : Ω) := normalizedGUEWord (fun j ↦ g j ω) (fun i ↦ c i.rev)
  let C : ℂ := ∫ ω, X ω ∂μ
  let E : ℂ := ∫ ω, Y ω ∂μ
  have hY (ω : Ω) : star (X ω) = Y ω :=
    star_normalizedGUEWord_eq_reverse _ c
  have hE : star C = E := by
    change (starRingEnd ℂ) (∫ ω, X ω ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall hY)
  have hExp (ω : Ω) : (‖X ω - C‖ ^ 2 : ℝ) = (X ω * Y ω - C * Y ω - E * X ω + C * E).re := by
    rw [← hY, ← hE, Complex.sq_norm]
    have hMul : (starRingEnd ℂ) (X ω - C) * (X ω - C) =
        X ω * (starRingEnd ℂ) (X ω) - C * (starRingEnd ℂ) (X ω) -
          (starRingEnd ℂ) C * X ω + C * (starRingEnd ℂ) C := by
      rw [map_sub]
      ring
    have hRe := congrArg Complex.re hMul
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at hRe
    exact hRe
  let f (ω : Ω) : ℂ := X ω * Y ω - C * Y ω - E * X ω + C * E
  have hXInt : Integrable X μ := integrable_normalizedGUEWord g hg c
  have hYInt : Integrable Y μ := integrable_normalizedGUEWord g hg _
  have hXY : Integrable (fun ω ↦ X ω * Y ω) μ := integrable_normalizedGUEWord_mul g hg c _
  have hF : Integrable f μ :=
    ((hXY.sub (hYInt.const_mul C)).sub (hXInt.const_mul E)).add (integrable_const _)
  have he : (∫ ω, ‖X ω - C‖ ^ 2 ∂μ) = ((∫ ω, X ω * Y ω ∂μ) - C * E).re := by
    simp_rw [hExp]
    change (∫ ω, (f ω).re ∂μ) = _
    have hre : (∫ ω, (f ω).re ∂μ) = (∫ ω, f ω ∂μ).re := integral_re hF
    rw [hre]
    apply congrArg Complex.re
    change (∫ ω, (((fun ω ↦ X ω * Y ω) - (fun ω ↦ C * Y ω)) -
      (fun ω ↦ E * X ω)) ω + (fun _ : Ω ↦ C * E) ω ∂μ) = _
    rw [integral_add ((hXY.sub (hYInt.const_mul C)).sub (hXInt.const_mul E)) (integrable_const _)]
    have h₁ := integral_sub (hXY.sub (hYInt.const_mul C)) (hXInt.const_mul E)
    have h₂ := integral_sub hXY (hYInt.const_mul C)
    simp only [Pi.sub_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change (∫ ω, X ω * Y ω ∂μ) - C * E - E * C + C * E = _
    ring
  exact ⟨hF.re.congr (Filter.Eventually.of_forall fun ω ↦ (hExp ω).symm), he⟩

end WignerDilation.OperatorProofs
