import AdiabaticPositivity.DispersiveResiduals
import AdiabaticPositivity.ExponentialIdempotent

/-! # The actual dispersive generator is CPTP at all nonnegative times -/

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open AdiabaticPositivity.ExponentialIdempotent

noncomputable def physicalDispersiveGenerator (t : ℝ) : MatrixEnd (Fin 2) :=
  LinearMap.toContinuousLinearMap (dispersiveG t)

private noncomputable def coherenceEnd : MatrixEnd (Fin 2) :=
  LinearMap.toContinuousLinearMap coherenceProjection

private theorem coherenceEnd_idempotent : coherenceEnd * coherenceEnd = coherenceEnd := by
  apply ContinuousLinearMap.ext
  intro X
  exact congrArg (fun L : Qubit →ₗ[ℂ] Qubit => L X) coherenceProjection_comp

private theorem dispersive_gen_eval (t s : ℝ) :
    s • physicalDispersiveGenerator t = Complex.ofReal (-4 * s * t ^ 2) • coherenceEnd := by
  apply ContinuousLinearMap.ext
  intro X
  ext i j
  change s • ((-4 * t ^ 2) • (coherenceProjection X i j)) =
    Complex.ofReal (-4 * s * t ^ 2) * coherenceProjection X i j
  rw [smul_smul, Complex.real_smul]
  ring_nf

/-- The exponential agrees entrywise with the actual coherence multiplier. -/
theorem dispersive_exp_eq_channel (t s : ℝ) :
    (NormedSpace.exp (s • physicalDispersiveGenerator t)).toLinearMap =
      qubitSchur (coherenceSymbol (Real.exp (-4 * s * t ^ 2))) := by
  rw [dispersive_gen_eval, exp_smul_idem coherenceEnd_idempotent, ← Complex.ofReal_exp]
  apply LinearMap.ext
  intro X
  ext i j
  let r := Real.exp (-4 * s * t ^ 2)
  change X i j + (Complex.ofReal r - 1) * coherenceProjection X i j =
    coherenceSymbol (Complex.ofReal r) i j * X i j
  fin_cases i <;> fin_cases j <;>
    simp [coherenceProjection, coherenceSymbol] <;> ring

/-- Complete positivity and unnormalized trace preservation of the actual reduced flow. -/
theorem dispersive_actual_generator_cptp (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MatrixCP (NormedSpace.exp (s • physicalDispersiveGenerator t)).toLinearMap ∧
      ∀ X, (NormedSpace.exp (s • physicalDispersiveGenerator t) X).trace = X.trace := by
  let d := Real.exp (-4 * s * t ^ 2)
  have hle : d ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h : 0 ≤ 4 * s * t ^ 2 := by positivity
    linarith
  have hnonneg : 0 ≤ d := (Real.exp_pos _).le
  have hsq : Complex.normSq (Complex.ofReal d) ≤ 1 := by
    rw [Complex.normSq_ofReal]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [dispersive_exp_eq_channel]
    exact qubitSchur_cp _ (coherence_block_psd hsq)
  · intro X
    change ((NormedSpace.exp (s • physicalDispersiveGenerator t)).toLinearMap X).trace = _
    rw [dispersive_exp_eq_channel]
    simp [coherenceSymbol, Matrix.trace_fin_two]

end AdiabaticPositivity
