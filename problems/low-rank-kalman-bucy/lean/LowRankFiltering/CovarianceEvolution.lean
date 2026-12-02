import LowRankFiltering.Dynamics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The matrix differential equation follows from the centered covariance integral -/

namespace LowRankFiltering

open Matrix MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Topology

noncomputable def covarianceConvolution (U L Q : ℝ → Mat3) (V₀ : Mat3) (t : ℝ) : Mat3 :=
  let Φ (s : ℝ) := U t * L s
  U t * V₀ * (U t)ᵀ + (∫ s in 0..t, Φ s * Q s * (Φ s)ᵀ)

private noncomputable def matrixConjugation (A : Mat3) : Mat3 →L[ℝ] Mat3 :=
  LinearMap.toContinuousLinearMap
  { toFun := fun B => A * B * Aᵀ
    map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by
      intro c B
      rw [Matrix.mul_smul,Matrix.smul_mul]
      rfl }

private theorem covariance_convolution_frame (U L Q : ℝ → Mat3) (V₀ : Mat3)
    (hL : Continuous L) (hQ : Continuous Q) (t : ℝ) :
    covarianceConvolution U L Q V₀ t =
      U t * (V₀ + ∫ s in 0..t, L s * Q s * (L s)ᵀ) * (U t)ᵀ := by
  dsimp only [covarianceConvolution]
  have hcont : Continuous (fun s => L s * Q s * (L s)ᵀ) := by fun_prop
  let S := matrixConjugation (U t)
  have hs := S.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 t)
  have hR : (∫ s in 0..t, (U t * L s) * Q s * (U t * L s)ᵀ) =
      (∫ s in 0..t, S (L s * Q s * (L s)ᵀ)) := by
    apply intervalIntegral.integral_congr
    intro s _
    change U t * L s * Q s * (U t * L s)ᵀ = U t * (L s * Q s * (L s)ᵀ) * (U t)ᵀ
    rw [transpose_mul]
    noncomm_ring
  rw [hR,hs]
  change U t * V₀ * (U t)ᵀ +
    U t * (∫ s in 0..t, L s * Q s * (L s)ᵀ) * (U t)ᵀ = _
  simp only [Matrix.mul_add,Matrix.add_mul]

private theorem matrix_primitive_derivative {A : ℝ → Mat3} (hA : Continuous A)
    (V₀ : Mat3) (t : ℝ) : EntryDerivative (fun u => V₀ + ∫ s in 0..u, A s) (A t) t := by
  have hA' := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable (0 : ℝ) t)
    hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  intro i j
  let e : Mat3 →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h := e.hasFDerivAt.comp_hasDerivAt t hA'
  change HasDerivAt (fun u => (V₀ + ∫ s in 0..u, A s) i j) _ _
  simp only [Matrix.add_apply]
  exact h.const_add (V₀ i j)

set_option maxHeartbeats 1300000 in
-- Lift covariance through an actual invertible fundamental frame without assuming its equation.
theorem covarianceConvolution_derivative (U L F Q : ℝ → Mat3) (V₀ : Mat3)
    (hL : Continuous L) (hQ : Continuous Q)
    (t : ℝ) (hU : EntryDerivative U (F t * U t) t) (hInv : U t * L t = 1) :
    EntryDerivative (covarianceConvolution U L Q V₀)
      (F t * covarianceConvolution U L Q V₀ t + covarianceConvolution U L Q V₀ t * (F t)ᵀ +
        Q t) t := by
  have he (s : ℝ) := covariance_convolution_frame U L Q V₀ hL hQ s
  let Y (s : ℝ) := V₀ + ∫ r in 0..s, L r * Q r * (L r)ᵀ
  have hy : EntryDerivative Y (L t * Q t * (L t)ᵀ) t :=
    matrix_primitive_derivative (by fun_prop) V₀ t
  have h := (hU.mul hy).mul hU.transpose
  have hb : covarianceConvolution U L Q V₀ = fun s => U s * Y s * (U s)ᵀ :=
    funext he
  rw [hb]
  convert h using 1
  have hInvT : (L t)ᵀ * (U t)ᵀ = 1 := by
    rw [← transpose_mul, hInv, transpose_one]
  have hQ' : U t * (L t * Q t * (L t)ᵀ) * (U t)ᵀ = Q t := by
    calc
      _ = (U t * L t) * Q t * ((L t)ᵀ * (U t)ᵀ) := by noncomm_ring
      _ = _ := by rw [hInv, hInvT, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_mul, Matrix.transpose_mul]
  have heq : U t * (L t * Q t * (L t)ᵀ) * (U t)ᵀ = Q t := hQ'
  rw [heq]
  noncomm_ring

theorem covarianceConvolution_initial (U L Q : ℝ → Mat3) (V₀ : Mat3) (h₀ : U 0 = 1) :
    covarianceConvolution U L Q V₀ 0 = V₀ := by
  simp [covarianceConvolution,h₀]

end LowRankFiltering
