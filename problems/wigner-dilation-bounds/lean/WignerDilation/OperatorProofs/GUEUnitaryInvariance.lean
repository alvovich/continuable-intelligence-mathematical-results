import WignerDilation.OperatorProofs.GUEPolarization
import WignerDilation.OperatorProofs.GUESigns
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators NNReal

noncomputable section

variable {N : ℕ}

/-- Recovering the coordinates of a matrix from the literal GUE coordinate map. -/
theorem gueCoordinatesOf_gueMatrix (hN : 0 < N) (g : Fin N × Fin N → ℝ) :
    gueCoordinatesOf (gueMatrix g) = g := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hD : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by positivity)
  ext ⟨i,j⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [gueCoordinatesOf, gueMatrix, h.ne, h]
    field_simp
  · simp [gueCoordinatesOf, gueMatrix]
    field_simp
  · simp [gueCoordinatesOf, gueMatrix, h.ne', not_lt.mpr h.le, h.ne, h]
    field_simp

private def gueConjugation (U : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N × Fin N → ℝ) →ₗ[ℝ] (Fin N × Fin N → ℝ) where
  toFun g := gueCoordinatesOf (U * gueMatrix g * Uᴴ)
  map_add' g h := by
    ext ⟨i,j⟩
    change gueCoordinatesOf (U * gueMatrix (g + h) * Uᴴ) (i,j) =
      gueCoordinatesOf (U * gueMatrix g * Uᴴ) (i,j) +
        gueCoordinatesOf (U * gueMatrix h * Uᴴ) (i,j)
    rw [gueMatrix_add, Matrix.mul_add, Matrix.add_mul]
    unfold gueCoordinatesOf
    split_ifs <;> simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, mul_add]
  map_smul' c g := by
    ext ⟨i,j⟩
    have hg : gueMatrix (c • g) = c • gueMatrix g := (gueMatrixLinear N).map_smul c g
    change gueCoordinatesOf (U * gueMatrix (c • g) * Uᴴ) (i,j) =
      c * gueCoordinatesOf (U * gueMatrix g * Uᴴ) (i,j)
    rw [hg, Matrix.mul_smul, Matrix.smul_mul]
    unfold gueCoordinatesOf
    split_ifs <;> simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] <;> ring

private theorem gueConjugated_hermitian (U : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N × Fin N → ℝ) : (U * gueMatrix g * Uᴴ).IsHermitian := by
  change (U * gueMatrix g * Uᴴ)ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (gueMatrix_isHermitian g).eq, mul_assoc]

private def gueConjugationEquiv (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    (Fin N × Fin N → ℝ) ≃ₗ[ℝ] (Fin N × Fin N → ℝ) where
  __ := gueConjugation U
  invFun := gueConjugation Uᴴ
  left_inv g := by
    change gueCoordinatesOf (Uᴴ * gueMatrix (gueCoordinatesOf (U * gueMatrix g * Uᴴ)) *
      Uᴴᴴ) = _
    rw [gueMatrix_coordinatesOf hN (gueConjugated_hermitian U g), conjTranspose_conjTranspose]
    rw [← mul_assoc Uᴴ (U * gueMatrix g) Uᴴ, ← mul_assoc Uᴴ U, hU, one_mul,
      mul_assoc (gueMatrix g), hU, mul_one, gueCoordinatesOf_gueMatrix hN]
  right_inv g := by
    change gueCoordinatesOf (U * gueMatrix (gueCoordinatesOf (Uᴴ * gueMatrix g * Uᴴᴴ)) *
      Uᴴ) = _
    rw [gueMatrix_coordinatesOf hN (gueConjugated_hermitian Uᴴ g), conjTranspose_conjTranspose]
    rw [← mul_assoc U (Uᴴ * gueMatrix g) U, ← mul_assoc U Uᴴ, hU', one_mul,
      mul_assoc (gueMatrix g), hU', mul_one, gueCoordinatesOf_gueMatrix hN]

/-- Unitary conjugation acts orthogonally on the independent real GUE coordinates. -/
def gueConjugationIsometry (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    EuclideanSpace ℝ (Fin N × Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) where
  toLinearEquiv :=
    ((WithLp.linearEquiv 2 ℝ _).trans (gueConjugationEquiv hN U hU hU')).trans
      (WithLp.linearEquiv 2 ℝ _).symm
  norm_map' g := by
    let h := gueCoordinatesOf (U * gueMatrix g.ofLp * Uᴴ)
    change ‖toLp 2 h‖ = ‖g‖
    have hTrace : normalizedTrace (gueMatrix h * gueMatrix h) =
        normalizedTrace (gueMatrix g.ofLp * gueMatrix g.ofLp) := by
      rw [show gueMatrix h = U * gueMatrix g.ofLp * Uᴴ from
        gueMatrix_coordinatesOf hN (gueConjugated_hermitian U g.ofLp)]
      change (Matrix.trace ((U * gueMatrix g.ofLp * Uᴴ) *
        (U * gueMatrix g.ofLp * Uᴴ))).re / _ = _
      let G := gueMatrix g.ofLp
      rw [show (U * G * Uᴴ) * (U * G * Uᴴ) = U * (G * G) * Uᴴ from by
        calc
          (U * G * Uᴴ) * (U * G * Uᴴ) = (U * G) * (Uᴴ * U) * G * Uᴴ := by
            simp only [mul_assoc]
          _ = U * (G * G) * Uᴴ := by rw [hU, mul_one, mul_assoc U G G]]
      rw [Matrix.trace_mul_comm _ Uᴴ, ← mul_assoc Uᴴ U, hU, one_mul]
      rfl
    rw [normalizedTrace_gueMatrix_sq hN, normalizedTrace_gueMatrix_sq hN] at hTrace
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hs := (div_left_inj' (pow_ne_zero 2 hNr.ne')).mp hTrace
    have hn : ‖toLp 2 h‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

/-- Unitary conjugation preserves the literal Gaussian distribution in its real coordinates. -/
theorem standardGaussianCoordinates_map_gueConjugation
    (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    (standardGaussianCoordinates (Fin N × Fin N)).map
      (fun g ↦ gueCoordinatesOf (U * gueMatrix g * Uᴴ)) =
      standardGaussianCoordinates (Fin N × Fin N) := by
  let e := gueConjugationIsometry hN U hU hU'
  let μ := standardGaussianCoordinates (Fin N × Fin N)
  have hto : Measurable (toLp 2 : (Fin N × Fin N → ℝ) → EuclideanSpace ℝ (Fin N × Fin N)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hof : Measurable (ofLp : EuclideanSpace ℝ (Fin N × Fin N) → (Fin N × Fin N → ℝ)) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have he : Measurable e := e.continuous.measurable
  have hmap : μ.map (toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin N × Fin N)) :=
    map_pi_eq_stdGaussian
  calc
    _ = ((μ.map (toLp 2)).map e).map ofLp := by
      rw [Measure.map_map he hto, Measure.map_map hof (he.comp hto)]
      rfl
    _ = (μ.map (toLp 2)).map ofLp := by rw [hmap, stdGaussian_map]
    _ = μ := by rw [Measure.map_map hof hto]; exact Measure.map_id

end

end WignerDilation.OperatorProofs
