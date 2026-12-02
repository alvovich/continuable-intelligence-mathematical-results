import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

open scoped Matrix Kronecker Interval
open intervalIntegral

namespace QuantumOutputControl

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

abbrev PairQubit := Fin 2 × Fin 2
abbrev TripleQubit := PairQubit × Fin 2

def retainedHamiltonian (u v : ℂ) : Matrix PairQubit PairQubit ℂ :=
  pauliZ ⊗ₖ 1 + 1 ⊗ₖ pauliZ + u • (pauliY ⊗ₖ 1) + v • (1 ⊗ₖ pauliY)

def missingOutput : Matrix TripleQubit TripleQubit ℂ :=
  (1 : Matrix PairQubit PairQubit ℂ) ⊗ₖ pauliX

theorem retained_hamiltonian_commutes (u v : ℂ) :
    (retainedHamiltonian u v ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * missingOutput =
      missingOutput * (retainedHamiltonian u v ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp [missingOutput, ← Matrix.mul_kronecker_mul]

theorem tensor_propagator_preserves_output (U : Matrix PairQubit PairQubit ℂ)
    (hU : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * missingOutput *
      (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = missingOutput := by
  simp [missingOutput, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]

theorem missing_output_initial :
    missingOutput ((0, 0), 0) ((0, 0), 0) = 0 := by
  simp [missingOutput, pauliX]

/-- Determinant factor for two two-dimensional response blocks and one line. -/
def allocationFactor (x y z : ℝ) : ℝ := x^2 * y^2 * z

theorem allocation_factor_unique_max (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    allocationFactor x y z ≤ allocationFactor (2/5) (2/5) (1/5) ∧
    (allocationFactor x y z = allocationFactor (2/5) (2/5) (1/5) ↔
      x = 2/5 ∧ y = 2/5 ∧ z = 1/5) := by
  have ha : 0 ≤ x * y := mul_nonneg hx hy
  have hab : x * y ≤ (1 - z)^2/4 := by
    have he : (1 - z)^2 - 4 * (x * y) = (x - y)^2 := by rw [show 1 - z = x + y by linarith]; ring
    linarith only [he, sq_nonneg (x - y)]
  have hz1 : z ≤ 1 := by linarith
  have hzsub : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hp : 0 < 16 + 40 * (1 - z) + 75 * (1 - z)^2 + 125 * (1 - z)^3 := by positivity
  have hid : 256 / 3125 - z * (1 - z)^4 =
      (z - 1/5)^2 * (16 + 40 * (1 - z) + 75 * (1 - z)^2 + 125 * (1 - z)^3) / 125 := by ring
  have hgap : 0 ≤ (z - 1/5)^2 * (16 + 40 * (1 - z) + 75 * (1 - z)^2 +
      125 * (1 - z)^3) / 125 := by positivity
  have hupper : z * (1 - z)^4 ≤ 256 / 3125 := by linarith only [hid, hgap]
  have hsq : (x * y)^2 ≤ ((1 - z)^2/4)^2 := pow_le_pow_left₀ ha hab 2
  have hprod := mul_le_mul_of_nonneg_right hsq hz
  constructor
  · unfold allocationFactor
    nlinarith only [hprod, hupper]
  constructor
  · intro heq
    have hsame : z * (1 - z)^4 = 256 / 3125 := by
      unfold allocationFactor at heq
      nlinarith only [hprod, hupper, heq]
    have hzero : (z - 1/5)^2 * (16 + 40 * (1 - z) + 75 * (1 - z)^2 + 125 * (1 - z)^3) = 0 := by
      linarith only [hid, hsame]
    have hz' : z = 1/5 := by
      rcases mul_eq_zero.mp hzero with h | h
      · nlinarith only [h, sq_nonneg (z - 1/5)]
      · linarith only [h, hp]
    rw [hz'] at heq hs hab
    have hxy : x * y = 4/25 := by
      unfold allocationFactor at heq
      nlinarith only [heq, ha, hab, mul_nonneg ha (sub_nonneg.mpr hab)]
    have hdiff : (x - y)^2 = 0 := by
      have hh := congrArg (fun t : ℝ => t^2) (show x + y = 4/5 by linarith)
      nlinarith only [hh, hxy]
    have hxy' : x - y = 0 := by
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using hdiff)
    exact ⟨by linarith, by linarith, hz'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem top_two_weights :
    (1/5 : ℝ) < 2/5 := by norm_num

theorem cosine_kernel_integral (a b : ℝ) :
    (∫ t in a..b, 2 * Real.cos (2 * t)) = Real.sin (2 * b) - Real.sin (2 * a) := by
  rw [integral_const_mul, integral_comp_mul_left Real.cos (by norm_num : (2 : ℝ) ≠ 0),
    integral_cos, smul_eq_mul]
  ring

theorem sine_kernel_integral (a b : ℝ) :
    (∫ t in a..b, -2 * Real.sin (2 * t)) = Real.cos (2 * b) - Real.cos (2 * a) := by
  rw [integral_const_mul, integral_comp_mul_left Real.sin (by norm_num : (2 : ℝ) ≠ 0),
    integral_sin, smul_eq_mul]
  ring

theorem four_cell_integrals :
    let p := Real.pi
    (∫ t in 0..p / 4, 2 * Real.cos (2 * t)) = 1 ∧
    (∫ t in 0..p / 4, -2 * Real.sin (2 * t)) = -1 ∧
    (∫ t in p / 4..p / 2, 2 * Real.cos (2 * t)) = -1 ∧
    (∫ t in p / 4..p / 2, -2 * Real.sin (2 * t)) = -1 ∧
    (∫ t in p / 2..3 * p / 4, 2 * Real.cos (2 * t)) = -1 ∧
    (∫ t in p / 2..3 * p / 4, -2 * Real.sin (2 * t)) = 1 ∧
    (∫ t in 3 * p / 4..p, 2 * Real.cos (2 * t)) = 1 ∧
    (∫ t in 3 * p / 4..p, -2 * Real.sin (2 * t)) = 1 := by
  dsimp
  have h1 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h3 : 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi := by ring
  norm_num [cosine_kernel_integral, sine_kernel_integral, h1, h2, h3,
    Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_two_pi, Real.cos_two_pi]

theorem four_cell_quadratic_form (x y : ℝ) :
    Real.pi / 4 * ((4 / Real.pi * (x - y))^2 + (4 / Real.pi * (-x - y))^2 +
      (4 / Real.pi * (-x + y))^2 + (4 / Real.pi * (x + y))^2) =
      (16 / Real.pi) * (x^2 + y^2) := by
  field_simp [Real.pi_ne_zero]
  ring

theorem weighted_block_determinant (a b x y z : ℝ) :
    (Matrix.diagonal (![a * x, a * x, a * y, a * y, b * z] : Fin 5 → ℝ)).det =
      a^4 * b * allocationFactor x y z := by
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ, allocationFactor]
  ring

end QuantumOutputControl
