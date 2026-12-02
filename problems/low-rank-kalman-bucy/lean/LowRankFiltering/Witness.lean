import LowRankFiltering.Covariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LowRankFiltering

open Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Column := Matrix (Fin 3) (Fin 1) ℝ

noncomputable def rotation (t : ℝ) : Mat3 :=
  !![1, 0, 0; 0, Real.cos (4 * t), Real.sin (4 * t);
    0, -Real.sin (4 * t), Real.cos (4 * t)]

def rotationGenerator : Mat3 := !![0, 0, 0; 0, 0, 4; 0, -4, 0]

def frozenDrift : Mat3 := !![1, 0, 0; 0, -1, 8; 0, 0, -7]

noncomputable def plant (t : ℝ) : Mat3 := rotation t * frozenDrift * (rotation t)ᵀ

def dominant : Column := !![1; 0; 0]

def input : Column := !![1; 1; 0]

def observation : Matrix (Fin 1) (Fin 3) ℝ := inputᵀ

def unstableMode : Column := !![0; 2; 1]

def reducedGain (p : ℝ) : Column := p • dominant

theorem rotation_transpose_mul (t : ℝ) : (rotation t)ᵀ * rotation t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq (4 * t)]

theorem rotation_mul_transpose (t : ℝ) : rotation t * (rotation t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq (4 * t)]

theorem rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation]

theorem rotation_periodic (t : ℝ) : rotation (t + Real.pi / 2) = rotation t := by
  unfold rotation
  rw [show 4 * (t + Real.pi / 2) = 4 * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem plant_periodic (t : ℝ) : plant (t + Real.pi / 2) = plant t := by
  simp only [plant, rotation_periodic]

def eigenbasis : Mat3 := !![1, 0, 0; 0, 1, -4; 0, 0, 3]

def eigenvalues : Mat3 := !![1, 0, 0; 0, -1, 0; 0, 0, -7]

theorem eigenbasis_det : eigenbasis.det = 3 := by
  norm_num [eigenbasis, Matrix.det_fin_three, cons_val_two]

theorem frozen_eigenbasis : frozenDrift * eigenbasis = eigenbasis * eigenvalues := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frozenDrift, eigenbasis, eigenvalues, Matrix.mul_apply, Fin.sum_univ_three,
      cons_val_two]

theorem plant_eigenbasis (t : ℝ) :
    plant t * (rotation t * eigenbasis) = (rotation t * eigenbasis) * eigenvalues := by
  simp only [plant, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotation t)ᵀ (rotation t), rotation_transpose_mul, Matrix.one_mul,
    frozen_eigenbasis]

theorem rotation_dominant (t : ℝ) : rotation t * dominant = dominant := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, dominant, Matrix.mul_apply, Fin.sum_univ_three]

theorem rotation_transpose_dominant (t : ℝ) : (rotation t)ᵀ * dominant = dominant := by
  calc
    (rotation t)ᵀ * dominant = (rotation t)ᵀ * (rotation t * dominant) := by
      rw [rotation_dominant]
    _ = dominant := by rw [← Matrix.mul_assoc, rotation_transpose_mul, Matrix.one_mul]

theorem frozen_dominant : frozenDrift * dominant = dominant := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frozenDrift, dominant, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem frozen_transpose_dominant : frozenDriftᵀ * dominant = dominant := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frozenDrift, dominant, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem plant_dominant (t : ℝ) : plant t * dominant = dominant := by
  rw [plant, Matrix.mul_assoc, Matrix.mul_assoc, rotation_transpose_dominant,
    frozen_dominant, rotation_dominant]

theorem plant_transpose_dominant (t : ℝ) : (plant t)ᵀ * dominant = dominant := by
  rw [plant, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
    rotation_transpose_dominant, frozen_transpose_dominant, rotation_dominant]

theorem dominant_unit : dominantᵀ * dominant = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [dominant, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem dominant_oja_rhs (t : ℝ) :
    (1 - dominant * dominantᵀ) * plant t * dominant = 0 := by
  rw [Matrix.mul_assoc, plant_dominant, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, dominant_unit,
    Matrix.mul_one, sub_self]

theorem dominant_transpose_oja_rhs (t : ℝ) :
    (1 - dominant * dominantᵀ) * (plant t)ᵀ * dominant = 0 := by
  rw [Matrix.mul_assoc, plant_transpose_dominant, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    dominant_unit, Matrix.mul_one, sub_self]

theorem dominant_input : dominantᵀ * input = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [dominant, input, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem observation_dominant : observation * dominant = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [observation, dominant, input, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem reduced_riccati (t : ℝ) (p : ℝ) :
    riccatiRhs (dominantᵀ * plant t * dominant) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (observation * dominant) (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (2 * p + 1 - p ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.mul_assoc, plant_dominant, dominant_unit, observation_dominant]
  ext i j
  fin_cases i
  fin_cases j
  simp [riccatiRhs]
  ring

theorem unstable_mode_exact :
    (frozenDriftᵀ + rotationGenerator) * unstableMode = unstableMode := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frozenDrift, rotationGenerator, unstableMode, Matrix.mul_apply,
      Fin.sum_univ_three, cons_val_two]

theorem unstable_mode_misses_gain (t p : ℝ) :
    (rotation t * unstableMode)ᵀ * reducedGain p = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [rotation, unstableMode, reducedGain, dominant, Matrix.mul_apply, Fin.sum_univ_three]

theorem unstable_mode_initial_variance :
    (unstableModeᵀ * unstableMode) 0 0 = 5 := by
  norm_num [unstableMode, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem rotating_noise (t : ℝ) :
    ((rotation t * unstableMode)ᵀ * input) 0 0 =
      2 * Real.cos (4 * t) + Real.sin (4 * t) := by
  simp [rotation, unstableMode, input, Matrix.mul_apply, Fin.sum_univ_three]
  ring

def driftJet : Mat3 := rotationGenerator * frozenDrift - frozenDrift * rotationGenerator

def observabilityJet : Mat3 :=
  Matrix.of ![observation 0, (observation * frozenDrift) 0,
    (observation * (frozenDrift * frozenDrift + driftJet)) 0]

def controllabilityJet : Mat3 :=
  Matrix.of fun i =>
    ![input i 0, (frozenDrift * input) i 0,
      ((frozenDrift * frozenDrift - driftJet) * input) i 0]

theorem observability_jet_matrix : observabilityJet = !![1, 1, 0; 1, -1, 8; 1, 33, -88] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [observabilityJet, observation, input, frozenDrift, driftJet, rotationGenerator,
      Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem controllability_jet_matrix : controllabilityJet = !![1, 1, 1; 1, -1, -31; 0, 0, 24] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [controllabilityJet, input, frozenDrift, driftJet, rotationGenerator,
      Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem observability_jet_det : observabilityJet.det = -80 := by
  rw [observability_jet_matrix, Matrix.det_fin_three]
  norm_num [cons_val_two]

theorem controllability_jet_det : controllabilityJet.det = -48 := by
  rw [controllability_jet_matrix, Matrix.det_fin_three]
  norm_num [cons_val_two]

end LowRankFiltering
