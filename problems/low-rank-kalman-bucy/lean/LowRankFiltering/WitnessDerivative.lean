import LowRankFiltering.WitnessTransition

/-! # Both evolution equations of the literal plant propagator -/

namespace LowRankFiltering

open Matrix

theorem EntryDerivative.comp {m n : Type*} {F : ℝ → Matrix m n ℝ} {g : ℝ → ℝ}
    {D : Matrix m n ℝ} {d t : ℝ} (hF : EntryDerivative F D (g t))
    (hg : HasDerivAt g d t) : EntryDerivative (F ∘ g) (d • D) t := by
  intro i j
  change HasDerivAt ((fun s => F s i j) ∘ g) (d * D i j) t
  simpa only [mul_comm] using (hF i j).comp t hg

private theorem rotatingDrift_actions :
    rotatingDrift * growingProjection = growingProjection ∧
    rotatingDrift * contractingProjection = (-9 : ℝ) • contractingProjection ∧
    growingProjection * rotatingDrift = growingProjection ∧
    contractingProjection * rotatingDrift = (-9 : ℝ) • contractingProjection := by
  obtain ⟨_,hP,hQ,hPQ,hQP,hD⟩ := spectral_projector_operators
  constructor
  · rw [hD, Matrix.sub_mul, hP, smul_mul_assoc, hQP, smul_zero, sub_zero]
  constructor
  · rw [hD, Matrix.sub_mul, smul_mul_assoc, hPQ, hQ, zero_sub, ← neg_smul]
  constructor
  · rw [hD, Matrix.mul_sub, hP, Matrix.mul_smul, hPQ, smul_zero, sub_zero]
  · rw [hD, Matrix.mul_sub, Matrix.mul_smul, hQP, hQ, zero_sub, ← neg_smul]

private theorem rotatingDrift_left (t : ℝ) :
    rotatingDrift * rotatingTransition t =
      Real.exp t • growingProjection + (-9 * Real.exp (-9*t)) • contractingProjection := by
  obtain ⟨hP,hQ,_,_⟩ := rotatingDrift_actions
  rw [rotatingTransition, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hP,hQ,smul_smul,
    mul_comm (Real.exp (-9*t)) (-9)]

private theorem rotatingDrift_comm (t : ℝ) :
    rotatingTransition t * rotatingDrift = rotatingDrift * rotatingTransition t := by
  obtain ⟨_,_,hP,hQ⟩ := rotatingDrift_actions
  rw [rotatingDrift_left, rotatingTransition, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, hP,hQ,
    smul_smul, mul_comm (Real.exp (-9*t)) (-9)]

theorem rotatingTransition_derivative (t : ℝ) :
    EntryDerivative rotatingTransition (rotatingDrift * rotatingTransition t) t := by
  rw [rotatingDrift_left]
  intro i j
  have hf := (Real.hasDerivAt_exp t).mul_const (growingProjection i j)
  have hg := ((Real.hasDerivAt_exp (-9*t)).comp t
    ((hasDerivAt_id t).const_mul (-9 : ℝ))).mul_const (contractingProjection i j)
  change HasDerivAt
    (fun s => Real.exp s * growingProjection i j + Real.exp (-9 * s) * contractingProjection i j)
    (Real.exp t * growingProjection i j + (-9 * Real.exp (-9*t)) * contractingProjection i j) t
  apply (hf.fun_add hg).congr_deriv
  ring

private theorem rotatingDrift_add_rotation : rotationGenerator + rotatingDrift = frozenDrift := by
  unfold rotatingDrift
  abel

theorem witnessTransition_derivative_left (t s : ℝ) :
    EntryDerivative (fun r => witnessTransition r s) (plant t * witnessTransition t s) t := by
  let R := rotation t
  let V := rotatingTransition (t-s)
  let W := (rotation s)ᵀ
  have hD : EntryDerivative (fun r => rotatingTransition (r-s)) (rotatingDrift * V) t := by
    have hh : HasDerivAt (fun r => r-s) 1 t := (hasDerivAt_id t).sub_const s
    simpa only [Function.comp_def,one_smul] using
      (rotatingTransition_derivative (t-s)).comp (g := fun r => r-s) (t := t) hh
  have hC : EntryDerivative (fun _ => W) 0 t := fun i j => hasDerivAt_const t (W i j)
  have h := ((rotation_derivative t).mul hD).mul hC
  have heq : (R * frozenDrift * Rᵀ) * (R * V * W) =
      ((R * rotationGenerator) * V + R * (rotatingDrift * V)) * W := by
    calc
      _ = R * (frozenDrift * (Rᵀ * R) * V) * W := by noncomm_ring
      _ = _ := by
        rw [show Rᵀ * R = 1 from rotation_transpose_mul t, Matrix.mul_one,
          ← rotatingDrift_add_rotation]
        noncomm_ring
  have hd : plant t * witnessTransition t s =
      (R * rotationGenerator * V + R * (rotatingDrift * V)) * W + (R * V) * 0 := by
    rw [Matrix.mul_zero,add_zero]
    exact heq
  rw [hd]
  exact h

theorem witnessTransition_derivative_right (t s : ℝ) :
    EntryDerivative (fun r => witnessTransition t r) (-(witnessTransition t s * plant s)) s := by
  let R := rotation s
  let L := rotation t
  let V := rotatingTransition (t-s)
  have hD : EntryDerivative (fun r => rotatingTransition (t-r))
      (-(V * rotatingDrift)) s := by
    have hg : HasDerivAt (fun r => t-r) (-1) s := (hasDerivAt_id s).const_sub t
    have hm := (rotatingTransition_derivative (t-s)).comp (g := fun r => t-r) (t := s) hg
    simpa only [Function.comp_def, neg_one_smul, V, rotatingDrift_comm] using hm
  have hr : EntryDerivative (fun r => (rotation r)ᵀ)
      (-(rotationGenerator * Rᵀ)) s := by
    simpa only [transpose_mul, rotation_generator_skew, Matrix.neg_mul] using
      (rotation_derivative s).transpose
  have hC : EntryDerivative (fun _ => L) 0 s := fun i j => hasDerivAt_const s (L i j)
  have h := (hC.mul hD).mul hr
  have heq : (L * V * Rᵀ) * (R * frozenDrift * Rᵀ) =
      (L * (V * rotatingDrift)) * Rᵀ + (L * V) * (rotationGenerator * Rᵀ) := by
    calc
      _ = L * (V * (Rᵀ * R) * frozenDrift) * Rᵀ := by noncomm_ring
      _ = _ := by
        rw [show Rᵀ * R = 1 from rotation_transpose_mul s, Matrix.mul_one,
          ← rotatingDrift_add_rotation]
        noncomm_ring
  have hd : -(witnessTransition t s * plant s) =
      (0 * V + L * (-(V * rotatingDrift))) * Rᵀ +
        (L * V) * (-(rotationGenerator * Rᵀ)) := by
    simp only [Matrix.zero_mul,zero_add,Matrix.mul_neg,Matrix.neg_mul,← neg_add]
    exact congrArg Neg.neg heq
  rw [hd]
  exact h

end LowRankFiltering
