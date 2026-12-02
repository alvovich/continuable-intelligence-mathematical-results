import Isoholonomic.Frames.ExactMinimum.TerminalTangent
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Isoholonomic.TerminalPairing

open Matrix Isoholonomic.ControlModel Isoholonomic.TerminalCoordinates
open scoped Matrix.Norms.Frobenius

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

omit [Fintype κ] [Fintype ν] in
private theorem terminalRaw_eq_sub_normal (M : Ambient κ ν) (hM : Mᴴ = -M) :
    terminalRaw M = M - Matrix.fromBlocks 0 0 0 M.toBlocks₂₂ := by
  have hm (i j : κ ⊕ ν) : star (M j i) = -M i j := congr_fun (congr_fun hM i) j
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [terminalRaw, Matrix.toBlocks₁₁, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.sub_apply, hm, ← two_smul ℝ]
  · simp [terminalRaw, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply, Matrix.sub_apply, hm]
  · simp [terminalRaw, Matrix.toBlocks₂₁, Matrix.sub_apply]
  · simp [terminalRaw, Matrix.toBlocks₂₂, Matrix.sub_apply]

/-- On skew-Hermitian tangent matrices, the terminal projection leaves the trace
pairing with every zero-normal covector unchanged. -/
theorem trace_pairing_terminalRaw (Z M : Ambient κ ν) (hZ : Z.toBlocks₂₂ = 0)
    (hM : Mᴴ = -M) : (Zᴴ * terminalRaw M).trace = (Zᴴ * M).trace := by
  have hZ' : (Zᴴ).toBlocks₂₂ = 0 := by
    ext i j
    change star (Z.toBlocks₂₂ j i) = 0
    rw [hZ]
    simp
  have htrace : (Zᴴ * Matrix.fromBlocks 0 0 0 M.toBlocks₂₂).trace = 0 := by
    nth_rw 1 [← Matrix.fromBlocks_toBlocks Zᴴ]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type, hZ']
  rw [terminalRaw_eq_sub_normal M hM, Matrix.mul_sub, Matrix.trace_sub, htrace, sub_zero]

/-- Conjugation of the tangent matrix is adjoint to reverse conjugation of the
covector for the complex trace pairing. -/
theorem trace_pairing_conjugate {ι : Type*} [Fintype ι] (Z U H : Matrix ι ι ℂ) :
    (Zᴴ * (U * H * Uᴴ)).trace = ((Uᴴ * Z * U)ᴴ * H).trace := by
  calc
    _ = ((Zᴴ * U * H) * Uᴴ).trace := by simp only [mul_assoc]
    _ = (Uᴴ * (Zᴴ * U * H)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

/-- The terminal-coordinate pairing with a transported horizontal variation. -/
theorem inner_terminalRaw_conjugate_body (Z U : Ambient κ ν) (hZ : Zᴴ = -Z)
    (hzero : Z.toBlocks₂₂ = 0) (x : Coupling κ ν) :
    inner ℝ (couplingCoordinates Z)
      (couplingCoordinates (terminalRaw (U * body x * Uᴴ))) =
      2 * inner ℝ (couplingCoordinates (Uᴴ * Z * U).toBlocks₁₂) x := by
  have hM : (U * body x * Uᴴ)ᴴ = -(U * body x * Uᴴ) := by
    simp [Matrix.conjTranspose_mul, body_skew, mul_assoc]
  have hZ' : (Uᴴ * Z * U)ᴴ = -(Uᴴ * Z * U) := by
    simp [Matrix.conjTranspose_mul, hZ, mul_assoc]
  rw [← coordinates_pairing, trace_pairing_terminalRaw Z _ hzero hM, trace_pairing_conjugate]
  exact trace_pairing _ hZ' x

/-- The continuous control covector obtained by transporting a terminal covector. -/
noncomputable def terminalCovectorKernel {T : Type*} [TopologicalSpace T]
    (U : C(T, Ambient κ ν)) (Z : Ambient κ ν) : C(T, Coupling κ ν) where
  toFun t := (2 : ℝ) • couplingCoordinates ((U t)ᴴ * Z * U t).toBlocks₁₂
  continuous_toFun := by
    have hstar : Continuous (fun t => (U t)ᴴ) := U.continuous.star
    have hprod : Continuous (fun t => (U t)ᴴ * Z * U t) :=
      (hstar.mul continuous_const).mul U.continuous
    have hblock : Continuous (fun t => ((U t)ᴴ * Z * U t).toBlocks₁₂) :=
      continuous_matrix fun i j => hprod.matrix_elem (Sum.inl i) (Sum.inr j)
    have htwo : Continuous (fun _ : T => (2 : ℝ)) := continuous_const
    exact htwo.smul (coordinatesCLM.continuous.comp hblock)

theorem inner_terminalRaw_eq_kernel {T : Type*} [TopologicalSpace T]
    (U : C(T, Ambient κ ν)) (Z : Ambient κ ν) (hZ : Zᴴ = -Z)
    (hzero : Z.toBlocks₂₂ = 0) (t : T) (x : Coupling κ ν) :
    inner ℝ (couplingCoordinates Z)
      (couplingCoordinates (terminalRaw (U t * body x * (U t)ᴴ))) =
      inner ℝ (terminalCovectorKernel U Z t) x := by
  rw [inner_terminalRaw_conjugate_body Z (U t) hZ hzero]
  exact (real_inner_smul_left _ _ _).symm

open Isoholonomic.TerminalTangent MeasureTheory

noncomputable section

local instance : ContinuousENorm (Ambient κ ν) :=
  SeminormedAddGroup.toContinuousENorm

/-- The covector kernel indexed by the Hilbert space of terminal tangent coordinates. -/
noncomputable def tangentCovectorKernel {T : Type*} [TopologicalSpace T]
    (U : C(T, Ambient κ ν)) (z : space (κ := κ) (ν := ν)) : C(T, Coupling κ ν) :=
  terminalCovectorKernel U (couplingMatrix (z : AmbientCoordinates κ ν))

theorem inner_coordinate_eq_kernel {T : Type*} [TopologicalSpace T]
    (U : C(T, Ambient κ ν)) (z : space (κ := κ) (ν := ν)) (t : T) (x : Coupling κ ν) :
    inner ℝ z (coordinate (U t * body x * (U t)ᴴ)) =
      inner ℝ (tangentCovectorKernel U z t) x := by
  let Z := couplingMatrix (z : AmbientCoordinates κ ν)
  have hZ : Zᴴ = -Z ∧ Z.toBlocks₂₂ = 0 := z.property
  change inner ℝ (z : AmbientCoordinates κ ν)
    (couplingCoordinates (terminalRaw (U t * body x * (U t)ᴴ))) =
    inner ℝ (terminalCovectorKernel U Z t) x
  simpa only [Z, couplingCoordinates_matrix] using
    inner_terminalRaw_eq_kernel U Z hZ.1 hZ.2 t x

/-- The terminal-coordinate pairing of an integral of transported horizontal
variations is the integral of the continuous covector paired with the control. -/
theorem inner_coordinate_integral_eq_kernel {T : Type*} [TopologicalSpace T]
    [MeasurableSpace T] {μ : Measure T}
    (U : C(T, Ambient κ ν)) (z : space (κ := κ) (ν := ν)) (h : T → Coupling κ ν)
    (hInt : Integrable (fun t => U t * body (h t) * (U t)ᴴ) μ) :
    inner ℝ z (coordinate (∫ t, U t * body (h t) * (U t)ᴴ ∂μ)) =
      ∫ t, inner ℝ (tangentCovectorKernel U z t) (h t) ∂μ := by
  let L : Ambient κ ν →L[ℝ] ℝ := (innerSL ℝ z).comp coordinate
  change L (∫ t, U t * body (h t) * (U t)ᴴ ∂μ) = _
  calc
    _ = ∫ t, L (U t * body (h t) * (U t)ᴴ) ∂μ := (L.integral_comp_comm hInt).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t =>
      inner_coordinate_eq_kernel U z t (h t))

end
end Isoholonomic.TerminalPairing

#print axioms Isoholonomic.TerminalPairing.trace_pairing_terminalRaw
#print axioms Isoholonomic.TerminalPairing.trace_pairing_conjugate
#print axioms Isoholonomic.TerminalPairing.inner_terminalRaw_conjugate_body

#print axioms Isoholonomic.TerminalPairing.inner_terminalRaw_eq_kernel

#print axioms Isoholonomic.TerminalPairing.inner_coordinate_integral_eq_kernel
