import Isoholonomic.Frames.ExactMinimum.BlockEnergy
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! Euclidean control coordinates for complex horizontal block matrices. -/

namespace Isoholonomic.ControlModel

open Matrix
open scoped Matrix.Norms.Frobenius BigOperators

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- Real and imaginary coordinates of the coupling block, with its Hilbert–Schmidt metric. -/
abbrev Coupling (κ ν : Type*) := EuclideanSpace ℝ (κ × ν × Fin 2)

/-- Decode the real Hilbert-space coordinates as a complex coupling matrix. -/
def couplingMatrix (x : Coupling κ ν) : Matrix κ ν ℂ :=
  fun i j => ⟨x (i, j, 0), x (i, j, 1)⟩

/-- The inverse coordinate map. -/
noncomputable def couplingCoordinates (B : Matrix κ ν ℂ) : Coupling κ ν :=
  WithLp.toLp 2 (fun ijk => if ijk.2.2 = 0 then (B ijk.1 ijk.2.1).re else (B ijk.1 ijk.2.1).im)

omit [Fintype κ] [Fintype ν] in
theorem couplingMatrix_coordinates (B : Matrix κ ν ℂ) :
    couplingMatrix (couplingCoordinates B) = B := by
  ext i j
  apply Complex.ext <;> simp [couplingMatrix, couplingCoordinates]


omit [Fintype κ] [Fintype ν] in
theorem couplingCoordinates_matrix (x : Coupling κ ν) :
    couplingCoordinates (couplingMatrix x) = x := by
  ext a
  rcases a with ⟨i, j, k⟩
  fin_cases k <;> simp [couplingCoordinates, couplingMatrix]

/-- Real Euclidean coordinates as a continuous linear map. -/
noncomputable def coordinatesCLM : Matrix κ ν ℂ →L[ℝ] Coupling κ ν :=
  (show Matrix κ ν ℂ →ₗ[ℝ] Coupling κ ν from
    { toFun := couplingCoordinates
      map_add' := fun X Y => by
        ext a
        rcases a with ⟨i, j, k⟩
        fin_cases k <;> simp [couplingCoordinates]
      map_smul' := fun c X => by
        ext a
        rcases a with ⟨i, j, k⟩
        fin_cases k <;> simp [couplingCoordinates] }).toContinuousLinearMap

/-- The real Euclidean pairing is the real part of the complex matrix trace pairing. -/
theorem coordinates_pairing (B X : Matrix κ ν ℂ) :
    (Bᴴ * X).trace.re = inner ℝ (couplingCoordinates B) (couplingCoordinates X) := by
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, couplingCoordinates, Complex.mul_re, mul_comm]

/-- The horizontal body matrix represented by a coupling block. -/
def body (x : Coupling κ ν) : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ :=
  Matrix.fromBlocks 0 (couplingMatrix x) (-(couplingMatrix x)ᴴ) 0

omit [Fintype κ] [Fintype ν] in
theorem body_skew (x : Coupling κ ν) : (body x)ᴴ = -body x := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [body, Matrix.conjTranspose_apply, Matrix.neg_apply]

/-- The body generator is a bounded real-linear function of the coupling coordinates. -/
noncomputable def bodyCLM : Coupling κ ν →L[ℝ] Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ :=
  (show Coupling κ ν →ₗ[ℝ] Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ from
    { toFun := body
      map_add' := fun x y => by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [body, Matrix.conjTranspose_apply, couplingMatrix, Complex.ext_iff, add_comm]
      map_smul' := fun r x => by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [body, Matrix.conjTranspose_apply, couplingMatrix, Complex.ext_iff]
            }).toContinuousLinearMap

/-- The squared Euclidean control norm is the squared Hilbert–Schmidt coupling norm. -/
theorem coupling_norm_sq (x : Coupling κ ν) :
    ‖x‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (couplingMatrix x i j) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, couplingMatrix, Complex.normSq, pow_two]


omit [Fintype κ] [Fintype ν] in
/-- Every skew-Hermitian matrix with vanishing diagonal blocks is represented by its coupling. -/
theorem body_of_horizontal (A : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ)
    (hskew : Aᴴ = -A) (h₁ : A.toBlocks₁₁ = 0) (h₂ : A.toBlocks₂₂ = 0) :
    body (couplingCoordinates A.toBlocks₁₂) = A := by
  unfold body
  rw [couplingMatrix_coordinates]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [Matrix.toBlocks₁₁] using (congrFun (congrFun h₁ i) j).symm
  · rfl
  · have h := congrArg (fun M : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ => M (Sum.inr i) (Sum.inl j)) hskew
    have h' : star (A (Sum.inl j) (Sum.inr i)) = -A (Sum.inr i) (Sum.inl j) := h
    simp [Matrix.conjTranspose_apply, Matrix.toBlocks₁₂, h']
  · simpa [Matrix.toBlocks₂₂] using (congrFun (congrFun h₂ i) j).symm


/-- Half the squared Hilbert–Schmidt norm of the body control is the squared control norm. -/
theorem body_energy (x : Coupling κ ν) :
    ((body x)ᴴ * body x).trace.re = 2 * ‖x‖ ^ 2 := by
  let B := couplingMatrix x
  have hprod : (body x)ᴴ * body x = Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
    rw [body_skew]
    change -(Matrix.fromBlocks 0 B (-Bᴴ) 0) * Matrix.fromBlocks 0 B (-Bᴴ) 0 = _
    rw [Matrix.neg_mul, Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_neg, Matrix.neg_mul]
  have htrace : (Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B)).trace =
      (B * Bᴴ).trace + (Bᴴ * B).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hprod, htrace, Matrix.trace_mul_comm B Bᴴ, Complex.add_re,
    Isoholonomic.BlockEnergy.trace_gram_re, coupling_norm_sq]
  unfold Isoholonomic.BlockEnergy.hilbertSchmidtSq
  simp_rw [Complex.sq_norm]
  have hs : ∑ j, ∑ i, Complex.normSq (couplingMatrix x i j) =
      ∑ i, ∑ j, Complex.normSq (couplingMatrix x i j) := Finset.sum_comm
  rw [hs]
  ring


/-- Pairing a skew-Hermitian covector with a horizontal control uses
only the coupling coordinates of the covector. -/
theorem trace_pairing (Z : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ) (hZ : Zᴴ = -Z)
    (x : Coupling κ ν) :
    (Zᴴ * body x).trace.re =
      2 * inner ℝ (couplingCoordinates Z.toBlocks₁₂) x := by
  let B := Z.toBlocks₁₂
  let A := Z.toBlocks₁₁
  let D := Z.toBlocks₂₂
  let X := couplingMatrix x
  have hZ₀ : Z = Matrix.fromBlocks A B (-Bᴴ) D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · have h := congrArg (fun M : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ =>
        M (Sum.inr i) (Sum.inl j)) hZ
      change star (Z (Sum.inl j) (Sum.inr i)) = -Z (Sum.inr i) (Sum.inl j) at h
      simp [B, Matrix.conjTranspose_apply, Matrix.toBlocks₁₂, h]
    · rfl
  have hTrace :
      (Zᴴ * body x).trace = (B * Xᴴ).trace + (Bᴴ * X).trace := by
    rw [hZ, hZ₀, Matrix.neg_mul]
    change (-(Matrix.fromBlocks A B (-Bᴴ) D * Matrix.fromBlocks 0 X (-Xᴴ) 0)).trace = _
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.mul_neg, Matrix.neg_mul, add_comm]
  have hconj : (B * Xᴴ).trace.re = (Bᴴ * X).trace.re := by
    rw [Matrix.trace_mul_comm B Xᴴ, ← Complex.conj_re (Matrix.trace (Xᴴ * B))]
    change (star ((Xᴴ * B).trace)).re = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcoord : (Bᴴ * X).trace.re = inner ℝ (couplingCoordinates B) x := by
    rw [coordinates_pairing, show X = couplingMatrix x from rfl, couplingCoordinates_matrix]
  rw [hTrace, Complex.add_re, hconj, hcoord]
  ring

end Isoholonomic.ControlModel

#print axioms Isoholonomic.ControlModel.body_skew
#print axioms Isoholonomic.ControlModel.coupling_norm_sq

#print axioms Isoholonomic.ControlModel.body_of_horizontal

#print axioms Isoholonomic.ControlModel.body_energy

#print axioms Isoholonomic.ControlModel.trace_pairing
