import PositiveObservableReduction.Example

/-!
# The weighted complement as `im(Q⁻¹ Oᵀ)`

In the reachable four-state system, the weighted observable complement `V = {x : x₄ = 0}` equals
`im(Q⁻¹ Oᵀ)` for the observability matrix `O` of `(0, C)`, and the inverse weight is positive
definite, so the parametrization `im(Q' Oᵀ)` describes the same complement with `Q' = Q⁻¹`
(proof of Proposition 2).
-/

open Matrix
open scoped BigOperators

namespace PositiveObservableReduction

/-- The inverse weight `S Sᵀ`. -/
def exampleQinv : Matrix (Fin 4) (Fin 4) ℝ := metricS * metricSᵀ

theorem metricS_mul_metricL : metricS * metricL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [metricS, metricL, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem exampleQ_mul_Qinv : exampleQ * exampleQinv = 1 := by
  have hLS : metricL * metricS = 1 := mul_eq_one_comm.mp metricS_mul_metricL
  calc exampleQ * exampleQinv = metricLᵀ * (metricL * metricS) * metricSᵀ := by
        simp only [exampleQ, exampleQinv, Matrix.mul_assoc]
    _ = 1 := by
        rw [hLS, Matrix.mul_one, ← Matrix.transpose_mul, metricS_mul_metricL,
          Matrix.transpose_one]

theorem exampleQ_inv : exampleQ⁻¹ = exampleQinv :=
  Matrix.inv_eq_right_inv exampleQ_mul_Qinv

theorem exampleQinv_pos_def : exampleQinv.PosDef := by
  have h : metricLᵀ * metricSᵀ = 1 := by
    rw [← Matrix.transpose_mul, metricS_mul_metricL, Matrix.transpose_one]
  have hinj : Function.Injective metricSᵀ.mulVec := by
    intro x y heq
    have hxy := congrArg (metricLᵀ *ᵥ ·) heq
    simpa only [mulVec_mulVec, h, one_mulVec] using hxy
  simpa [exampleQinv, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (R := ℝ) (n := Fin 4)).conjTranspose_mul_mul_same hinj

/-- The rows of the observability matrix of `(0, C)` beyond time zero vanish. -/
theorem observability_zero_transpose_mulVec (v : Fin (Fintype.card (Fin 4)) × Fin 3 → ℝ) :
    (observability (0 : Matrix (Fin 4) (Fin 4) ℝ) exampleC)ᵀ *ᵥ v =
      exampleCᵀ *ᵥ (fun a => v (⟨0, by simp⟩, a)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, observability, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · simp
  · intro b _ hb
    have hb0 : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [zero_pow hb0]
  · simp

theorem exampleC_mul_metricS : exampleC * metricS = !![1, 0, 1, 0; 0, 1, 2, 0; 1, 1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleC, metricS, Matrix.mul_apply, Fin.sum_univ_succ]

theorem exampleQinv_mul_C_transpose_mulVec (y : Fin 3 → ℝ) :
    (exampleQinv * exampleCᵀ) *ᵥ y = ![y 0 + y 2, y 1 + y 2, y 0 + 2 * y 1 + y 2, 0] := by
  have h : exampleQinv * exampleCᵀ = metricS * (exampleC * metricS)ᵀ := by
    rw [Matrix.transpose_mul, exampleQinv, Matrix.mul_assoc]
  rw [h, exampleC_mul_metricS, ← mulVec_mulVec, mulVec_transpose]
  ext i
  fin_cases i <;>
    (simp [metricS, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]; try ring)

/-- **The weighted complement is `im(Q⁻¹ Oᵀ)`** for the reachable system's observability
matrix. -/
theorem weighted_complement_eq_range_inverse (x : Fin 4 → ℝ) :
    x ∈ LinearMap.range
        (exampleQ⁻¹ * (observability (0 : Matrix (Fin 4) (Fin 4) ℝ) exampleC)ᵀ).mulVecLin ↔
      x ∈ LinearMap.range (complementJ * complementE).mulVecLin := by
  rw [coordinate_projector.2, complement_range, exampleQ_inv]
  constructor
  · rintro ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, observability_zero_transpose_mulVec,
      mulVec_mulVec, exampleQinv_mul_C_transpose_mulVec]
    rfl
  · intro h
    let y : Fin 3 → ℝ :=
      ![x 0 - (x 1 - (x 2 - x 0) / 2), (x 2 - x 0) / 2, x 1 - (x 2 - x 0) / 2]
    refine ⟨fun a => if (a.1 : ℕ) = 0 then y a.2 else 0, ?_⟩
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, observability_zero_transpose_mulVec,
      mulVec_mulVec]
    simp only [if_true]
    rw [exampleQinv_mul_C_transpose_mulVec]
    ext i
    fin_cases i
    · simp [y]
    · simp [y]
    · simp [y]; ring
    · simp [h]

end PositiveObservableReduction
