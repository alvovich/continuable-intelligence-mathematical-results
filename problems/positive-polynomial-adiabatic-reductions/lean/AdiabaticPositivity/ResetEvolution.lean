import AdiabaticPositivity.ResetPlant
import AdiabaticPositivity.ExponentialIdempotent

/-! # The actual unit-rate reset evolution is a convex mixture of channels -/

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open AdiabaticPositivity.ExponentialIdempotent

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev MatrixEnd (n : Type*) [Fintype n] [DecidableEq n] :=
  Matrix n n ℂ →L[ℂ] Matrix n n ℂ

theorem MatrixCP.id {a : Type*} : MatrixCP (LinearMap.id : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) := by
  intro k X hX
  exact hX

theorem MatrixCP.add {a b : Type*} {U V : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ}
    (hU : MatrixCP U) (hV : MatrixCP V) : MatrixCP (U + V) := by
  intro k X hX
  exact (hU k X hX).add (hV k X hX)

theorem MatrixCP.real_smul {a b : Type*} {U : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ}
    (hU : MatrixCP U) (r : ℝ) (hr : 0 ≤ r) : MatrixCP (r • U) := by
  intro k X hX
  exact (hU k X hX).smul hr

noncomputable def resetEnd (σ : Matrix n n ℂ) : MatrixEnd n :=
  LinearMap.toContinuousLinearMap (resetMap σ)

noncomputable def resetPlantEnd (σ : Matrix n n ℂ) : MatrixEnd n :=
  LinearMap.toContinuousLinearMap (resetPlant σ)

theorem resetEnd_mul_self (σ : Matrix n n ℂ) (hσ : σ.trace = 1) :
    resetEnd σ * resetEnd σ = resetEnd σ := by
  apply ContinuousLinearMap.ext
  intro X
  change (resetMap σ) (resetMap σ X) = resetMap σ X
  simp [resetMap, hσ]

private theorem end_real_smul (r : ℝ) (U : MatrixEnd n) : r • U = Complex.ofReal r • U := by
  apply ContinuousLinearMap.ext
  intro X
  ext i j
  change r • (U X i j) = Complex.ofReal r * U X i j
  exact Complex.real_smul

/-- The full exponential formula follows from the actual idempotent reset, not an ansatz. -/
theorem reset_exp_eq (σ : Matrix n n ℂ) (hσ : σ.trace = 1) (t : ℝ) :
    NormedSpace.exp (t • resetPlantEnd σ) =
      Real.exp (-t) • (1 : MatrixEnd n) + (1 - Real.exp (-t)) • resetEnd σ := by
  let P := resetEnd σ
  let Q : MatrixEnd n := 1 - P
  have hQ : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, resetEnd_mul_self σ hσ,
      sub_self, sub_zero, one_mul]
  have hEq : t • resetPlantEnd σ = (Complex.ofReal (-t)) • Q := by
    rw [← end_real_smul]
    have hrel : resetPlantEnd σ = -Q := by
      change P - 1 = -(1 - P)
      abel
    rw [hrel, smul_neg, neg_smul]
  rw [hEq, exp_smul_idem hQ, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← end_real_smul]
  change 1 + (Real.exp (-t)-1) • (1-P) = _
  module

/-- The literal exponential of the trace-one reset plant is CPTP at every forward time. -/
theorem reset_plant_cptp (σ : Matrix n n ℂ) (hσ : σ.trace = 1) (hpsd : σ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    MatrixCP (NormedSpace.exp (t • resetPlantEnd σ)).toLinearMap ∧
      ∀ X, (NormedSpace.exp (t • resetPlantEnd σ) X).trace = X.trace := by
  rw [reset_exp_eq σ hσ]
  have ht' : 0 ≤ 1 - Real.exp (-t) := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    linarith
  refine ⟨(MatrixCP.id.real_smul _ (Real.exp_pos _).le).add
    ((resetMap_cp σ hpsd).real_smul _ ht'), ?_⟩
  intro X
  change (Real.exp (-t) • X + (1 - Real.exp (-t)) • resetMap σ X).trace = X.trace
  rw [trace_add, trace_smul, trace_smul, resetMap_trace hσ, ← add_smul, add_sub_cancel]
  exact one_smul ℝ X.trace

end AdiabaticPositivity
