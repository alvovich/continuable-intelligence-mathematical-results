import Isoholonomic.Frames.IsoholonomicBridge
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Linear algebra of endpoint transversality and abnormal controls. -/

namespace Isoholonomic.EndpointCovector

open Matrix
open scoped BigOperators

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]

/-- A skew-Hermitian normal block orthogonal to every trace-free
skew-Hermitian variation has scalar compression. -/
theorem scalar_of_orthogonal_traceFree [Nonempty ν] (D : Matrix ν ν ℂ)
    (hD : Dᴴ = -D)
    (hOrth : ∀ Z : Matrix ν ν ℂ, Zᴴ = -Z → Z.trace = 0 →
      (Dᴴ * Z).trace.re = 0) :
    D = Matrix.diagonal (fun _ => D.trace / Fintype.card ν) := by
  let c : ℂ := D.trace / Fintype.card ν
  let S : Matrix ν ν ℂ := Matrix.diagonal fun _ => c
  let Z := D - S
  have hcard : (Fintype.card ν : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card ν ≠ 0)
  have hDtrace : star D.trace = -D.trace := by
    rw [← Matrix.trace_conjTranspose, hD, Matrix.trace_neg]
  have hc : star c = -c := by
    simp only [c, star_div₀, star_natCast, hDtrace, neg_div]
  have hSstar : Sᴴ = -S := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [S] using hc
    · simp [S, hij, Ne.symm hij]
  have hS : S.trace = D.trace := by
    simp only [S, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    field_simp
  have hZtrace : Z.trace = 0 := by simp [Z, Matrix.trace_sub, hS]
  have hZstar : Zᴴ = -Z := by
    simp only [Z, Matrix.conjTranspose_sub, hD, hSstar, neg_sub_neg, neg_sub]
  have hDsplit : D = S + Z := by
    dsimp [Z]
    abel
  have hzero : (Sᴴ * Z).trace = 0 := by
    have hmul : Sᴴ * Z = (star c) • Z := by
      ext i j
      simp [S, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, smul_eq_mul]
    rw [hmul, Matrix.trace_smul, hZtrace, smul_zero]
  have hGram := hOrth Z hZstar hZtrace
  rw [hDsplit, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add,
    hzero, zero_add] at hGram
  rw [
    Isoholonomic.Frames.IsoholonomicBridge.trace_conjTranspose_mul_self_re
  ] at hGram
  have hZ : Z = 0 := by
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hGram j (Finset.mem_univ j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hj i
      (Finset.mem_univ i)
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  simpa [hZ, S, c] using hDsplit

omit [Fintype ν] [DecidableEq ν] in
/-- The range of the noncentral top block of an abnormal multiplier is
annihilated by the control's adjoint coupling. -/
theorem abnormal_range_annihilated (A : Matrix κ κ ℂ) (B : Matrix κ ν ℂ)
    (hA : Aᴴ = -A) (hAB : A * B = 0) (v : κ → ℂ) :
    Bᴴ *ᵥ (A *ᵥ v) = 0 := by
  have hstar := congrArg Matrix.conjTranspose hAB
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hA, Matrix.mul_neg, neg_eq_zero] at hstar
  rw [Matrix.mulVec_mulVec, hstar, Matrix.zero_mulVec]

end Isoholonomic.EndpointCovector

#print axioms Isoholonomic.EndpointCovector.scalar_of_orthogonal_traceFree
#print axioms Isoholonomic.EndpointCovector.abnormal_range_annihilated
