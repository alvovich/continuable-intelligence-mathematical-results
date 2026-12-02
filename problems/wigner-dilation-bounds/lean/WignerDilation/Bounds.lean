import WignerDilation.Signs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# A trace bound for sign moments

The certificate is expressed using the Loewner order on complex matrices.
The final lower bound uses the Euclidean operator norm.
-/

namespace WignerDilation

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι]

/-- The matrix obtained at one vertex of the sign cube. -/
noncomputable def signedSum (X : ι → Matrix n n ℂ) (ε : Signs ι) : Matrix n n ℂ :=
  ∑ i, sign ε i • X i

variable [DecidableEq ι] [Fintype n]

/-- A sign-indexed joint positive operator-valued measure for a tuple. -/
structure Joint [DecidableEq n] (Y : ι → Matrix n n ℂ) (E : Signs ι → Matrix n n ℂ) : Prop where
  positive : ∀ ε, (E ε).PosSemidef
  total : ∑ ε, E ε = 1
  moment : ∀ i, ∑ ε, sign ε i • E ε = Y i

/-- The real part of the unnormalized trace as a real linear map. -/
noncomputable def realTrace : Matrix n n ℂ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap n ℝ ℂ)

@[simp] theorem realTrace_apply (A : Matrix n n ℂ) : realTrace A = A.trace.re := rfl

theorem realTrace_pos {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ realTrace A :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

theorem trace_product_pos {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ realTrace (A * B) := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have ht : (A * (star C * C)).trace = (C * A * star C).trace := by
    calc
      _ = ((A * star C) * C).trace := by rw [mul_assoc]
      _ = (C * (A * star C)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc]
  rw [realTrace_apply, ht, Matrix.star_eq_conjTranspose]
  exact realTrace_pos (hA.mul_mul_conjTranspose_same C)

omit [DecidableEq ι] [Fintype n] in
theorem signedSum_hermitian {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).IsHermitian)
    (ε : Signs ι) : (signedSum X ε).IsHermitian := by
  simp only [Matrix.isHermitian_iff_isSelfAdjoint] at hX ⊢
  change star (signedSum X ε) = signedSum X ε
  simp only [signedSum, star_sum, star_smul, star_trivial, fun i => (hX i).star_eq]

variable [DecidableEq n]

omit [DecidableEq ι] in
theorem signedSum_le_norm {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).IsHermitian)
    (ε : Signs ι) : signedSum X ε ≤ ‖signedSum X ε‖ • (1 : Matrix n n ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact IsSelfAdjoint.le_algebraMap_norm_self
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (signedSum_hermitian hX ε))

theorem trace_bound {X : ι → Matrix n n ℂ} {E : Signs ι → Matrix n n ℂ}
    {t M : ℝ} (hE : Joint (fun i => t • X i) E)
    (hM : ∀ ε, signedSum X ε ≤ M • (1 : Matrix n n ℂ)) :
    t * (∑ i, realTrace (X i * X i)) ≤ M * Fintype.card n := by
  have heq : (∑ ε, signedSum X ε * E ε) = t • ∑ i, X i * X i := by
    simp only [signedSum, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, hE.moment i, mul_smul_comm]
  have hterm (ε : Signs ι) :
      realTrace (signedSum X ε * E ε) ≤ M * realTrace (E ε) := by
    have h := trace_product_pos (Matrix.le_iff.mp (hM ε)) (hE.positive ε)
    simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul,
      sub_nonneg] using h
  have h : (∑ ε, realTrace (signedSum X ε * E ε)) ≤ ∑ ε, M * realTrace (E ε) :=
    Finset.sum_le_sum (fun ε _ => hterm ε)
  rw [← map_sum, heq, map_smul, ← Finset.mul_sum, ← map_sum, hE.total] at h
  simpa [map_sum, smul_eq_mul] using h

/-- The normalized real trace for a finite matrix index. -/
noncomputable def normalizedTrace (A : Matrix n n ℂ) : ℝ :=
  realTrace A / Fintype.card n

theorem dilation_trace_bound [Nonempty n] {X : ι → Matrix n n ℂ}
    {E : Signs ι → Matrix n n ℂ} {c M : ℝ} (hc : 0 < c) (hMpos : 0 < M)
    (hX : ∀ i, (X i).IsHermitian)
    (hE : Joint (fun i => (2 * c)⁻¹ • X i) E)
    (hM : ∀ ε, ‖signedSum X ε‖ ≤ M) :
    (∑ i, normalizedTrace (X i * X i)) / (2 * M) ≤ c := by
  have hbound (ε : Signs ι) : signedSum X ε ≤ M • (1 : Matrix n n ℂ) :=
    (signedSum_le_norm hX ε).trans (smul_le_smul_of_nonneg_right (hM ε) (by simp))
  have h := trace_bound hE hbound
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * c)] at h
  simp only [normalizedTrace, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity : 0 < 2 * M),
    div_le_iff₀ (by positivity : 0 < (Fintype.card n : ℝ))]
  convert h using 1
  ring

end WignerDilation
