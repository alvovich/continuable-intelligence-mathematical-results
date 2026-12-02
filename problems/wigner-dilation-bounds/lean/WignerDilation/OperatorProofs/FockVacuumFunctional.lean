import WignerDilation.OperatorProofs.FockVacuumSeparates
import WignerDilation.OperatorProofs.VectorStateRange

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open ContinuousLinearMap
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- Trace of the vacuum matrix expectations, normalized by the fixed matrix level. -/
noncomputable def fockMatrixVacuumFunctional :
    CStarMatrix (Fin k) (Fin k) (FockOperator ι) →ₗ[ℝ] ℝ where
  toFun T := (∑ i : Fin k, (⟪vacuumVector, T i i vacuumVector⟫_ℂ).re) / (k : ℝ)
  map_add' T S := by
    change (∑ i : Fin k, (⟪vacuumVector, (T i i + S i i) vacuumVector⟫_ℂ).re) / (k : ℝ) = _
    simp only [add_apply, inner_add_right, Complex.add_re, Finset.sum_add_distrib, add_div]
  map_smul' r T := by
    change (∑ i : Fin k, (⟪vacuumVector, (r • T i i) vacuumVector⟫_ℂ).re) / (k : ℝ) = _
    simp only [smul_apply, inner_smul_right_eq_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum,
      mul_div_assoc, smul_eq_mul, RingHom.id_apply]

/-- The normalized matrix vacuum functional of a Gram square is the actual
sum of the squared norms of all entries applied to the vacuum. -/
theorem fockMatrixVacuumFunctional_star_mul
    (T : CStarMatrix (Fin k) (Fin k) (FockOperator ι)) :
    fockMatrixVacuumFunctional (star T * T) =
      (∑ i : Fin k, ∑ j : Fin k, ‖T j i vacuumVector‖ ^ 2) / (k : ℝ) := by
  change (∑ i : Fin k, (⟪vacuumVector,
    (∑ j, star (T j i) * T j i) vacuumVector⟫_ℂ).re) / (k : ℝ) = _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (⟪vacuumVector, (T j i).adjoint (T j i vacuumVector)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change ((Complex.ofReal ‖T j i vacuumVector‖) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Faithfulness on the actual amplified semicircular algebra, expressed on
Gram squares with all matrix entries in the norm-closed generated algebra. -/
theorem fockMatrixVacuumFunctional_star_mul_pos {T : CStarMatrix (Fin k) (Fin k) (FockOperator ι)}
    (hk : 0 < k) (hT : T ≠ 0)
    (hg : ∀ i j : Fin k, T i j ∈ generatedCStar (semicircular (ι := ι))) :
    0 < fockMatrixVacuumFunctional (star T * T) := by
  rw [fockMatrixVacuumFunctional_star_mul]
  apply div_pos _ (by exact_mod_cast hk)
  by_contra! h
  apply hT
  ext j i x w
  have hh : ‖T j i vacuumVector‖ ^ 2 ≤ 0 := by
    have h₁ : ‖T j i vacuumVector‖ ^ 2 ≤ ∑ t : Fin k, ‖T t i vacuumVector‖ ^ 2 :=
      Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖T c i vacuumVector‖) (Finset.mem_univ j)
    have h₂ : (∑ t : Fin k, ‖T t i vacuumVector‖ ^ 2) ≤
        ∑ r : Fin k, ∑ t : Fin k, ‖T t r vacuumVector‖ ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg ‖T t r vacuumVector‖)
        (Finset.mem_univ i)
    exact h₁.trans (h₂.trans h)
  have hV : T j i vacuumVector = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (T j i vacuumVector)]
  have h0 := fockVacuum_separating ⟨T j i, hg j i⟩ hV
  change T j i = 0 at h0
  change T j i x w = 0
  rw [h0]
  rfl

end WignerDilation.OperatorProofs
