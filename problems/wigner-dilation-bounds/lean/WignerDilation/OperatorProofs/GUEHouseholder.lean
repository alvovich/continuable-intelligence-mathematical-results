import WignerDilation.OperatorProofs.GUEUnitaryInvariance

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex Householder reflection of the line of the declared vector. The zero
vector gives the identity, using the totalized inverse. -/
def complexHouseholder (v : ι → ℂ) : Matrix ι ι ℂ :=
  1 - (2 / (star v ⬝ᵥ v)) • vecMulVec v (star v)

omit [DecidableEq ι] in
theorem star_dotProduct_self (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

omit [DecidableEq ι] in
private theorem vzero_of_star_dotProduct_self_eq_zero (v : ι → ℂ)
    (h : star v ⬝ᵥ v = 0) : v = 0 := by
  rw [star_dotProduct_self, Complex.ofReal_eq_zero] at h
  have hi : ∀ i : ι, ‖v i‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg ‖v i‖)).mp h |> fun hf i ↦ hf i (Finset.mem_univ i)
  ext i
  exact norm_eq_zero.mp (by nlinarith [hi i, sq_nonneg (‖v i‖ + 1), sq_nonneg (‖v i‖ - 1)])

omit [DecidableEq ι] in
private theorem rankOne_sq (v : ι → ℂ) :
    vecMulVec v (star v) * vecMulVec v (star v) =
      (star v ⬝ᵥ v) • vecMulVec v (star v) := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem complexHouseholder_hermitian (v : ι → ℂ) :
    (complexHouseholder v)ᴴ = complexHouseholder v := by
  simp [complexHouseholder, star_dotProduct_self, conjTranspose_sub,
    conjTranspose_smul]

theorem complexHouseholder_sq (v : ι → ℂ) :
    complexHouseholder v * complexHouseholder v = 1 := by
  by_cases hs : star v ⬝ᵥ v = 0
  · simp [complexHouseholder, hs]
  · let s := star v ⬝ᵥ v
    let A := vecMulVec v (star v)
    let w : ℂ := 2 / s
    have hw : w * w * s = w + w := by dsimp [w]; field_simp; ring
    change (1 - w • A) * (1 - w • A) = 1
    have hr : (w • A) * (w • A) = (w + w) • A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, rankOne_sq]
      simp only [smul_smul]
      change (w * (w * s)) • A = _
      rw [← mul_assoc, hw]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, mul_one, one_mul, hr,
      add_smul]
    abel

theorem complexHouseholder_unitary (v : ι → ℂ) :
    (complexHouseholder v)ᴴ * complexHouseholder v = 1 ∧
      complexHouseholder v * (complexHouseholder v)ᴴ = 1 := by
  rw [complexHouseholder_hermitian]
  exact ⟨complexHouseholder_sq v, complexHouseholder_sq v⟩

/-- A reflection whose defining vector has half its squared norm as its inner
product with the incoming column subtracts that defining vector from the column. -/
theorem complexHouseholder_mulVec_of_half
    (v b : ι → ℂ) (h : 2 * (star v ⬝ᵥ b) = star v ⬝ᵥ v) :
    complexHouseholder v *ᵥ b = b - v := by
  by_cases hs : star v ⬝ᵥ v = 0
  · have hv := vzero_of_star_dotProduct_self_eq_zero v hs
    subst v
    simp [complexHouseholder, vecMulVec]
  · have hsc : (2 / (star v ⬝ᵥ v)) * (star v ⬝ᵥ b) = 1 := by
      field_simp
      linear_combination h
    rw [complexHouseholder, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, op_smul_eq_mul, smul_eq_mul]
    rw [mul_comm (v i) (star v ⬝ᵥ b), ← mul_assoc, hsc, one_mul]

end

end WignerDilation.OperatorProofs
