import WignerDilation.OperatorProofs.GUESweep
import WignerDilation.OperatorProofs.TridiagonalBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The local quadratic bound retains the first coordinate's unused off-diagonal budget,
allowing the next scalar block to be added without accumulating the norm over dimensions. -/
def boundaryEnergyBound (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b : ℝ) : Prop :=
  ∀ v : Fin (n + 1) → ℂ,
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ (a + 2 * b) * (∑ i, ‖v i‖ ^ 2) - b * ‖v 0‖ ^ 2

theorem norm_le_of_boundaryEnergyBound
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : boundaryEnergyBound A a b) :
    ‖A‖ ≤ a + 2 * b := by
  have hN : ‖A‖ = ‖(fun i ↦ (hA.eigenvalues i : ℂ))‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hN, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let v := (hA.eigenvectorBasis i).ofLp
  have h1 : ∑ j, ‖v j‖ ^ 2 = 1 := by
    have hn : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.norm_eq_one i
    change (∑ j, ‖(hA.eigenvectorBasis i) j‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2, hn, one_pow]
  have hEig : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  specialize h v
  rw [hEig, dotProduct_smul, star_dotProduct_self, h1, Complex.ofReal_one,
    Complex.real_smul, mul_one] at h
  exact h.trans (by nlinarith [mul_nonneg hb (sq_nonneg ‖v 0‖)])

/-- A one-dimensional matrix starts the bound with room for the first link. -/
theorem boundaryEnergyBound_singleton
    {A : Matrix (Fin 1) (Fin 1) ℂ} {a b : ℝ} (hb : 0 ≤ b)
    (hA : ‖A 0 0‖ ≤ a) : boundaryEnergyBound A a b := by
  intro v
  change ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤
    (a + 2 * b) * (∑ i : Fin 1, ‖v i‖ ^ 2) - b * ‖v 0‖ ^ 2
  have hv : A *ᵥ v = fun _ ↦ A 0 0 * v 0 := by
    funext j
    rw [(Subsingleton.elim j 0 : j = 0)]
    change (∑ k : Fin 1, A 0 k * v k) = A 0 0 * v 0
    exact Fin.sum_univ_one _
  have hInner : star v ⬝ᵥ (A *ᵥ v) = star (v 0) * (A 0 0 * v 0) := by
    rw [hv]
    change (∑ j : Fin 1, star (v j) * (A 0 0 * v 0)) = _
    exact Fin.sum_univ_one _
  rw [hInner, Fin.sum_univ_one, norm_mul, norm_mul, norm_star]
  have h := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖v 0‖)
  nlinarith [mul_nonneg hb (sq_nonneg ‖v 0‖)]

theorem protectedUnitary_preserves_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (v : ι → ℂ) :
    star (U *ᵥ v) ⬝ᵥ ((U * A * Uᴴ) *ᵥ (U *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.star_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [← mul_assoc, hu, Matrix.one_mul]

theorem protectedUnitary_preserves_vector_normSq {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (v : ι → ℂ) :
    (∑ i, ‖(U *ᵥ v) i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← star_dotProduct_self, ← star_dotProduct_self, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

end WignerDilation.OperatorProofs
