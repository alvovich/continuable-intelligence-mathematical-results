import WignerDilation.OperatorProofs.GUECovariance
import Mathlib.LinearAlgebra.Matrix.Kronecker

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Kronecker

noncomputable section

variable {d k N : ℕ}

/-- The actual self-adjoint affine matrix pencil on the amplified finite GUE tuple. -/
def gueAffinePencil (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (g : Fin d × (Fin N × Fin N) → ℝ) :
    Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ :=
  C ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) +
    ∑ i, A i ⊗ₖ gueMatrix (fun p ↦ g (i, p))

/-- Coefficient of one actual independent real Gaussian in the amplified pencil. -/
def guePencilCoefficient (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (q : Fin d × (Fin N × Fin N)) : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ :=
  A q.1 ⊗ₖ Matrix.of (gueEntryCoeff q.2)

/-- The Gaussian pencil is the finite linear Gaussian model with the explicit
Kronecker coefficients, in exactly the actual entry variance normalization. -/
theorem gueAffinePencil_eq_sum (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (g : Fin d × (Fin N × Fin N) → ℝ) :
    gueAffinePencil C A g = C ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ q : Fin d × (Fin N × Fin N), g q • guePencilCoefficient A q := by
  ext a b
  simp only [gueAffinePencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change A i a.1 b.1 * gueMatrix (fun p ↦ g (i, p)) a.2 b.2 = ∑ p : Fin N × Fin N,
    (g (i, p) : ℂ) * (A i a.1 b.1 * gueEntryCoeff p a.2 b.2)
  rw [gueMatrix_entry_eq_sum_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Each coefficient has the exact reversed-index complex conjugacy forced by
the literal Hermitian GUE normalization. -/
theorem star_gueEntryCoeff_eq {i j : Fin N} (q : Fin N × Fin N) :
    star (gueEntryCoeff q i j) = gueEntryCoeff q j i := by
  let z : Fin N × Fin N → ℝ := Pi.single q 1
  have hz (a b : Fin N) : gueMatrix z a b = gueEntryCoeff q a b := by
    rw [gueMatrix_entry_eq_sum_coeff, Finset.sum_eq_single q]
    · simp [z]
    · intro p _ hp
      simp [z, hp]
    · exact fun h ↦ False.elim (h (Finset.mem_univ q))
  rw [← hz i j, ← hz j i]
  exact congrFun (congrFun (gueMatrix_isHermitian z) j) i

theorem guePencilCoefficient_hermitian
    {A : Fin d → Matrix (Fin k) (Fin k) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (q : Fin d × (Fin N × Fin N)) : (guePencilCoefficient A q).IsHermitian := by
  ext i j
  change star ((A q.1) j.1 i.1 * gueEntryCoeff q.2 j.2 i.2) =
    (A q.1) i.1 j.1 * gueEntryCoeff q.2 i.2 j.2
  have h : star ((A q.1) j.1 i.1) = (A q.1) i.1 j.1 :=
    congrFun (congrFun (hA q.1) i.1) j.1
  rw [star_mul, h, star_gueEntryCoeff_eq, mul_comm]

/-- Exact covariance tensor of the affine pencil, before applying any spectral
comparison. Independence across the labels is accounted for by the single sum. -/
theorem sum_guePencilCoefficient_mul
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (a b c e : Fin k × Fin N) :
    ∑ q : Fin d × (Fin N × Fin N),
      guePencilCoefficient A q a b * guePencilCoefficient A q c e =
    if a.2 = e.2 ∧ b.2 = c.2 then
      (N : ℂ)⁻¹ * (∑ i, A i a.1 b.1 * A i c.1 e.1) else 0 := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin d, ∑ q : Fin N × Fin N,
    (A i a.1 b.1 * gueEntryCoeff q a.2 b.2) * (A i c.1 e.1 * gueEntryCoeff q c.2 e.2)) = _
  have hh (i : Fin d) (q : Fin N × Fin N) :
      A i a.1 b.1 * gueEntryCoeff q a.2 b.2 *
        (A i c.1 e.1 * gueEntryCoeff q c.2 e.2) =
      (A i a.1 b.1 * A i c.1 e.1) * (gueEntryCoeff q a.2 b.2 * gueEntryCoeff q c.2 e.2) := by
    ring
  simp_rw [hh, ← Finset.mul_sum, sum_gueEntryCoeff_mul]
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp

/-- In the normalized Gaussian pencil, the sum of all coefficient squares is
the outer coefficient-square sum tensored with the identity. -/
theorem sum_guePencilCoefficient_sq (hN : 0 < N)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) :
    (∑ q : Fin d × (Fin N × Fin N), guePencilCoefficient A q * guePencilCoefficient A q) =
      (∑ i, A i * A i) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  ext a b
  change (∑ q : Fin d × (Fin N × Fin N), guePencilCoefficient A q *
      guePencilCoefficient A q) a b =
    (∑ i, A i * A i) a.1 b.1 * (1 : Matrix (Fin N) (Fin N) ℂ) a.2 b.2
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  simp_rw [sum_guePencilCoefficient_mul]
  by_cases h : a.2 = b.2
  · simp only [h, and_self, if_true, mul_one, Fintype.sum_prod_type,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [← mul_assoc, mul_inv_cancel₀ hC, one_mul]
    exact Finset.sum_comm
  · simp [h]

end

end WignerDilation.OperatorProofs
