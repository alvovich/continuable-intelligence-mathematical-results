import WignerDilation.OperatorProofs.GUEColumn
import Mathlib.Analysis.Matrix.Order

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The trace power controls the top eigenvalue's corresponding power. -/
theorem opNorm_pow_le_realTrace_pow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) (p : ℕ) :
    ‖P‖ ^ p ≤ (Matrix.trace (P ^ p)).re := by
  let eig := hP.isHermitian.eigenvalues
  let U := hP.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (fun i ↦ (eig i : ℂ))
  have hD : P = Unitary.conjStarAlgAut ℂ _ U D := hP.isHermitian.spectral_theorem
  have hNorm : ‖P‖ = ‖fun i ↦ (eig i : ℂ)‖ := by
    rw [hD, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  have hTrace : (Matrix.trace (P ^ p)).re = ∑ i, eig i ^ p := by
    rw [hD, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
    simp only [D, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum, Pi.pow_apply,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hNorm, hTrace]
  have heig (i : n) : 0 ≤ eig i := hP.eigenvalues_nonneg i
  have hmax : ∃ i, ∀ j, eig j ≤ eig i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ eig Finset.univ_nonempty
    exact ⟨i, fun j ↦ hi j (Finset.mem_univ _)⟩
  obtain ⟨i, hi⟩ := hmax
  have hSup : ‖fun j ↦ (eig j : ℂ)‖ ≤ eig i :=
    (pi_norm_le_iff_of_nonneg (heig i)).mpr fun j ↦ by
      simpa [Complex.norm_real, abs_of_nonneg (heig j)] using hi j
  calc
    _ ≤ eig i ^ p := pow_le_pow_left₀ (norm_nonneg _) hSup p
    _ ≤ _ := Finset.single_le_sum (fun j _ ↦ pow_nonneg (heig j) p) (Finset.mem_univ i)

end WignerDilation.OperatorProofs
