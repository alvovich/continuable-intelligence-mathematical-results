import WignerDilation.OperatorProofs.GUEUnitaryInvariance
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

variable {n : ℕ}

private theorem norm_hermitian_le_of_rowSum {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ i, ‖A i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ r) :
    ‖A‖ ≤ r := by
  have hN : ‖A‖ = ‖(fun i ↦ (hA.eigenvalues i : ℂ))‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hN, pi_norm_le_iff_of_nonneg hr]
  intro i
  have hmem : (hA.eigenvalues i : ℂ) ∈ spectrum ℂ A :=
    spectrum.algebraMap_mem ℂ (hA.eigenvalues_mem_spectrum_real i)
  have hμ : Module.End.HasEigenvalue A.toLin' (hA.eigenvalues i : ℂ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hmem
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball hμ
  rw [mem_closedBall_iff_norm] at hj
  calc
    _ = ‖((hA.eigenvalues i : ℂ) - A j j) + A j j‖ := by rw [sub_add_cancel]
    _ ≤ ‖(hA.eigenvalues i : ℂ) - A j j‖ + ‖A j j‖ := norm_add_le _ _
    _ ≤ _ := by linarith [hrow j]

/-- The true Hilbert operator norm of a Hermitian tridiagonal matrix is at most
its largest diagonal modulus plus twice its largest off-diagonal modulus. -/
theorem norm_hermitian_tridiagonal_le {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdiag : ∀ i, ‖A i i‖ ≤ a)
    (hoff : ∀ i j, i ≠ j → ‖A i j‖ ≤ b)
    (hzero : ∀ i j, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → A i j = 0) :
    ‖A‖ ≤ a + 2 * b := by
  apply norm_hermitian_le_of_rowSum hA (by positivity)
  intro i
  let s := (Finset.univ.erase i).filter fun j : Fin n ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
  have hS : Finset.card s ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
      (t := {i.val + 1, i.val - 1}) ?_ (fun _ _ _ _ h ↦ Fin.ext h)).trans
      Finset.card_le_two
    intro j hj
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    have hh := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    rcases hh with h | h
    · exact Or.inl h.symm
    · right
      change j.val = i.val - 1
      omega
  have hStay : (∑ j ∈ s, ‖A i j‖) = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
    refine Finset.sum_filter_of_ne fun j hj hnj ↦ ?_
    by_contra hh
    push Not at hh
    exact hnj (by rw [hzero i j (Finset.ne_of_mem_erase hj).symm hh.1 hh.2, norm_zero])
  have hB : ∑ j ∈ s, ‖A i j‖ ≤ 2 * b := by
    calc
      _ ≤ ∑ _j ∈ s, b := Finset.sum_le_sum fun j hj ↦
        hoff i j (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1).symm
      _ = (Finset.card s : ℝ) * b := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hb
  linarith [hdiag i, hStay]

end WignerDilation.OperatorProofs
