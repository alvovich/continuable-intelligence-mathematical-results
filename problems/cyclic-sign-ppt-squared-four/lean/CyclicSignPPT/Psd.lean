import Mathlib

/-! # Entries of positive semidefinite matrices -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexOrder

variable {n : Type*} {M : Matrix n n ℂ}

theorem psd_symm (h : M.PosSemidef) (x y : n) : M y x = star (M x y) :=
  (h.isHermitian.apply y x).symm

theorem psd_diag (h : M.PosSemidef) (x : n) : 0 ≤ (M x x).re ∧ M x x = ((M x x).re : ℂ) := by
  have h1 : 0 ≤ M x x := h.diag_nonneg
  obtain ⟨h2, h3⟩ := Complex.le_def.1 h1
  exact ⟨h2, Complex.ext rfl (by simpa using h3.symm)⟩

/-- A minor of order two. -/
theorem psd_minor (h : M.PosSemidef) (x y : n) : ‖M x y‖ ^ 2 ≤ (M x x).re * (M y y).re := by
  have h1 := (h.submatrix ![x, y]).det_nonneg
  rw [Matrix.det_fin_two] at h1
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [psd_symm h x y, Complex.star_def, Complex.mul_conj, (psd_diag h x).2, (psd_diag h y).2,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h1
  have h2 : 0 ≤ (M x x).re * (M y y).re - Complex.normSq (M x y) := by exact_mod_cast h1
  rw [← Complex.normSq_eq_norm_sq]
  linarith

end CyclicSignPPT
