import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Phase grouping at a normal endpoint

The normal endpoint relation forces the horizontal coupling to preserve phase sectors.
The statement separates this block algebra from any construction of normal extremals.
-/

namespace Isoholonomic.SpectralPhaseGrouping

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

section NormalEndpoint

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-- Block form of the endpoint relations for a Hermitian generator with zero bottom block.
The conclusion does not require the endpoint factors to be unitary. -/
theorem endpoint_blocks (A Γ : Matrix n n ℂ) (B : Matrix n d ℂ) (D : Matrix d d ℂ)
    (z : ℂ)
    (h : exp (z • fromBlocks A B Bᴴ 0) =
      fromBlocks (Γ * exp (z • A)) 0 0 D) :
    Commute A Γ ∧
      (Γ * exp (z • A)) * B = B * D ∧
      D * Bᴴ = Bᴴ * (Γ * exp (z • A)) := by
  let H := fromBlocks A B Bᴴ 0
  have hcomm : H * exp (z • H) = exp (z • H) * H :=
    ((Commute.refl H).smul_right z).exp_right.eq
  dsimp only [H] at hcomm
  rw [h, fromBlocks_multiply, fromBlocks_multiply] at hcomm
  obtain ⟨hA, hB, hBstar, _⟩ := fromBlocks_inj.mp hcomm
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hA hB hBstar
  have hAE : Commute A (exp (z • A)) :=
    ((Commute.refl A).smul_right z).exp_right
  have hinv : exp (z • A) * exp (-(z • A)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (z • A)).neg_right,
      add_neg_cancel, exp_zero]
  refine ⟨?_, hB.symm, hBstar.symm⟩
  change A * Γ = Γ * A
  have hcancel : (A * Γ) * exp (z • A) = (Γ * A) * exp (z • A) := by
    simpa only [mul_assoc, ← hAE.eq] using hA
  simpa only [mul_assoc, hinv, mul_one] using
    congrArg (fun M => M * exp (-(z • A))) hcancel

end NormalEndpoint

section Eigenspaces

variable {n d : Type*} [Fintype n] [Fintype d]

/-- An intertwining matrix sends each eigenspace of its source to the corresponding
eigenspace of its target, including the zero image. -/
theorem intertwiner_preserves_phase (T : Matrix n n ℂ) (B : Matrix n d ℂ)
    (D : Matrix d d ℂ) (h : T * B = B * D) (eigenvalue : ℂ) (v : d → ℂ)
    (hv : D *ᵥ v = eigenvalue • v) :
    T *ᵥ (B *ᵥ v) = eigenvalue • (B *ᵥ v) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hv, mulVec_smul]

variable [DecidableEq n] [DecidableEq d]

/-- In diagonal coordinates the off-block coupling vanishes between different phase labels. -/
theorem intertwiner_zero_of_phase_ne (a : n → ℂ) (b : d → ℂ) (B : Matrix n d ℂ)
    (h : diagonal a * B = B * diagonal b) (i : n) (j : d) (hne : a i ≠ b j) :
    B i j = 0 := by
  have hij := congrArg (fun M : Matrix n d ℂ => M i j) h
  simp only [diagonal_mul, mul_diagonal] at hij
  have hz : (a i - b j) * B i j = 0 := by
    linear_combination hij
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

end Eigenspaces

/-- The scalar phase map with period one. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * Real.pi * Complex.I))

/-- Equal phases differ by an integer. -/
theorem phase_eq_iff_exists_int (x y : ℝ) :
    phase x = phase y ↔ ∃ k : ℤ, x = y + (k : ℝ) := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← add_mul] at hk
    have hk' : (x : ℂ) = (y : ℂ) + (k : ℂ) := mul_right_cancel₀ hne hk
    exact_mod_cast hk'
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← add_mul]
    congr 1
    exact_mod_cast hk

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- A compression eigenvalue in sector `β` differs from `β+q` by an integer when its gate
eigenphase is `phase (-q)`. -/
theorem compression_eigenvalue_congruence (a q β : ℝ)
    (h : phase (-q) * phase a = phase β) :
    ∃ k : ℤ, a - β = (k : ℝ) + q := by
  rw [← phase_add] at h
  obtain ⟨k, hk⟩ := (phase_eq_iff_exists_int _ _).mp h
  exact ⟨k, by linarith⟩

section HermitianSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the matrix exponential is scalar on a Hermitian phase sector, every full eigenvalue
differs from the common phase representative by an integer. -/
theorem full_eigenvalue_congruence {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β : ℝ) (h : exp ((2 * Real.pi * Complex.I : ℂ) • H) = phase β • 1)
    (i : ι) : ∃ k : ℤ, hH.eigenvalues i - β = (k : ℝ) := by
  let u : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let v : Matrix ι ι ℂ := star u
  have huv : u * v = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hvu : v * u = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  let U : (Matrix ι ι ℂ)ˣ := ⟨u, v, huv, hvu⟩
  let c : ℂ := 2 * Real.pi * Complex.I
  let D := diagonal (fun j => (hH.eigenvalues j : ℂ))
  let E := diagonal (fun j => phase (hH.eigenvalues j))
  have hdiag : H = u * D * v := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hscale : c • H = u * (c • D) * v := by
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  have heD : exp (c • D) = E := by
    rw [show c • D = diagonal (c • fun j => (hH.eigenvalues j : ℂ)) from
      (Matrix.diagonal_smul _ _).symm, Matrix.exp_diagonal]
    congr 1
    funext j
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    change Complex.exp (c * (hH.eigenvalues j : ℂ)) =
      Complex.exp ((hH.eigenvalues j : ℂ) * c)
    rw [mul_comm]
  have hexp : exp (c • H) = u * E * v := by
    rw [hscale]
    change exp ((U : Matrix ι ι ℂ) * (c • D) * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * E * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)
    rw [Matrix.exp_units_conj, heD]
  have hE : E = phase β • (1 : Matrix ι ι ℂ) := by
    have h' : u * E * v = phase β • (1 : Matrix ι ι ℂ) := hexp.symm.trans h
    have hv' := congrArg (fun X : Matrix ι ι ℂ => v * X * u) h'
    change v * (u * E * v) * u = v * (phase β • (1 : Matrix ι ι ℂ)) * u at hv'
    rw [← mul_assoc v (u * E), ← mul_assoc v u E, hvu, one_mul,
      mul_assoc E v u, hvu, mul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, hvu] at hv'
    exact hv'
  have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) hE
  simp only [E, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
  obtain ⟨k, hk⟩ := (phase_eq_iff_exists_int _ _).mp hi
  exact ⟨k, by linarith⟩

end HermitianSpectrum

#print axioms endpoint_blocks
#print axioms intertwiner_preserves_phase
#print axioms intertwiner_zero_of_phase_ne
#print axioms phase_eq_iff_exists_int
#print axioms compression_eigenvalue_congruence
#print axioms full_eigenvalue_congruence

end Isoholonomic.SpectralPhaseGrouping
