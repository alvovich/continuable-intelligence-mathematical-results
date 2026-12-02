import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Isoholonomic.Frames.IsoholonomicSpectrum

/-! # Joint unitary diagonalization at an isoholonomic endpoint -/

namespace Isoholonomic.JointDiagonal

open Matrix Module NormedSpace
open Isoholonomic.Frames.IsoholonomicSpectrum
open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem commute_toEuclideanLin {A B : Matrix ι ι ℂ} (h : Commute A B) :
    Commute A.toEuclideanLin B.toEuclideanLin := by
  change A.toEuclideanLin * B.toEuclideanLin = B.toEuclideanLin * A.toEuclideanLin
  ext v i
  simp only [Module.End.mul_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, h.eq]

omit [DecidableEq ι] in
private theorem eigenvalue_of_orthonormalBasis (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    {T : Module.End ℂ (EuclideanSpace ℂ ι)} {g : ι → ℂ}
    (hg : ∀ j, T (b j) = g j • b j) (j : ι) : T.HasEigenvalue (g j) := by
  have hj : b j ≠ 0 := by
    intro he
    simpa [he] using b.norm_eq_one j
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hg j), hj⟩)

private theorem changeBasis_mul_diagonal (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (A : Matrix ι ι ℂ) (g : ι → ℂ)
    (hg : ∀ j, A.toEuclideanLin (b j) = g j • b j) :
    A * (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b =
      (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b * diagonal g := by
  have hv : ∀ i j, (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b i j = (b j).ofLp i := by
    intro i j
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  ext i j
  rw [Matrix.mul_diagonal, hv, mul_comm]
  have hij := congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp i) (hg j)
  simpa only [Matrix.mul_apply, hv, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hij

/-- Commuting Hermitian matrices have a common unitary basis with real diagonal entries. -/
theorem hermitian_joint_diagonal (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ (U : Matrix ι ι ℂ) (x y : ι → ℝ), U ∈ unitary (Matrix ι ι ℂ) ∧
      A = U * diagonal (fun i => (x i : ℂ)) * Uᴴ ∧
      B = U * diagonal (fun i => (y i : ℂ)) * Uᴴ := by
  classical
  let T := A.toEuclideanLin
  let S := B.toEuclideanLin
  let V (c : ℂ × ℂ) := Module.End.eigenspace T c.2 ⊓ Module.End.eigenspace S c.1
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hV : DirectSum.IsInternal V := hT.directSum_isInternal_of_commute hS
    (commute_toEuclideanLin hAB)
  have hVo : OrthogonalFamily ℂ (fun c => V c) (fun c => (V c).subtypeₗᵢ) :=
    hT.orthogonalFamily_eigenspace_inf_eigenspace hS
  let K := {c // V c ≠ ⊥}
  let : Fintype K := hVo.independent.fintypeNeBotOfFiniteDimensional
  let W (c : K) := V c.val
  have hWo : OrthogonalFamily ℂ (fun c => W c) (fun c => (W c).subtypeₗᵢ) :=
    hVo.comp Subtype.val_injective
  have hW : DirectSum.IsInternal W := by
    rw [hWo.isInternal_iff]
    change (⨆ c : K, V c.val)ᗮ = ⊥
    rw [iSup_ne_bot_subtype]
    exact hVo.isInternal_iff.mp hV
  let basis (c : K) := stdOrthonormalBasis ℂ (W c)
  let raw := hW.collectedOrthonormalBasis hWo basis
  let standard := EuclideanSpace.basisFun ι ℂ
  let e := raw.toBasis.indexEquiv standard.toBasis
  let b := raw.reindex e
  let k (i : ι) : ℂ × ℂ := (e.symm i).1.val
  have hk (i : ι) : b i ∈ V (k i) := by
    rw [OrthonormalBasis.reindex_apply]
    exact hW.collectedOrthonormalBasis_mem hWo basis (e.symm i)
  have ht (i : ι) : T (b i) = (k i).2 • b i := Module.End.mem_eigenspace_iff.mp (hk i).1
  have hs (i : ι) : S (b i) = (k i).1 • b i := Module.End.mem_eigenspace_iff.mp (hk i).2
  have htreal (i : ι) : ↑(k i).2.re = (k i).2 :=
    Complex.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self (eigenvalue_of_orthonormalBasis b ht i))
  have hsreal (i : ι) : ↑(k i).1.re = (k i).1 :=
    Complex.conj_eq_iff_re.mp (hS.conj_eigenvalue_eq_self (eigenvalue_of_orthonormalBasis b hs i))
  let U := standard.toBasis.toMatrix b
  have hU : U ∈ unitary (Matrix ι ι ℂ) := standard.toMatrix_orthonormalBasis_mem_unitary b
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hdiag {C : Matrix ι ι ℂ} {g : ι → ℂ}
      (hg : ∀ j, C.toEuclideanLin (b j) = g j • b j) :
      C = U * diagonal g * Uᴴ := by
    rw [← changeBasis_mul_diagonal b C g hg, mul_assoc, hUU, mul_one]
  refine ⟨U, fun i => (k i).2.re, fun i => (k i).1.re, hU, hdiag ?_, hdiag ?_⟩
  · intro i
    rw [htreal]
    exact ht i
  · intro i
    rw [hsreal]
    exact hs i


/-- Evaluate the exponential of a scalar multiple of a unitarily diagonalized matrix. -/
theorem exp_smul_unitary_diagonal (U : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (g : ι → ℂ) (z : ℂ) :
    exp (z • (U * diagonal g * Uᴴ)) =
      U * diagonal (fun i => Complex.exp (z * g i)) * Uᴴ := by
  let V : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, Unitary.mul_star_self_of_mem hU,
    Unitary.star_mul_self_of_mem hU⟩
  have hscale : z • (U * diagonal g * Uᴴ) = U * (z • diagonal g) * Uᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hscale]
  change exp ((V : Matrix ι ι ℂ) * (z • diagonal g) * ((V⁻¹ : (Matrix ι ι ℂ)ˣ) :
    Matrix ι ι ℂ)) = _
  rw [Matrix.exp_units_conj, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  have he : exp (z • g) = fun i => Complex.exp (z * g i) := by
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rfl
  rw [he]
  rfl

/-- A commuting Hermitian matrix and unitary gate have a common unitary diagonalization.
The gate phases belong to the same principal interval used by the isoholonomic cost. -/
theorem hermitian_unitary_joint_diagonal (A Γ : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hΓ : Γ ∈ unitary (Matrix ι ι ℂ)) (hAΓ : Commute A Γ) :
    ∃ (U : Matrix ι ι ℂ) (x q : ι → ℝ), U ∈ unitary (Matrix ι ι ℂ) ∧
      (∀ i, 0 ≤ q i ∧ q i < 1) ∧
      A = U * diagonal (fun i => (x i : ℂ)) * Uᴴ ∧
      Γ = U * diagonal (fun i => Complex.exp (-(2 * Real.pi * Complex.I) * (q i : ℂ))) * Uᴴ := by
  have hstar : Commute (star Γ) A :=
    hAΓ.symm.units_inv_left (u := Unitary.toUnits (⟨Γ, hΓ⟩ : unitary (Matrix ι ι ℂ)))
  have hcomm : Commute A (spectralLog Γ) := (hAΓ.symm.cfc hstar spectralAngle).symm
  obtain ⟨U, x, q, hU, hAU, hPU⟩ := hermitian_joint_diagonal A (spectralLog Γ) hA
    (spectralLog_isHermitian Γ) hcomm
  have hPc : spectralLog Γ = Unitary.conjStarAlgAut ℂ _ ⟨U, hU⟩
      (diagonal fun i => (q i : ℂ)) := by
    rw [hPU, Unitary.conjStarAlgAut_apply]
    rfl
  have hq (i : ι) : 0 ≤ q i ∧ q i < 1 := by
    have hmem : (q i : ℂ) ∈ spectrum ℂ (spectralLog Γ) := by
      rw [hPc]
      let f := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) ⟨U, hU⟩).toAlgEquiv
      change (q i : ℂ) ∈ spectrum ℂ (f (diagonal fun i => (q i : ℂ)))
      rw [AlgEquiv.spectrum_eq, spectrum_diagonal]
      exact ⟨i, rfl⟩
    obtain ⟨r, hr0, hr1, hr⟩ := spectrum_spectralLog Γ hΓ _ hmem
    have hre : q i = r := by exact_mod_cast hr
    exact hre ▸ ⟨hr0, hr1⟩
  refine ⟨U, x, q, hU, hq, hAU, ?_⟩
  rw [← (spectralLog_isUnitLog Γ hΓ).2.2, hPU, exp_smul_unitary_diagonal U hU]

#print axioms hermitian_joint_diagonal
#print axioms hermitian_unitary_joint_diagonal

end Isoholonomic.JointDiagonal
