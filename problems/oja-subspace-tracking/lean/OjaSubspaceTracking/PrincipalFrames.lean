import OjaSubspaceTracking.AlignedCompression
import Mathlib.Analysis.Matrix.PosDef

namespace OjaSubspaceTracking

open Matrix Set WithLp
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {r : Type*} [Fintype r] [DecidableEq r]

private theorem frameMatrix_gram (b : OrthonormalBasis r ℂ (EuclideanSpace ℂ r)) :
    let S : Matrix r r ℂ := fun i j ↦ b j i
    Sᴴ * S = 1 := by
  dsimp only
  ext i j
  change (∑ k, star (b i k) * b j k) = (1 : Matrix r r ℂ) i j
  have h := (orthonormal_iff_ite.mp b.orthonormal i j)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply] at h
  rw [Matrix.one_apply]
  calc
    _ = ∑ k, (b j k) * star (b i k) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = _ := h

private theorem matrix_inner_of_gram (C : Matrix r r ℂ) (x y : EuclideanSpace ℂ r) :
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) C x) (Matrix.toEuclideanCLM (𝕜 := ℂ) C y) =
      inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (Cᴴ * C) y) := by
  have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin C) x
    (Matrix.toEuclideanCLM (𝕜 := ℂ) C y)
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  have hp := congrArg (fun L : EuclideanSpace ℂ r →ₗ[ℂ] EuclideanSpace ℂ r ↦ L y)
    (Matrix.toLpLin_mul_same 2 Cᴴ C)
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (Cᴴ * C) y =
    Matrix.toEuclideanLin Cᴴ (Matrix.toEuclideanCLM (𝕜 := ℂ) C y) at hp
  rw [← hp] at h
  exact h.symm

/-- Square SVD with orthonormal frames at zero singular values. -/
theorem square_singular_frames (C : Matrix r r ℂ) (hn : ‖C‖ ≤ 1) :
    ∃ V S : Matrix r r ℂ, ∃ σ : r → ℝ,
      Vᴴ * V = 1 ∧ Sᴴ * S = 1 ∧ (∀ i, 0 ≤ σ i ∧ σ i ≤ 1) ∧
      C * V = S * diagonal (fun i ↦ (σ i : ℂ)) := by
  let h := (Matrix.posSemidef_conjTranspose_mul_self C)
  let v := h.isHermitian.eigenvectorBasis
  let eigen := h.isHermitian.eigenvalues
  let σ (i : r) := Real.sqrt (eigen i)
  have heigen (i : r) : 0 ≤ eigen i := h.eigenvalues_nonneg i
  have hEig (i : r) : Matrix.toEuclideanCLM (𝕜 := ℂ) (Cᴴ * C) (v i) = (eigen i : ℂ) • v i := by
    apply PiLp.ext
    intro j
    exact congrFun (h.isHermitian.mulVec_eigenvectorBasis i) j
  let w (i : r) := (σ i : ℂ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i)
  let J : Set r := {i | 0 < σ i}
  have hvw (i j : r) :
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i)) (Matrix.toEuclideanCLM (𝕜 := ℂ) C (v j)) =
        (eigen j : ℂ) * (if i = j then 1 else 0) := by
    rw [matrix_inner_of_gram, hEig, inner_smul_right, orthonormal_iff_ite.mp v.orthonormal]
  have hw : Orthonormal ℂ (J.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (σ i.val : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < σ i.val from i.property).ne'
    change inner ℂ ((σ i.val : ℂ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i.val))
      ((σ j.val : ℂ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℂ) C (v j.val)) = _
    rw [inner_smul_left, inner_smul_right, hvw]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, mul_one]
      change star ((σ i.val : ℂ)⁻¹) * ((σ i.val : ℂ)⁻¹ * (eigen i.val : ℂ)) = 1
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hσ : (σ i.val : ℂ) ^ 2 = (eigen i.val : ℂ) := by
        exact_mod_cast Real.sq_sqrt (heigen i.val)
      rw [← hσ]
      field_simp
    · have hij' : i.val ≠ j.val := fun hEq ↦ hij (Subtype.ext hEq)
      rw [if_neg hij, if_neg hij', mul_zero, mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace : Module.finrank ℂ (EuclideanSpace ℂ r) = Fintype.card r)
  have hCv (i : r) : Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i) = (σ i : ℂ) • b i := by
    by_cases hi : 0 < σ i
    · rw [hb i hi]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i) =
        (σ i : ℂ) • ((σ i : ℂ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i))
      have hi' : (σ i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      rw [smul_smul, mul_inv_cancel₀ hi', one_smul]
    · have hσ : σ i = 0 := le_antisymm (le_of_not_gt hi) (Real.sqrt_nonneg _)
      have heigenz : eigen i = 0 := by
        have he := Real.sq_sqrt (heigen i)
        change σ i ^ 2 = _ at he
        simpa only [hσ, zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.symm
      have hp := hvw i i
      rw [if_pos rfl, mul_one, heigenz, Complex.ofReal_zero] at hp
      rw [inner_self_eq_zero] at hp
      rw [hp, hσ, Complex.ofReal_zero, zero_smul]
  have hσN (i : r) : σ i ≤ 1 := by
    have he : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C (v i)‖ = σ i := by
      rw [hCv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), b.orthonormal.1 i, mul_one]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) C).le_opNorm (v i)
    rw [he, Matrix.l2_opNorm_toEuclideanCLM, v.orthonormal.1 i, mul_one] at hle
    exact hle.trans hn
  let V : Matrix r r ℂ := fun i j ↦ v j i
  let S : Matrix r r ℂ := fun i j ↦ b j i
  refine ⟨V, S, σ, frameMatrix_gram v, frameMatrix_gram b,
    fun i ↦ ⟨Real.sqrt_nonneg _, hσN i⟩, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have he := congrArg (fun z : EuclideanSpace ℂ r ↦ z i) (hCv j)
  change (∑ k, C i k * v j k) = (σ j : ℂ) * b j i at he
  exact he.trans (mul_comm _ _)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Principal bases exist for every pair of isometric column frames of the same width. -/
theorem exists_principal_frames (U Q : Matrix n r ℂ) (hU : Uᴴ * U = 1) (hQ : Qᴴ * Q = 1) :
    ∃ U₁ Q₁ : Matrix n r ℂ, ∃ σ : r → ℝ,
      U₁ᴴ * U₁ = 1 ∧ Q₁ᴴ * Q₁ = 1 ∧ U₁ * U₁ᴴ = U * Uᴴ ∧ Q₁ * Q₁ᴴ = Q * Qᴴ ∧
      (∀ i, 0 ≤ σ i ∧ σ i ≤ 1) ∧ Q₁ᴴ * U₁ = diagonal (fun i ↦ (σ i : ℂ)) := by
  classical
  have hC : ‖Qᴴ * U‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_one₀ (opNorm_le_one_of_stiefel Q hQ) (norm_nonneg _)
      (opNorm_le_one_of_stiefel U hU)
  obtain ⟨V, S, σ, hV, hS, hσ, h⟩ := square_singular_frames (Qᴴ * U) hC
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hS' : S * Sᴴ = 1 := mul_eq_one_comm.mp hS
  refine ⟨U * V, Q * S, σ, ?_, ?_, ?_, ?_, hσ, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, hV]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ,
      Matrix.one_mul, hS]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V,
      hV', Matrix.one_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S,
      hS', Matrix.one_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, h,
      ← Matrix.mul_assoc, hS, Matrix.one_mul]

/-- The compression estimate with principal frames constructed from the literal two planes. -/
theorem exists_aligned_compression_bound (A : Matrix n n ℂ) (U Q : Matrix n r ℂ)
    (hU : Uᴴ * U = 1) (hQ : Qᴴ * Q = 1) :
    ∃ U₁ Q₁ : Matrix n r ℂ, U₁ᴴ * U₁ = 1 ∧ Q₁ᴴ * Q₁ = 1 ∧
      U₁ * U₁ᴴ = U * Uᴴ ∧ Q₁ * Q₁ᴴ = Q * Qᴴ ∧
      ‖U₁ᴴ * A * U₁ - Q₁ᴴ * A * Q₁‖ ≤
        2 * Real.sqrt 2 * ‖A‖ * ‖(1 - Q * Qᴴ) * (U * Uᴴ)‖ := by
  obtain ⟨U₁, Q₁, σ, hU₁, hQ₁, hU', hQ', hσ, hcross⟩ := exists_principal_frames U Q hU hQ
  refine ⟨U₁, Q₁, hU₁, hQ₁, hU', hQ', ?_⟩
  simpa only [hU', hQ'] using aligned_compression_bound A U₁ Q₁ hU₁ hQ₁ σ hσ hcross

end

end OjaSubspaceTracking
