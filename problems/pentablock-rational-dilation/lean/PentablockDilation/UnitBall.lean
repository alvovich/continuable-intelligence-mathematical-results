import PentablockDilation.Statement

/-!
# The unit ball of `M₂(ℂ)`
-/

set_option autoImplicit false

open Set
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace

namespace PentablockDilation

/-- The columns of a contraction have norm at most one. -/
theorem col_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : ‖M‖ ≤ 1) (j : Fin 2) :
    ‖M 0 j‖ ^ 2 + ‖M 1 j‖ ^ 2 ≤ 1 := by
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm (PiLp.single 2 j (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  have h2 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M (PiLp.single 2 j (1 : ℂ))‖ ≤ 1 :=
    h.trans hM
  have h3 := pow_le_one₀ (n := 2) (norm_nonneg _) h2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h3
  simpa [Matrix.mulVec_single] using h3

/-- The rows of a contraction have norm at most one. -/
theorem row_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : ‖M‖ ≤ 1) (i : Fin 2) :
    ‖M i 0‖ ^ 2 + ‖M i 1‖ ^ 2 ≤ 1 := by
  have h := col_le (M := M.conjTranspose) (by rwa [Matrix.l2_opNorm_conjTranspose]) i
  simpa [Matrix.conjTranspose_apply] using h

/-- A matrix with `Mᴴ M = 1` is a contraction. -/
theorem norm_le_one_of_unitary {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.conjTranspose * M = 1) :
    ‖M‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self M
  rw [h] at h1
  have : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := CStarRing.norm_one
  rw [this] at h1
  nlinarith [norm_nonneg M]

theorem inner_perp (y : EuclideanSpace ℂ (Fin 2)) :
    ⟪(!₂[-conj (y 1), conj (y 0)] : EuclideanSpace ℂ (Fin 2)), y⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

/-- A contraction which is not unitary is the centre of a disc in the closed unit ball. -/
theorem exists_disc {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : ‖M‖ ≤ 1) (hu : M.conjTranspose * M ≠ 1) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N ≠ 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖M + z • N‖ ≤ 1 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let Φ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let A : E →L[ℂ] E := Φ M
  have hA : ‖A‖ ≤ 1 := hM
  have hsym : ((ContinuousLinearMap.adjoint A * A : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    simp [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hfin : Module.finrank ℂ E = 2 := by simp [E]
  let b := hsym.eigenvectorBasis hfin
  let μ := hsym.eigenvalues hfin
  have hb : ∀ i, ContinuousLinearMap.adjoint A (A (b i)) = (μ i : ℂ) • b i := fun i =>
    hsym.apply_eigenvectorBasis hfin i
  have hin : ∀ i j, ⟪A (b i), A (b j)⟫_ℂ = (μ j : ℂ) * ⟪b i, b j⟫_ℂ := fun i j => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hb, inner_smul_right]
  have hne : ∃ k, ‖A (b k)‖ < 1 := by
    by_contra hcon
    push Not at hcon
    have hμ : ∀ k, μ k = 1 := fun k => by
      have h1 : ‖A (b k)‖ = 1 := le_antisymm
        ((A.le_opNorm _).trans (by rw [b.norm_eq_one, mul_one]; exact hA)) (hcon k)
      have h2 := hin k k
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h1, b.norm_eq_one] at h2
      simpa using h2.symm
    apply hu
    have h3 : ContinuousLinearMap.adjoint A * A = 1 := by
      ext1 x
      have : ((ContinuousLinearMap.adjoint A * A : E →L[ℂ] E) : E →ₗ[ℂ] E) = LinearMap.id := by
        refine b.toBasis.ext fun i => ?_
        simp [hb, hμ]
      exact congrArg (fun F : E →ₗ[ℂ] E => F x) this
    apply Φ.injective
    have hs : Φ M.conjTranspose = ContinuousLinearMap.adjoint A := map_star Φ M
    calc Φ (M.conjTranspose * M) = Φ M.conjTranspose * Φ M := map_mul Φ _ _
      _ = 1 := by rw [hs]; exact h3
      _ = Φ 1 := (map_one Φ).symm
  obtain ⟨k, hk⟩ := hne
  let k' : Fin 2 := 1 - k
  have hkk : k ≠ k' := by fin_cases k <;> simp [k']
  -- a nonzero vector orthogonal to `A (b k')`
  obtain ⟨u, hu1, hu2⟩ : ∃ u : E, ‖u‖ = 1 ∧ ⟪u, A (b k')⟫_ℂ = 0 := by
    let y := A (b k')
    have : ∃ u : E, u ≠ 0 ∧ ⟪u, y⟫_ℂ = 0 := by
      by_cases hy : y = 0
      · exact ⟨b k, fun h => by simpa [h] using b.norm_eq_one k, by rw [hy, inner_zero_right]⟩
      · refine ⟨!₂[-conj (y 1), conj (y 0)], fun h => hy ?_, ?_⟩
        · have h0 := congrArg (fun v : E => v 0) h
          have h1 := congrArg (fun v : E => v 1) h
          ext i
          fin_cases i
          · simpa using h1
          · simpa using h0
        · exact inner_perp y
    obtain ⟨u, h0, h1⟩ := this
    refine ⟨(‖u‖⁻¹ : ℂ) • u, ?_, by rw [inner_smul_left, h1, mul_zero]⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  let ε : ℝ := 1 - ‖A (b k)‖
  have hε : 0 < ε := sub_pos.2 hk
  let R : E →L[ℂ] E := (ε : ℂ) • (innerSL ℂ (b k)).smulRight u
  have hR : ∀ x, R x = (ε : ℂ) • (⟪b k, x⟫_ℂ • u) := fun x => by
    simp [R]
  refine ⟨Φ.symm R, fun h => ?_, fun z hz => ?_⟩
  · have h0 : R = 0 := by simpa using congrArg Φ h
    have h1 := hR (b k)
    rw [h0, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at h1
    have h2 := congrArg norm h1
    simp only [zero_apply, norm_zero, norm_smul, hu1, Complex.norm_real, Real.norm_eq_abs] at h2
    simp only [norm_pow, Complex.coe_algebraMap, Complex.norm_real, norm_one, one_pow,
      mul_one] at h2
    exact hε.ne' (abs_eq_zero.1 h2.symm)
  · rw [Matrix.cstar_norm_def]
    change ‖Φ (M + z • Φ.symm R)‖ ≤ 1
    rw [map_add, map_smul, StarAlgEquiv.apply_symm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    let α := ⟪b k, x⟫_ℂ
    let β := ⟪b k', x⟫_ℂ
    have hx : x = α • b k + β • b k' := by
      have := b.sum_repr' x
      rw [Fin.sum_univ_two] at this
      fin_cases k
      · exact this.symm
      · rw [add_comm]; exact this.symm
    have hnx : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      have := b.sum_sq_norm_inner_right x
      rw [Fin.sum_univ_two] at this
      fin_cases k
      · exact this.symm
      · rw [add_comm]; exact this.symm
    have hv : (A + z • R) x = α • (A (b k) + (z * ε) • u) + β • A (b k') := by
      have : A x = α • A (b k) + β • A (b k') := by
        conv_lhs => rw [hx]
        simp
      simp only [add_apply, smul_apply, hR, this]
      module
    have horth : ⟪α • (A (b k) + (z * ε) • u), β • A (b k')⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_smul_left, hu2, hin,
        b.inner_eq_zero hkk]
      simp
    have h1 : ‖A (b k) + (z * ε) • u‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hu1, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have : ‖z‖ * ε ≤ ε := mul_le_of_le_one_left hε.le hz
      simp only [ε] at this ⊢
      linarith
    have h2 : ‖A (b k')‖ ≤ 1 := (A.le_opNorm _).trans (by rw [b.norm_eq_one, mul_one]; exact hA)
    have h3 : ‖(A + z • R) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hp := norm_add_sq (𝕜 := ℂ) (α • (A (b k) + (z * ε) • u)) (β • A (b k'))
      rw [horth] at hp
      rw [hv, hp, hnx, norm_smul, norm_smul, mul_pow, mul_pow, map_zero, mul_zero, add_zero]
      have e1 : ‖A (b k) + (z * ε) • u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      have e2 : ‖A (b k')‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
      nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

end PentablockDilation
