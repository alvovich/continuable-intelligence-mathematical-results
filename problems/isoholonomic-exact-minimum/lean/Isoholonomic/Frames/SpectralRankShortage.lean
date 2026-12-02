import Isoholonomic.LinearAlgebra.SpectralApproximation

/-! # Spectral-norm rank shortage for self-adjoint operators -/

namespace Isoholonomic.Frames.SpectralRankShortage

open scoped BigOperators

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

omit [FiniteDimensional 𝕜 E] in
/-- A finite orthonormal combination has the ordinary sum of squared coefficient norms. -/
theorem orthonormal_combination_sq {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : Orthonormal 𝕜 v) (c : ι → 𝕜) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have hh := congrArg RCLike.re (hv.inner_sum c c Finset.univ)
  simpa only [RCLike.conj_mul, map_sum, RCLike.re_ofReal_pow,
    inner_self_eq_norm_sq_to_K] using hh

omit [FiniteDimensional 𝕜 E] in
/-- A span of eigenvectors above a positive level has that level as a lower norm bound. -/
theorem eigen_combination_lower {ι : Type*} [Fintype ι] (D : E →ₗ[𝕜] E)
    (v : ι → E) (hv : Orthonormal 𝕜 v) (lam : ι → ℝ)
    (he : ∀ i, D (v i) = (lam i : 𝕜) • v i) (r : ℝ) (hr : 0 ≤ r)
    (hlam : ∀ i, r ≤ lam i) (c : ι → 𝕜) :
    r * ‖∑ i, c i • v i‖ ≤ ‖D (∑ i, c i • v i)‖ := by
  have hd : D (∑ i, c i • v i) = ∑ i, (c i * (lam i : 𝕜)) • v i := by
    simp only [map_sum, map_smul, he, smul_smul]
  have hs : r ^ 2 * (∑ i, ‖c i‖ ^ 2) ≤
      ∑ i, ‖c i * (lam i : 𝕜)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
    have hh : r ^ 2 ≤ lam i ^ 2 := by nlinarith [hlam i]
    nlinarith [sq_nonneg ‖c i‖]
  rw [← orthonormal_combination_sq v hv c, ← orthonormal_combination_sq v hv
    (fun i => c i * (lam i : 𝕜)), ← hd] at hs
  nlinarith [norm_nonneg (D (∑ i, c i • v i)), norm_nonneg (∑ i, c i • v i)]

/-- A rank-k map stays at spectral-norm distance at least the next ordered eigenvalue.
Self-adjointness suffices; positivity of the target or approximant is unnecessary. -/
theorem eigenvalue_le_norm_error (D T : E →ₗ[𝕜] E) (hD : D.IsSymmetric) (k : ℕ)
    (hk : k < Module.finrank 𝕜 E) (hT : Module.finrank 𝕜 T.range ≤ k) :
    hD.eigenvalues rfl ⟨k, hk⟩ ≤ ‖(D - T).toContinuousLinearMap‖ := by
  by_contra h
  have hlt : ‖(D - T).toContinuousLinearMap‖ < hD.eigenvalues rfl ⟨k, hk⟩ :=
    lt_of_not_ge h
  let j : Fin (k + 1) → Fin (Module.finrank 𝕜 E) := Fin.castLE (by omega)
  let v : Fin (k + 1) → E := (hD.eigenvectorBasis rfl) ∘ j
  let lam : Fin (k + 1) → ℝ := fun i => hD.eigenvalues rfl (j i)
  have hv : Orthonormal 𝕜 v := (hD.eigenvectorBasis rfl).orthonormal.comp j
    (Fin.castLE_injective _)
  have he (i : Fin (k + 1)) : D (v i) = (lam i : 𝕜) • v i := hD.apply_eigenvectorBasis rfl _
  have hl (i : Fin (k + 1)) : hD.eigenvalues rfl ⟨k, hk⟩ ≤ lam i :=
    hD.eigenvalues_antitone rfl (show j i ≤ ⟨k, hk⟩ from by
      change i.val ≤ k
      omega)
  let L := Fintype.linearCombination 𝕜 v
  have hi : Function.Injective (T.comp L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have ht : T (L c) = 0 := hc
    have hh := eigen_combination_lower D v hv lam he (hD.eigenvalues rfl ⟨k, hk⟩)
      ((norm_nonneg _).trans hlt.le) hl c
    have hb := (D - T).toContinuousLinearMap.le_opNorm (L c)
    change ‖D (L c) - T (L c)‖ ≤ _ at hb
    rw [ht, sub_zero] at hb
    have hz : L c = 0 := by
      apply norm_eq_zero.mp
      change _ * ‖L c‖ ≤ ‖D (L c)‖ at hh
      nlinarith [norm_nonneg (L c)]
    exact hv.linearIndependent.fintypeLinearCombination_injective (hz.trans (map_zero L).symm)
  have hd := (Submodule.finrank_mono (LinearMap.range_comp_le_range L T)).trans hT
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hd
  omega

/-- The same ordered eigenvalue bound with any explicit dimension identification. -/
theorem eigenvalue_le_norm_error_of_dim (D T : E →ₗ[𝕜] E) (hD : D.IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (k : ℕ) (hk : k < n)
    (hT : Module.finrank 𝕜 T.range ≤ k) :
    hD.eigenvalues hn ⟨k, hk⟩ ≤ ‖(D - T).toContinuousLinearMap‖ := by
  subst n
  exact eigenvalue_le_norm_error D T hD k hk hT

end

end Isoholonomic.Frames.SpectralRankShortage
