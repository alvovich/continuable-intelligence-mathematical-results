import PentablockDilation.Sanity

/-!
# A necessary condition for a dilation

Every triple with a dilation to a commuting normal triple with joint spectrum in the closed
pentablock satisfies `A A* + S S* / 4 ≤ 1`.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace

namespace PentablockDilation

universe u v w

/-- On the closed pentablock `|a|² + |s|² / 4 ≤ 1`, so a normal triple with joint spectrum there
satisfies the same inequality for vectors. -/
theorem normal_bound {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {N : Fin 3 → (L →L[ℂ] L)} (hN : IsNormalTupleIn (closure pentablock) N) (y : L) :
    ‖star (N 0) y‖ ^ 2 + ‖star (N 1) y‖ ^ 2 / 4 ≤ ‖y‖ ^ 2 := by
  obtain ⟨hc, hn, hs⟩ := hN
  let _ : CommCStarAlgebra (starAlg N) := commStarAlg hc hn
  let x : starAlg N := gen N 0 * star (gen N 0) + (4⁻¹ : ℂ) • (gen N 1 * star (gen N 1))
  have hx : ‖x‖ ≤ 1 := by
    rw [← (gelfandTransform_isometry (starAlg N)).norm_map_of_map_zero (map_zero _) x,
      ContinuousMap.norm_le _ zero_le_one]
    intro φ
    change ‖φ x‖ ≤ 1
    let ψ : starAlg N →⋆ₐ[ℂ] ℂ :=
      { WeakDual.CharacterSpace.toAlgHom φ with map_star' := fun a => map_star φ a }
    have hb := (bounds_of_mem (hs (mem_jointSpectrum_of_character ψ))).1
    have h1 : φ x = ((‖ψ (gen N 0)‖ ^ 2 + ‖ψ (gen N 1)‖ ^ 2 / 4 : ℝ) : ℂ) := by
      change ψ x = _
      simp only [x, map_add, map_mul, map_smul, map_star, smul_eq_mul]
      have hm : ∀ c : ℂ, c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := fun c => by
        push_cast; exact Complex.mul_conj' c
      rw [hm, hm]
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hb
  have hX : ‖(x : L →L[ℂ] L)‖ ≤ 1 := hx
  have hxv : (x : L →L[ℂ] L) = N 0 * star (N 0) + (4⁻¹ : ℂ) • (N 1 * star (N 1)) := rfl
  have hin : ∀ i, ⟪y, (N i * star (N i)) y⟫_ℂ = ((‖star (N i) y‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ⟪y, (x : L →L[ℂ] L) y⟫_ℂ =
      ((‖star (N 0) y‖ ^ 2 + ‖star (N 1) y‖ ^ 2 / 4 : ℝ) : ℂ) := by
    rw [hxv, add_apply, smul_apply, inner_add_right,
      inner_smul_right, hin, hin]
    push_cast
    ring
  have h3 := norm_inner_le_norm (𝕜 := ℂ) y ((x : L →L[ℂ] L) y)
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  have h4 : ‖(x : L →L[ℂ] L) y‖ ≤ ‖y‖ :=
    ((x : L →L[ℂ] L).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hX)
  nlinarith [norm_nonneg y]

theorem monomialAt_single {d : ℕ} {A : Type u} [Ring A] [Algebra ℂ A] (R : Fin d → A) (i : Fin d) :
    monomialAt R (Finsupp.single i 1 : Fin d →₀ ℕ) = R i := by
  rw [← polyEval_X R i, MvPolynomial.X, polyEval_monomial, one_smul]

/-- Necessary condition for a dilation: `A A* + S S* / 4 ≤ 1`. The monomials of degree one give
`A* = P N₀* |`, and compression does not increase norms. -/
theorem HasDilationIn.bound {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : Fin 3 → (H →L[ℂ] H)}
    (h : HasDilationIn.{u, v, w} (closure pentablock) T) (x : H) :
    ‖star (T 0) x‖ ^ 2 + ‖star (T 1) x‖ ^ 2 / 4 ≤ ‖x‖ ^ 2 := by
  obtain ⟨L, i1, i2, i3, j, N, hN, hd⟩ := h.normal
  have hT : ∀ i, T i = (ContinuousLinearMap.adjoint j.toContinuousLinearMap) ∘L N i ∘L
      j.toContinuousLinearMap := fun i => by
    have h1 := hd (Finsupp.single i 1 : Fin 3 →₀ ℕ)
    rwa [monomialAt_single, monomialAt_single] at h1
  have hle : ∀ i, ‖star (T i) x‖ ≤ ‖star (N i) (j x)‖ := fun i => by
    have h1 : star (T i) x =
        ContinuousLinearMap.adjoint j.toContinuousLinearMap (star (N i) (j x)) := by
      rw [hT i, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
      rfl
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact j.norm_toContinuousLinearMap_le
  have h1 := normal_bound hN (j x)
  rw [j.norm_map] at h1
  have e0 := pow_le_pow_left₀ (norm_nonneg _) (hle 0) 2
  have e1 := pow_le_pow_left₀ (norm_nonneg _) (hle 1) 2
  linarith

end PentablockDilation
