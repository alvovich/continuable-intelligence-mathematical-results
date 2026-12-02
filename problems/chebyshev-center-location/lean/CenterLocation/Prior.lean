import CenterLocation.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The oblique prior differs from the distance prior

The note takes `V = ker P` and keeps the prior `‖P f‖ ≤ ε`. For an oblique projection `P`
this is a different prior from `dist(f, V) ≤ ε`. The general statement is proved in a real
Hilbert space: if the two priors coincide for one `ε > 0`, then `P` is self-adjoint. The model
projection of the counterexample is then treated directly, with the witness `ε e₁`.
-/

open Metric
open scoped InnerProductSpace

namespace CenterLocation

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a projection maps every vector of `(ker P)ᗮ` of norm at most `ε` to a vector of norm at
most `ε`, then it fixes `(ker P)ᗮ` pointwise. -/
theorem fixes_orthogonal_of_prior_bound (P : E →L[ℝ] E) (hP : P.comp P = P) {ε : ℝ}
    (hε : 0 < ε) (hb : ∀ g ∈ P.kerᗮ, ‖g‖ ≤ ε → ‖P g‖ ≤ ε) :
    ∀ g ∈ P.kerᗮ, P g = g := by
  intro g hg
  have hPP : P (P g) = P g := by
    simpa using congrArg (fun T : E →L[ℝ] E => T g) hP
  set v := P g - g with hv
  have hvker : v ∈ P.ker := by
    change P (P g - g) = 0
    rw [map_sub, hPP, sub_self]
  have horth : ⟪g, v⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hvker hg
  have hPg : P g = g + v := by rw [hv]; abel
  have hpyth : ‖P g‖ * ‖P g‖ = ‖g‖ * ‖g‖ + ‖v‖ * ‖v‖ := by
    rw [hPg]; exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hle : ‖P g‖ ≤ ‖g‖ := by
    rcases eq_or_ne g 0 with h0 | h0
    · simp [h0]
    · have hn : 0 < ‖g‖ := norm_pos_iff.mpr h0
      set c : ℝ := ε / ‖g‖ with hc
      have hcpos : 0 < c := div_pos hε hn
      have hcg : ‖c • g‖ = ε := by
        rw [norm_smul, Real.norm_of_nonneg hcpos.le, hc, div_mul_cancel₀ _ hn.ne']
      have h1 := hb (c • g) (Submodule.smul_mem _ c hg) hcg.le
      rw [map_smul, norm_smul, Real.norm_of_nonneg hcpos.le] at h1
      have h2 : c * ‖P g‖ ≤ c * ‖g‖ := by
        calc c * ‖P g‖ ≤ ε := h1
          _ = c * ‖g‖ := by rw [hc, div_mul_cancel₀ _ hn.ne']
      exact le_of_mul_le_mul_left h2 hcpos
  have hv0 : ‖v‖ * ‖v‖ ≤ 0 := by
    nlinarith [norm_nonneg (P g), norm_nonneg g]
  have : v = 0 := by
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp this
  rw [hPg, this, add_zero]

variable [CompleteSpace E]

/-- If the priors `‖P f‖ ≤ ε` and `dist(f, ker P) ≤ ε` coincide for one `ε > 0`, then the
projection `P` is self-adjoint. -/
theorem adjoint_eq_of_priors_eq (P : E →L[ℝ] E) (hP : P.comp P = P) {ε : ℝ} (hε : 0 < ε)
    (h : {f : E | ‖P f‖ ≤ ε} = {f : E | infDist f (P.ker : Set E) ≤ ε}) :
    ContinuousLinearMap.adjoint P = P := by
  have hb : ∀ g ∈ P.kerᗮ, ‖g‖ ≤ ε → ‖P g‖ ≤ ε := by
    intro g _ hg
    have hd : infDist g (P.ker : Set E) ≤ ε := by
      calc infDist g (P.ker : Set E) ≤ dist g 0 :=
            infDist_le_dist_of_mem (Submodule.zero_mem _)
        _ = ‖g‖ := dist_zero_right g
        _ ≤ ε := hg
    have hmem : g ∈ {f : E | infDist f (P.ker : Set E) ≤ ε} := hd
    rw [← h] at hmem
    exact hmem
  have hfix := fixes_orthogonal_of_prior_bound P hP hε hb
  have : CompleteSpace P.ker := (ContinuousLinearMap.isClosed_ker P).completeSpace_coe
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := P.ker) x
  obtain ⟨a', ha', b', hb'', rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := P.ker) y
  have hPa : P a = 0 := ha
  have hPa' : P a' = 0 := ha'
  rw [map_add, map_add, hPa, hPa', hfix b hb', hfix b' hb'', zero_add, zero_add,
    inner_add_right, inner_add_left, Submodule.inner_left_of_mem_orthogonal ha' hb',
    Submodule.inner_right_of_mem_orthogonal ha hb'', zero_add]

/-- For an oblique projection `P` (one that is not self-adjoint), the prior `‖P f‖ ≤ ε` is a
different prior from `dist(f, ker P) ≤ ε`, for every `ε > 0`. -/
theorem prior_ne_distancePrior (P : E →L[ℝ] E) (hP : P.comp P = P)
    (hobl : ContinuousLinearMap.adjoint P ≠ P) {ε : ℝ} (hε : 0 < ε) :
    {f : E | ‖P f‖ ≤ ε} ≠ {f : E | infDist f (P.ker : Set E) ≤ ε} :=
  fun h => hobl (adjoint_eq_of_priors_eq P hP hε h)

end General

/-- For the model projection of the counterexample, the point `ε e₁` lies at distance at most
`ε` from `V = ker P` while `‖P (ε e₁)‖ = √2 ε > ε`; so the two priors differ for every
`ε > 0`. -/
theorem modelPrior_ne_distancePrior {ε : ℝ} (hε : 0 < ε) :
    {f : State | ‖modelProjection f‖ ≤ ε} ≠
      {f : State | infDist f (modelProjection.ker : Set State) ≤ ε} := by
  intro h
  let f : State := WithLp.toLp 2 ![ε, 0, 0]
  have hPf : modelProjection f = WithLp.toLp 2 ![ε, 0, ε] := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;>
      simp [f, modelProjection, Matrix.toLpLin_apply]
  have hfn : ‖f‖ ^ 2 = ε ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [f, Fin.sum_univ_succ]
  have hPfn : ‖modelProjection f‖ ^ 2 = 2 * ε ^ 2 := by
    rw [hPf, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  have hd : infDist f (modelProjection.ker : Set State) ≤ ε := by
    calc infDist f (modelProjection.ker : Set State) ≤ dist f 0 :=
          infDist_le_dist_of_mem (Submodule.zero_mem _)
      _ = ‖f‖ := dist_zero_right f
      _ = ε := (sq_eq_sq₀ (norm_nonneg _) hε.le).mp hfn
  have hmem : f ∈ {f : State | infDist f (modelProjection.ker : Set State) ≤ ε} := hd
  rw [← h] at hmem
  have hle : ‖modelProjection f‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmem 2
  nlinarith [sq_pos_of_pos hε]

end CenterLocation
