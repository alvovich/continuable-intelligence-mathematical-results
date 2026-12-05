import ChebyshevRegularization.Main

set_option autoImplicit false

/-!
# Exchange of the two maps and scaling of the observation
-/

namespace ChebyshevRegularization

open Metric

section

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The substitution `f = w - g` exchanges the two maps. -/
theorem feasible_exchange (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (w : H) (ε η : ℝ) (f : H) :
    f ∈ feasible P Λ (Λ w) ε η ↔ w - f ∈ feasible Λ P (P w) η ε := by
  simp only [feasible, Set.mem_ofPred_eq, map_sub, sub_sub_cancel]
  exact and_comm

/-- The same substitution exchanges the regularizers. -/
theorem regularizers_exchange (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (w c : H) :
    c ∈ regularizers P Λ (Λ w) ↔ w - c ∈ regularizers Λ P (P w) := by
  have key : ∀ τ f, objective Λ P (P w) (1 - τ) (w - f) = objective P Λ (Λ w) τ f := by
    intro τ f
    simp only [objective, map_sub, sub_sub_cancel]
    ring
  constructor
  · rintro ⟨τ, h0, h1, h⟩
    refine ⟨1 - τ, by linarith, by linarith, fun g => ?_⟩
    have := h (w - g)
    rw [← key, ← key, sub_sub_cancel] at this
    exact this
  · rintro ⟨τ, h0, h1, h⟩
    refine ⟨1 - τ, by linarith, by linarith, fun f => ?_⟩
    have := h (w - f)
    rw [← key, ← key, sub_sub_cancel]
    exact this

/-- The same substitution exchanges the Chebyshev centers. -/
theorem center_exchange (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (w c : H) (ε η : ℝ)
    (hc : IsChebyshevCenter (feasible P Λ (Λ w) ε η) c) :
    IsChebyshevCenter (feasible Λ P (P w) η ε) (w - c) := by
  obtain ⟨r, hsub, hmin⟩ := hc
  have hd : ∀ a b : H, dist (w - a) (w - b) = dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
  refine ⟨r, fun g hg => ?_, fun c' r' h => hmin (w - c') r' fun f hf => ?_⟩
  · have h := hsub ((feasible_exchange P Λ w ε η (w - g)).2 (by rwa [sub_sub_cancel]))
    rw [mem_closedBall, ← hd, sub_sub_cancel] at h
    exact h
  · have h' := h ((feasible_exchange P Λ w ε η f).1 hf)
    rw [mem_closedBall, ← hd, sub_sub_cancel] at h'
    exact h'

/-- A positive multiple of the observation map and of the datum gives the same feasible set. -/
theorem feasible_smul_observation (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (y : F) {t : ℝ} (ht : 0 < t)
    (ε η : ℝ) : feasible P (t • Λ) (t • y) ε (t * η) = feasible P Λ y ε η := by
  ext f
  refine and_congr Iff.rfl ?_
  rw [LinearMap.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
    mul_le_mul_iff_right₀ ht]

/-- A positive multiple of the observation map and of the datum gives the same regularizers. -/
theorem regularizers_smul_observation (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (y : F) {t : ℝ}
    (ht : 0 < t) : regularizers P (t • Λ) (t • y) ⊆ regularizers P Λ y := by
  rintro c ⟨τ, h0, h1, hmin⟩
  have hA : 0 < τ * t ^ 2 := by positivity
  have hden : 0 < (1 - τ) + τ * t ^ 2 := by linarith
  have key : ∀ f, objective P Λ y (τ * t ^ 2 / ((1 - τ) + τ * t ^ 2)) f =
      ((1 - τ) + τ * t ^ 2)⁻¹ * objective P (t • Λ) (t • y) τ f := by
    intro f
    rw [objective, objective, LinearMap.smul_apply, ← smul_sub, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  refine ⟨τ * t ^ 2 / ((1 - τ) + τ * t ^ 2), by positivity, ?_, fun f => ?_⟩
  · rw [div_lt_one hden]; linarith
  · rw [key, key]
    exact mul_le_mul_of_nonneg_left (hmin f) (by positivity)

/-- The same with equality. -/
theorem regularizers_smul_observation_eq (P : H →ₗ[ℝ] E) (Λ : H →ₗ[ℝ] F) (y : F) {t : ℝ}
    (ht : 0 < t) : regularizers P (t • Λ) (t • y) = regularizers P Λ y := by
  refine Set.Subset.antisymm (regularizers_smul_observation P Λ y ht) ?_
  have h := regularizers_smul_observation P (t • Λ) (t • y) (inv_pos.2 ht)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, one_smul] at h

end

end ChebyshevRegularization
