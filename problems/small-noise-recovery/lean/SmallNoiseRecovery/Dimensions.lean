import SmallNoiseRecovery.Basic

/-! # Dimensions of the instance

The model operator `R = I_H` has zero kernel. The augmented space `H × ℝ` has dimension
five and the zero-report subspace `ker((h, θ) ↦ Λh)` has dimension three.
-/
namespace SmallNoiseRecovery

/-- The observation `Λ` as a linear map. -/
def observeLinear : State →ₗ[ℝ] Report :=
  LinearMap.prod (LinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ))
    ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

theorem observeLinear_apply (h : State) : observeLinear h = observe h := rfl

/-- The augmented observation `(h, θ) ↦ Λh` on `H × ℝ`. -/
def augmentedObserve : (State × ℝ) →ₗ[ℝ] Report :=
  observeLinear.comp (LinearMap.fst ℝ State ℝ)

/-- The model operator `R = I_H` has zero kernel. -/
theorem model_ker : LinearMap.ker (LinearMap.id : State →ₗ[ℝ] State) = ⊥ :=
  LinearMap.ker_id

/-- The augmented space `H × ℝ` has dimension five. -/
theorem finrank_augmented : Module.finrank ℝ (State × ℝ) = 5 := by
  simp [Module.finrank_prod]

theorem augmentedObserve_surjective : Function.Surjective augmentedObserve := by
  intro y
  obtain ⟨h, hh⟩ := observe_surjective y
  exact ⟨(h, 0), hh⟩

/-- The zero-report subspace `ker((h, θ) ↦ Λh)` has dimension three. -/
theorem finrank_zeroReport : Module.finrank ℝ (LinearMap.ker augmentedObserve) = 3 := by
  have hr := LinearMap.finrank_range_add_finrank_ker augmentedObserve
  rw [LinearMap.range_eq_top.mpr augmentedObserve_surjective, finrank_top,
    finrank_augmented] at hr
  have h2 : Module.finrank ℝ Report = 2 := by simp [Module.finrank_prod]
  omega

end SmallNoiseRecovery
