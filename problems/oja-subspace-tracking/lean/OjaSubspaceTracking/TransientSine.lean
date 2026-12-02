import OjaSubspaceTracking.GraphSine
import OjaSubspaceTracking.Examples

namespace OjaSubspaceTracking

open Set WithLp

noncomputable section

/-- The exact physical angle sine of the transient line. -/
def transientSine (M ρ t : ℝ) : ℝ :=
  Real.sqrt (transientEnergy M ρ t / (1 + transientEnergy M ρ t))

private theorem transientSine_eq_physicalSine (M ρ t : ℝ) :
    transientSine M ρ t = physicalSine (Real.sqrt (transientEnergy M ρ t)) := by
  have h : 0 ≤ transientEnergy M ρ t := by unfold transientEnergy; positivity
  rw [transientSine, physicalSine, Real.sq_sqrt h, Real.sqrt_div h]

/-- An initially interior physical sine ball has a strict exit at every time scale. -/
theorem transient_physical_sine_exits {M ε η t₀ : ℝ}
    (hM : 3 < M) (hε : 0 < ε) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ ρ > 0, ∃ t > t₀, transientSine M ρ 0 < η ∧
      η < transientSine M ρ ((t - t₀) / ε) := by
  let L := η ^ 2 / (1 - η ^ 2)
  have hLden : 0 < 1 - η ^ 2 := by nlinarith
  have hL : 0 < L := div_pos (by positivity) hLden
  have hS : physicalSine (Real.sqrt L) = η := by
    have hs : physicalSine (Real.sqrt L) ^ 2 = η ^ 2 := by
      rw [physicalSine_sq, Real.sq_sqrt hL.le]
      dsimp [L]
      rw [div_eq_iff (by positivity : 1 + η ^ 2 / (1 - η ^ 2) ≠ 0)]
      field_simp
      ring
    nlinarith [physicalSine_nonneg (Real.sqrt_nonneg L)]
  obtain ⟨ρ, hρ, τ, hτ, h₀, h₁⟩ := transient_energy_exits hM hL
  refine ⟨ρ, hρ, t₀ + ε * τ, by linarith [mul_pos hε hτ], ?_, ?_⟩
  · rw [transientSine_eq_physicalSine, ← hS]
    exact physicalSine_strictMono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt (by unfold transientEnergy; positivity) h₀)
  · rw [show (t₀ + ε * τ - t₀) / ε = τ by field_simp; ring,
      transientSine_eq_physicalSine, ← hS]
    exact physicalSine_strictMono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt hL.le h₁)

end

end OjaSubspaceTracking
