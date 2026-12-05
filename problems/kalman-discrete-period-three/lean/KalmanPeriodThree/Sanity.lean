import KalmanPeriodThree.Threshold

set_option autoImplicit false

/-!
# Checks of the definitions

* `g1Out_impulse`: the first samples of the impulse response of `G1Out` are `0, 1.1, -1.38`,
  the coefficients of `z⁻¹, z⁻², z⁻³` in the expansion of `G₁(z)`.
* `g1Out_state`: the companion realization `A = [[0, 1], [-9/10, -9/5]]`, `B = (0, 1)ᵀ`,
  `C = (3/5, 11/10)` with zero initial state produces `G1Out`.
* `slopeRestricted_zero`, `slopeRestricted_linear`: members of the class; `not_slopeRestricted_neg`:
  the class is empty for `κ < 0`.
* `g1Periodic_zero`: the periodic equation has only the zero solution for the zero input, so
  `G1Periodic y` determines `x`.
-/

namespace KalmanPeriodThree

/-- The unit impulse. -/
def impulse (t : ℕ) : ℝ := if t = 0 then 1 else 0

/-- The impulse response starts with `0, 11/10, -69/50`. -/
theorem g1Out_impulse (x : ℕ → ℝ) (h : G1Out impulse x) :
    x 0 = 0 ∧ x 1 = 11 / 10 ∧ x 2 = -69 / 50 := by
  obtain ⟨h0, h1, h2⟩ := h
  have e2 := h2 0
  simp only [impulse] at h1 e2
  norm_num at h1 e2
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1] at e2
  linarith

/-- The state of the companion realization driven by `v` from the zero state. -/
noncomputable def state (v : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => ((state v t).2, -(9 / 10) * (state v t).1 - 9 / 5 * (state v t).2 + v t)

/-- The output `C ξ_t` of the companion realization is `G₁ v`. -/
theorem g1Out_state (v : ℕ → ℝ) :
    G1Out v (fun t => 3 / 5 * (state v t).1 + 11 / 10 * (state v t).2) := by
  refine ⟨by simp [state], by simp [state], fun t => ?_⟩
  simp only [state]
  ring

theorem slopeRestricted_zero {κ : ℝ} (hκ : 0 ≤ κ) : SlopeRestricted κ (fun _ => 0) :=
  ⟨rfl, fun a b hab => ⟨by simp, by simpa using mul_nonneg hκ (sub_nonneg.2 hab.le)⟩⟩

theorem slopeRestricted_linear {κ : ℝ} (hκ : 0 ≤ κ) : SlopeRestricted κ (fun x => κ * x) :=
  ⟨by simp, fun a b hab => ⟨by nlinarith, by nlinarith⟩⟩

theorem not_slopeRestricted_neg {κ : ℝ} (hκ : κ < 0) (φ : ℝ → ℝ) : ¬ SlopeRestricted κ φ := by
  rintro ⟨-, h⟩
  have := h 0 1 one_pos
  linarith [this.1, this.2]

theorem g1Periodic_zero (x : ZMod 3 → ℝ) (h : G1Periodic 0 x) : x = 0 := by
  have a0 := h.x₀
  have a1 := h.x₁
  have a2 := h.x₂
  simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, zero_div] at a0 a1 a2
  exact funext3 a0 a1 a2

end KalmanPeriodThree
