import WitsenhausenRate.Statement

set_option autoImplicit false

/-!
# The algebra of the thresholds

With `a = A √(ln (1/k))`, the three-level pair gains when `L ≥ A² / (8 s²)` (transport) and loses
nothing to estimation when `A² - 4 A ≥ 2 L` (shell). Both hold for some `L` exactly when
`A ≥ A₁ = 16 s² / (4 s² - 1)`, and the least admissible gain exponent is then `θ₃(s)`.
-/

namespace WitsenhausenRate

/-- `θ₃(s) = A₁² / (8 s²)` with `A₁ = 16 s² / (4 s² - 1)`. -/
theorem theta3_eq (s : ℝ) (hs : 1 / 2 < s) :
    theta3 s = (16 * s ^ 2 / (4 * s ^ 2 - 1)) ^ 2 / (8 * s ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hd : 0 < 4 * s ^ 2 - 1 := by nlinarith
  unfold theta3
  field_simp
  ring

/-- The two conditions are compatible exactly above `A₁`:
`A² / (8 s²) ≤ (A² - 4 A) / 2 ↔ 16 s² / (4 s² - 1) ≤ A`. -/
theorem threshold_iff (s A : ℝ) (hs : 1 / 2 < s) (hA : 0 < A) :
    A ^ 2 / (8 * s ^ 2) ≤ (A ^ 2 - 4 * A) / 2 ↔ 16 * s ^ 2 / (4 * s ^ 2 - 1) ≤ A := by
  have hs0 : 0 < s := by linarith
  have hd : 0 < 4 * s ^ 2 - 1 := by nlinarith
  have h8 : 0 < 8 * s ^ 2 := by positivity
  rw [div_le_div_iff₀ h8 two_pos, div_le_iff₀ hd]
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    nlinarith
  · intro h
    nlinarith

/-- Above `A₁` the transport exponent is at least `θ₃(s)`. -/
theorem theta3_le_of_threshold (s A : ℝ) (hs : 1 / 2 < s)
    (hA : 16 * s ^ 2 / (4 * s ^ 2 - 1) ≤ A) : theta3 s ≤ A ^ 2 / (8 * s ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hd : 0 < 4 * s ^ 2 - 1 := by nlinarith
  rw [theta3_eq s hs]
  have h0 : 0 ≤ 16 * s ^ 2 / (4 * s ^ 2 - 1) := by positivity
  gcongr

end WitsenhausenRate
