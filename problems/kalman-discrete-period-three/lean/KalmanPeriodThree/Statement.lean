import Mathlib

set_option autoImplicit false

/-!
# The statement

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` (arXiv:2607.23599, Example 2, (13)), the
nonlinearities are the slope-restricted functions of `Δ₁(0, κ)` (ibid., (1) and Section 2.1), and
the feedback is positive: `e₂ = G₁ e₁ + u₂`, `e₁ - u₁ = φ(e₂)`.

Signals are sequences indexed by `ℕ`. The operator `x = G₁ v` has zero initial conditions: it is
the difference equation of the transfer function, `x_t + 1.8 x_{t-1} + 0.9 x_{t-2} =
1.1 v_{t-1} + 0.6 v_{t-2}`, with all signals zero at negative times.
-/

namespace KalmanPeriodThree

/-- `x = G₁ v` with zero initial conditions, `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)`. -/
def G1Out (v x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ x 1 = 11 / 10 * v 0 ∧
    ∀ t, x (t + 2) + 9 / 5 * x (t + 1) + 9 / 10 * x t = 11 / 10 * v (t + 1) + 3 / 5 * v t

/-- `φ(0) = 0` and every difference quotient of `φ` lies in `[0, κ]`: a single-valued member
of `Δ₁(0, κ)`. -/
def SlopeRestricted (κ : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ∀ a b : ℝ, a < b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ * (b - a)

/-- The interconnection of `G₁` and `φ` with external inputs `u₁, u₂`:
`e₂ = G₁ e₁ + u₂` and `e₁ = u₁ + φ(e₂)` pointwise in time. -/
def Loop (φ : ℝ → ℝ) (u₁ u₂ e₁ e₂ : ℕ → ℝ) : Prop :=
  G1Out e₁ (fun t => e₂ t - u₂ t) ∧ ∀ t, e₁ t = u₁ t + φ (e₂ t)

/-- `‖P_N f‖₂²`: the energy of the first `N` samples. -/
def energy (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range N, f t ^ 2

/-- For every input pair the loop has exactly one solution. -/
def WellPosed (φ : ℝ → ℝ) : Prop :=
  ∀ u₁ u₂ : ℕ → ℝ, ∃! e : (ℕ → ℝ) × (ℕ → ℝ), Loop φ u₁ u₂ e.1 e.2

/-- `‖P_N e‖₂ ≤ γ ‖P_N u‖₂ + β` for every solution and every `N`, with `e = (e₁, e₂)` and
`u = (u₁, u₂)`. -/
def Bounded (φ : ℝ → ℝ) : Prop :=
  ∃ γ β : ℝ, ∀ u₁ u₂ e₁ e₂ : ℕ → ℝ, Loop φ u₁ u₂ e₁ e₂ → ∀ N : ℕ,
    Real.sqrt (energy N e₁ + energy N e₂) ≤ γ * Real.sqrt (energy N u₁ + energy N u₂) + β

/-- Robust stability of the interconnection of `G₁` and `Δ₁(0, κ)`: well-posed and bounded for
every member, the constants allowed to depend on the member. -/
def RobustlyStable (κ : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, SlopeRestricted κ φ → WellPosed φ ∧ Bounded φ

/-- The absolute-stability gain: the supremum of the `κ > 0` with robust stability. -/
noncomputable def kappaAbs : ℝ :=
  sSup {κ : ℝ | 0 < κ ∧ RobustlyStable κ}

/-- `x = G₁ y` for `3`-periodic signals, read on `ZMod 3`. -/
def G1Periodic (y x : ZMod 3 → ℝ) : Prop :=
  ∀ s : ZMod 3,
    x s + 9 / 5 * x (s - 1) + 9 / 10 * x (s - 2) = 11 / 10 * y (s - 1) + 3 / 5 * y (s - 2)

/-- The autonomous loop `x = G₁ y`, `y = φ(x)` has a nonzero `3`-periodic solution for some
member `φ` of `Δ₁(0, κ)` (period dividing `3`; constant solutions included). -/
def HasPeriodThree (κ : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, SlopeRestricted κ φ ∧
    ∃ x y : ZMod 3 → ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ G1Periodic y x ∧ ∀ s, y s = φ (x s)

/-- (U) For every `κ ≥ 73/34` some member `φ` of `Δ₁(0, κ)` gives a well-posed loop with a nonzero
`3`-periodic solution of the autonomous loop, and an input that vanishes from time `2` on whose
response is `3`-periodic from time `2` on, nonzero, of unbounded energy; the loop is not bounded.
Hence robust stability forces `κ < 73/34` and `kappaAbs ≤ 73/34`.
(O2) A nonzero `3`-periodic solution exists for some member of `Δ₁(0, κ)` exactly when
`κ ≥ 73/34`. -/
def Statement : Prop :=
  (∀ κ : ℝ, 73 / 34 ≤ κ → ∃ φ : ℝ → ℝ, SlopeRestricted κ φ ∧ WellPosed φ ∧ ¬ Bounded φ ∧
      (∃ x y : ZMod 3 → ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ G1Periodic y x ∧ ∀ s, y s = φ (x s)) ∧
      ∃ u₁ e₁ e₂ : ℕ → ℝ, (∀ t, 2 ≤ t → u₁ t = 0) ∧ Loop φ u₁ 0 e₁ e₂ ∧
        (∀ t, 2 ≤ t → e₁ (t + 3) = e₁ t ∧ e₂ (t + 3) = e₂ t) ∧ e₁ 2 ≠ 0 ∧
        ¬ ∃ R : ℝ, ∀ N : ℕ, energy N e₁ ≤ R) ∧
    (∀ κ : ℝ, RobustlyStable κ → κ < 73 / 34) ∧ kappaAbs ≤ 73 / 34 ∧
    (∀ κ : ℝ, HasPeriodThree κ ↔ 73 / 34 ≤ κ)

end KalmanPeriodThree
