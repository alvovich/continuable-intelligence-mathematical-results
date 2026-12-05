import KalmanPeriodThree.Statement

set_option autoImplicit false

/-!
# Well-posedness

`G₁` is strictly proper, so `e₂ t` is fixed by `e₁` before time `t` and the loop is solved forward
in time for every function `φ` (`wellPosed`).
-/

namespace KalmanPeriodThree

/-- The state of the companion realization of `G₁` in the loop, driven by `u₁, u₂`. -/
noncomputable def loopState (φ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 =>
    ((loopState φ u₁ u₂ t).2,
      -(9 / 10) * (loopState φ u₁ u₂ t).1 - 9 / 5 * (loopState φ u₁ u₂ t).2 +
        (u₁ t + φ (3 / 5 * (loopState φ u₁ u₂ t).1 + 11 / 10 * (loopState φ u₁ u₂ t).2 + u₂ t)))

/-- `e₂` of the forward solution. -/
noncomputable def loopE₂ (φ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) (t : ℕ) : ℝ :=
  3 / 5 * (loopState φ u₁ u₂ t).1 + 11 / 10 * (loopState φ u₁ u₂ t).2 + u₂ t

/-- `e₁` of the forward solution. -/
noncomputable def loopE₁ (φ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) (t : ℕ) : ℝ :=
  u₁ t + φ (loopE₂ φ u₁ u₂ t)

theorem loop_forward (φ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) :
    Loop φ u₁ u₂ (loopE₁ φ u₁ u₂) (loopE₂ φ u₁ u₂) := by
  refine ⟨⟨?_, ?_, fun t => ?_⟩, fun t => rfl⟩
  · simp [loopE₂, loopState]
  · simp [loopE₂, loopE₁, loopState]
  · simp only [loopE₂, loopE₁, loopState]
    ring

/-- Two solutions for the same inputs agree. -/
theorem loop_unique {φ : ℝ → ℝ} {u₁ u₂ e₁ e₂ f₁ f₂ : ℕ → ℝ} (he : Loop φ u₁ u₂ e₁ e₂)
    (hf : Loop φ u₁ u₂ f₁ f₂) : e₁ = f₁ ∧ e₂ = f₂ := by
  obtain ⟨⟨e0, e1, es⟩, ee⟩ := he
  obtain ⟨⟨f0, f1, fs⟩, ff⟩ := hf
  have key : ∀ t, (e₁ t = f₁ t ∧ e₂ t = f₂ t) ∧
      (e₁ (t + 1) = f₁ (t + 1) ∧ e₂ (t + 1) = f₂ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      have a2 : e₂ 0 = f₂ 0 := by simp only at e0 f0; linarith
      have a1 : e₁ 0 = f₁ 0 := by rw [ee 0, ff 0, a2]
      have b2 : e₂ 1 = f₂ 1 := by simp only at e1 f1; rw [a1] at e1; linarith
      have b1 : e₁ 1 = f₁ 1 := by rw [ee 1, ff 1, b2]
      exact ⟨⟨a1, a2⟩, b1, b2⟩
    | succ n ih =>
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ih
      have s1 := es n
      have s2 := fs n
      simp only at s1 s2
      have c2 : e₂ (n + 2) = f₂ (n + 2) := by
        rw [a1, b1, a2, b2] at s1; linarith
      have c1 : e₁ (n + 2) = f₁ (n + 2) := by rw [ee, ff, c2]
      exact ⟨⟨b1, b2⟩, c1, c2⟩
  exact ⟨funext fun t => (key t).1.1, funext fun t => (key t).1.2⟩

/-- The loop of `G₁` and any function `φ` is well-posed. -/
theorem wellPosed (φ : ℝ → ℝ) : WellPosed φ := by
  intro u₁ u₂
  refine ⟨(loopE₁ φ u₁ u₂, loopE₂ φ u₁ u₂), loop_forward φ u₁ u₂, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := loop_unique he (loop_forward φ u₁ u₂)
  exact Prod.ext h1 h2

end KalmanPeriodThree
