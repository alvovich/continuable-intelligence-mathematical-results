import KalmanPeriodThree.Main
import KalmanPeriodThree.Sanity

set_option autoImplicit false

/-!
# Robust stability for small slopes

A check that `RobustlyStable` is not empty: it holds for `κ = 1/60` (`robustlyStable_small`), so
`1/60 ≤ kappaAbs` (`kappaAbs_ge`).

* `g1_energy_le`: the `ℓ₂` gain of `G₁` is at most `30`, by the storage function
  `V(ξ) = ξᵀ P ξ`, `P = [[2409/100, 617/25], [617/25, 2783/100]]`, with
  `V(Aξ + Bv) - V(ξ) ≤ 900 v² - (Cξ)²` (`dissipation`, an exact `LDLᵀ` certificate).
* the small-gain argument with `κ γ = 1/2`.
-/

namespace KalmanPeriodThree

/-- The storage function. -/
noncomputable def storage (ξ : ℝ × ℝ) : ℝ :=
  2409 / 100 * ξ.1 ^ 2 + 2 * (617 / 25) * ξ.1 * ξ.2 + 2783 / 100 * ξ.2 ^ 2

theorem storage_nonneg (ξ : ℝ × ℝ) : 0 ≤ storage ξ := by
  unfold storage
  nlinarith [sq_nonneg (ξ.1 + 2468 / 2409 * ξ.2), sq_nonneg ξ.2]

theorem dissipation (ξ₁ ξ₂ v : ℝ) :
    storage (ξ₂, -(9 / 10) * ξ₁ - 9 / 5 * ξ₂ + v) - storage (ξ₁, ξ₂) ≤
      900 * v ^ 2 - (3 / 5 * ξ₁ + 11 / 10 * ξ₂) ^ 2 := by
  unfold storage
  nlinarith [sq_nonneg (ξ₁ + 11474 / 11877 * ξ₂ + 83490 / 3959 * v),
    sq_nonneg (ξ₂ + 289056 / 23833 * v), sq_nonneg v]

theorem g1Out_unique {v x x' : ℕ → ℝ} (h : G1Out v x) (h' : G1Out v x') : x = x' := by
  obtain ⟨h0, h1, hs⟩ := h
  obtain ⟨h0', h1', hs'⟩ := h'
  have key : ∀ t, x t = x' t ∧ x (t + 1) = x' (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨by rw [h0, h0'], by rw [h1, h1']⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a := hs n
      have b := hs' n
      rw [ih.1, ih.2] at a
      linarith
  exact funext fun t => (key t).1

theorem g1_energy_le {v x : ℕ → ℝ} (h : G1Out v x) (N : ℕ) :
    energy N x ≤ 900 * energy N v := by
  have hx : x = fun t => 3 / 5 * (state v t).1 + 11 / 10 * (state v t).2 :=
    g1Out_unique h (g1Out_state v)
  subst hx
  have key : ∀ N, energy N (fun t => 3 / 5 * (state v t).1 + 11 / 10 * (state v t).2) +
      storage (state v N) ≤ 900 * energy N v := by
    intro N
    induction N with
    | zero => simp [energy, storage, state]
    | succ n ih =>
      simp only [energy, Finset.sum_range_succ] at ih ⊢
      have d := dissipation (state v n).1 (state v n).2 (v n)
      have e : state v (n + 1) = ((state v n).2, -(9 / 10) * (state v n).1 -
          9 / 5 * (state v n).2 + v n) := rfl
      rw [e]
      have : storage ((state v n).1, (state v n).2) = storage (state v n) := rfl
      linarith
  linarith [key N, storage_nonneg (state v N)]

theorem sqrt_energy_add (N : ℕ) (f g : ℕ → ℝ) :
    Real.sqrt (energy N (fun t => f t + g t)) ≤
      Real.sqrt (energy N f) + Real.sqrt (energy N g) := by
  have hf := Real.sqrt_nonneg (energy N f)
  have hg := Real.sqrt_nonneg (energy N g)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) f g
  have hsq : energy N (fun t => f t + g t) ≤
      (Real.sqrt (energy N f) + Real.sqrt (energy N g)) ^ 2 := by
    have e1 : energy N (fun t => f t + g t) =
        energy N f + 2 * ∑ t ∈ Finset.range N, f t * g t + energy N g := by
      simp only [energy, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
    rw [e1, add_sq, Real.sq_sqrt (energy_nonneg N f), Real.sq_sqrt (energy_nonneg N g)]
    unfold energy at *
    linarith
  calc Real.sqrt (energy N (fun t => f t + g t))
      ≤ Real.sqrt ((Real.sqrt (energy N f) + Real.sqrt (energy N g)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (add_nonneg hf hg)

theorem sqrt_energy_le_mul {f g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (N : ℕ)
    (h : energy N f ≤ c ^ 2 * energy N g) :
    Real.sqrt (energy N f) ≤ c * Real.sqrt (energy N g) := by
  calc Real.sqrt (energy N f) ≤ Real.sqrt (c ^ 2 * energy N g) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt (energy N g) := by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem SlopeRestricted.sq_le_sq {κ : ℝ} {φ : ℝ → ℝ} (h : SlopeRestricted κ φ)
    (z : ℝ) : φ z ^ 2 ≤ κ ^ 2 * z ^ 2 := by
  have a := h.sq_le z 0
  rw [h.1, sub_zero, sub_zero] at a
  nlinarith [sq_nonneg (κ * z - φ z)]

theorem bounded_small {φ : ℝ → ℝ} (hφ : SlopeRestricted (1 / 60) φ) : Bounded φ := by
  refine ⟨65, 0, fun u₁ u₂ e₁ e₂ hl N => ?_⟩
  obtain ⟨hg, he⟩ := hl
  set U := Real.sqrt (energy N u₁ + energy N u₂)
  have nu1 : Real.sqrt (energy N u₁) ≤ U :=
    Real.sqrt_le_sqrt (by linarith [energy_nonneg N u₂])
  have nu2 : Real.sqrt (energy N u₂) ≤ U :=
    Real.sqrt_le_sqrt (by linarith [energy_nonneg N u₁])
  -- e₂ = (e₂ - u₂) + u₂
  have n2 : Real.sqrt (energy N e₂) ≤ 30 * Real.sqrt (energy N e₁) + Real.sqrt (energy N u₂) := by
    have t := sqrt_energy_add N (fun t => e₂ t - u₂ t) u₂
    rw [show (fun t => e₂ t - u₂ t + u₂ t) = e₂ from funext fun t => sub_add_cancel _ _] at t
    have g := sqrt_energy_le_mul (f := fun t => e₂ t - u₂ t) (g := e₁) (by norm_num : (0 : ℝ) ≤ 30)
      N (by rw [show (30 : ℝ) ^ 2 = 900 by norm_num]; exact g1_energy_le hg N)
    linarith
  -- e₁ = u₁ + φ ∘ e₂
  have n1 : Real.sqrt (energy N e₁) ≤
      Real.sqrt (energy N u₁) + 1 / 60 * Real.sqrt (energy N e₂) := by
    have e : e₁ = fun t => u₁ t + φ (e₂ t) := funext he
    have t := sqrt_energy_add N u₁ (fun t => φ (e₂ t))
    rw [← e] at t
    have p : energy N (fun t => φ (e₂ t)) ≤ (1 / 60) ^ 2 * energy N e₂ := by
      unfold energy
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hφ.sq_le_sq (e₂ t)
    have g := sqrt_energy_le_mul (by norm_num : (0 : ℝ) ≤ 1 / 60) N p
    linarith
  have h1 := Real.sqrt_nonneg (energy N e₁)
  have h2 := Real.sqrt_nonneg (energy N e₂)
  have s : Real.sqrt (energy N e₁ + energy N e₂) ≤
      Real.sqrt (energy N e₁) + Real.sqrt (energy N e₂) := by
    calc Real.sqrt (energy N e₁ + energy N e₂)
        ≤ Real.sqrt ((Real.sqrt (energy N e₁) + Real.sqrt (energy N e₂)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [add_sq, Real.sq_sqrt (energy_nonneg N e₁), Real.sq_sqrt (energy_nonneg N e₂)]
          nlinarith [mul_nonneg h1 h2]
      _ = _ := Real.sqrt_sq (add_nonneg h1 h2)
  linarith

theorem robustlyStable_small : RobustlyStable (1 / 60) :=
  fun φ hφ => ⟨wellPosed φ, bounded_small hφ⟩

theorem kappaAbs_ge : 1 / 60 ≤ kappaAbs :=
  le_csSup ⟨73 / 34, fun _ hκ => (robustlyStable_lt hκ.2).le⟩ ⟨by norm_num, robustlyStable_small⟩

/-- The hypotheses of `Statement` have models: `κ = 73/34` for the instability part and
`κ = 1/60` for the robust-stability premise of the bound. -/
theorem statement_witness :
    (∃ κ : ℝ, ∃ (_ : 73 / 34 ≤ κ), True) ∧ (∃ κ : ℝ, ∃ (_ : RobustlyStable κ), True) ∧
      ∃ _ : ℝ, True :=
  ⟨⟨73 / 34, le_rfl, trivial⟩, ⟨1 / 60, robustlyStable_small, trivial⟩, ⟨0, trivial⟩⟩

end KalmanPeriodThree
