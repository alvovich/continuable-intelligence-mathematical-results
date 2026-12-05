import KalmanPeriodThree.Orbit
import KalmanPeriodThree.WellPosed

set_option autoImplicit false

/-!
# The main theorem
-/

namespace KalmanPeriodThree

theorem inputStar_eq_zero (t : ℕ) (ht : 2 ≤ t) : inputStar t = 0 := by
  simp only [inputStar, show t ≠ 0 by omega, show t ≠ 1 by omega, if_false]

theorem respE₁_two : respE₁ 2 ≠ 0 := by
  rw [show (2 : ℕ) = 3 * 0 + 2 from rfl, respE₁_mod]
  norm_num

/-- Robust stability forces `κ < 73/34`. -/
theorem robustlyStable_lt {κ : ℝ} (h : RobustlyStable κ) : κ < 73 / 34 := by
  by_contra hk
  exact not_bounded_phiStar (h phiStar (slopeRestricted_phiStar (le_of_not_gt hk))).2

theorem kappaAbs_le : kappaAbs ≤ 73 / 34 :=
  Real.sSup_le (fun _ hκ => (robustlyStable_lt hκ.2).le) (by norm_num)

theorem hasPeriodThree_iff (κ : ℝ) : HasPeriodThree κ ↔ 73 / 34 ≤ κ := by
  constructor
  · rintro ⟨φ, hφ, x, y, hne, hp, hy⟩
    by_contra hk
    obtain ⟨hx, hy0⟩ := period_three_threshold (lt_of_not_ge hk) hφ hp hy
    rcases hne with h | h
    · exact h hx
    · exact h hy0
  · intro hk
    exact ⟨phiStar, slopeRestricted_phiStar hk, orbitX, orbitY, Or.inr orbitY_ne, orbit_periodic,
      orbit_phi⟩

/-- `κ_abs(G₁) ≤ 73/34` with an explicit orbit, and the exact threshold of `3`-periodic
solutions. -/
theorem main : Statement := by
  refine ⟨fun κ hκ => ?_, fun _ h => robustlyStable_lt h, kappaAbs_le, hasPeriodThree_iff⟩
  exact ⟨phiStar, slopeRestricted_phiStar hκ, wellPosed phiStar, not_bounded_phiStar,
    ⟨orbitX, orbitY, Or.inr orbitY_ne, orbit_periodic, orbit_phi⟩,
    inputStar, respE₁, respE₂, inputStar_eq_zero, resp_loop, resp_periodic, respE₁_two,
    resp_unbounded⟩

end KalmanPeriodThree
