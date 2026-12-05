import HarmonicCubicFour.CellA
import HarmonicCubicFour.CellB
import HarmonicCubicFour.CellC
import HarmonicCubicFour.CellD
import HarmonicCubicFour.CellE
import HarmonicCubicFour.CellF
import HarmonicCubicFour.CellG
import HarmonicCubicFour.CellH

set_option autoImplicit false

/-!
# The bound for the norm of the normal form
-/

namespace HarmonicCubicFour

variable {w : ℝ} {c : ℕ → ℂ}

/-- A coefficient can be made real and nonnegative. -/
theorem exists_turn (c : ℕ → ℂ) {f : ℕ} (hf : 0 < f) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ turn u c f = (‖c f‖ : ℝ) := by
  by_cases h0 : c f = 0
  · exact ⟨1, norm_one, by simp [turn, h0]⟩
  · have hn : (‖c f‖ : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
      exact h0
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((‖c f‖ : ℂ) / c f) hf
    have h1 : ‖u‖ ^ f = 1 := by
      rw [← norm_pow, hu, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    refine ⟨u, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hf.ne').1 h1, ?_⟩
    rw [turn, hu, mul_div_cancel₀ _ h0]

theorem norm_turn {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) : ‖turn u c k‖ = ‖c k‖ := by
  rw [turn, norm_mul, norm_pow, hu, one_pow, mul_one]

/-- The bound and the case of equality. -/
theorem certificate (h : Model w c) (h0 : 1 / 2 ≤ w) (h1 : w ≤ 1) :
    vform w c ≤ 9 ∧ (vform w c = 9 → w = 1 ∧ ∀ k ∈ freq, c k = 0) := by
  rcases le_or_gt (3 / 4) w with hw | hw
  · -- the cell with the extremal form
    obtain ⟨u, hu, hc⟩ := exists_turn c (f := 6) (by norm_num)
    have h2 := cell_h (h.turn hu) hc (by linarith) (by linarith) (by
      rw [sub_zero]
      exact norm_nonneg _)
    rw [vform_turn hu] at h2
    have hn : ∀ k, 0 ≤ Complex.normSq (turn u c k) := fun k => Complex.normSq_nonneg _
    have e1 := sq_nonneg (1 - w)
    have e2 := sq_nonneg ‖c 6‖
    refine ⟨by linarith [hn 2, hn 3, hn 4, hn 5], fun heq => ?_⟩
    have hzero : ∀ k, Complex.normSq (turn u c k) = 0 → c k = 0 := fun k hk => by
      have h3 := Complex.normSq_eq_zero.1 hk
      rw [← norm_eq_zero, norm_turn hu, norm_eq_zero] at h3
      exact h3
    refine ⟨?_, fun k hk => ?_⟩
    · have h3 : (1 - w) ^ 2 = 0 := by linarith [hn 2, hn 3, hn 4, hn 5]
      have h4 := pow_eq_zero_iff two_ne_zero |>.1 h3
      linarith
    · rcases mem_freq hk with rfl | rfl | rfl | rfl | rfl
      · exact hzero 2 (by linarith [hn 2, hn 3, hn 4, hn 5])
      · exact hzero 3 (by linarith [hn 2, hn 3, hn 4, hn 5])
      · exact hzero 4 (by linarith [hn 2, hn 3, hn 4, hn 5])
      · exact hzero 5 (by linarith [hn 2, hn 3, hn 4, hn 5])
      · have h3 : ‖c 6‖ ^ 2 = 0 := by linarith [hn 2, hn 3, hn 4, hn 5]
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · -- the other cells
    have key : vform w c + 1 / 25 ≤ 9 := by
      rcases le_or_gt w (13 / 20) with h2 | h2
      · rcases le_or_gt ‖c 5‖ (27 / 200) with h3 | h3
        · rcases le_or_gt w (3 / 5) with h4 | h4
          · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 4) (by norm_num)
            have h5 := cell_b (h.turn hu) hc (by linarith) (by linarith) (by
              rw [sub_zero]
              exact norm_nonneg _) (by rw [norm_turn hu]; exact h3)
            rwa [vform_turn hu] at h5
          · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 6) (by norm_num)
            have h5 := cell_c (h.turn hu) hc (by linarith) (by linarith) (by
              rw [sub_zero]
              exact norm_nonneg _) (by rw [norm_turn hu]; exact h3)
            rwa [vform_turn hu] at h5
        · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 5) (by norm_num)
          have h5 := cell_a (h.turn hu) hc (by linarith) (by linarith) (by linarith)
          rwa [vform_turn hu] at h5
      · rcases le_or_gt w (7 / 10) with h3 | h3
        · rcases le_or_gt ‖c 5‖ (4 / 25) with h4 | h4
          · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 6) (by norm_num)
            have h5 := cell_e (h.turn hu) hc (by linarith) (by linarith) (by
              rw [sub_zero]
              exact norm_nonneg _) (by rw [norm_turn hu]; exact h4)
            rwa [vform_turn hu] at h5
          · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 5) (by norm_num)
            have h5 := cell_d (h.turn hu) hc (by linarith) (by linarith) (by linarith)
            rwa [vform_turn hu] at h5
        · rcases le_or_gt ‖c 5‖ (4 / 25) with h4 | h4
          · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 6) (by norm_num)
            have h5 := cell_g (h.turn hu) hc (by linarith) (by linarith) (by
              rw [sub_zero]
              exact norm_nonneg _) (by rw [norm_turn hu]; exact h4)
            rwa [vform_turn hu] at h5
          · obtain ⟨u, hu, hc⟩ := exists_turn c (f := 5) (by norm_num)
            have h5 := cell_f (h.turn hu) hc (by linarith) (by linarith) (by linarith)
            rwa [vform_turn hu] at h5
    exact ⟨by linarith, fun heq => by linarith⟩

end HarmonicCubicFour
