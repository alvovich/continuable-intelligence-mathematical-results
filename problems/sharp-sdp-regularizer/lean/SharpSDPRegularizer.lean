import SharpSDPRegularizer.Nonattainment
import SharpSDPRegularizer.Sharpness
import SharpSDPRegularizer.ScalarWeights

/-! # Sharp error guarantee for the semidefinite regularizer -/

namespace SharpSDPRegularizer

/-- The exact ratio is realized by a strictly feasible scalar instance at an attained
optimum of the original two-block SDP. -/
theorem sharp_ratio_at_sdp_optimum {g : ℝ} (hg : 0 < g) (hg₁ : g < 1) :
    ∃ A y : ℝ, 1 < A ∧ y ^ 2 = A ^ 2 - 1 ∧
      residual (scalarModel A) 0 y < 1 ∧ residual scalarIdentity y y < 1 ∧
      Dominates (scalarModel A) scalarIdentity scalarIdentity 0 1 ∧
      Block (scalarModel A) scalarIdentity y 0 1 (y ^ 2) ∧
      Minimizer (residual (scalarModel A) 0) (residual scalarIdentity y) 0 1 y ∧
      (∀ c d t, Dominates (scalarModel A) scalarIdentity scalarIdentity c d →
        Block (scalarModel A) scalarIdentity y c d t →
        blockObjective y 1 1 0 1 (y ^ 2) ≤ blockObjective y 1 1 c d t) ∧
      localError scalarIdentity (Fiber (scalarModel A) scalarIdentity y 1 1) y /
        minimaxRadius scalarIdentity (Fiber (scalarModel A) scalarIdentity y 1 1) =
        2 / (1 + g) := by
  obtain ⟨A, y, hA, hy, herror, hradius⟩ := sharp_examples hg hg₁
  obtain ⟨hD, hB, hymin, hopt⟩ := scalar_sdp_optimum hA hy
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have ha : residual (scalarModel A) 0 y < 1 := by
    have hsq : 0 < A ^ 2 := sq_pos_of_pos hA₀
    rw [show residual (scalarModel A) 0 y = y ^ 2 / A ^ 2 by
      simp [residual, scalarModel, Real.norm_eq_abs, mul_pow, sq_abs, div_eq_mul_inv,
        inv_pow, mul_comm]]
    exact (div_lt_iff₀ hsq).mpr (by linarith)
  have hb : residual scalarIdentity y y < 1 := by norm_num [residual]
  refine ⟨A, y, hA, hy, ha, hb, hD, hB, hymin, hopt, ?_⟩
  rw [herror, hradius, div_div_eq_mul_div]
  simp

end SharpSDPRegularizer
