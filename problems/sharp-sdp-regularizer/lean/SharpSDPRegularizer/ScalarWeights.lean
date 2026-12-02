import SharpSDPRegularizer.Sharpness

/-!
# The reduced objective of the scalar family and uniqueness of the optimal weights

With `C = c / A²` and `u = C + d`, the first SDP constraint reads `u ≥ 1`, completing a scalar
square gives `m(c,d) = C d y² / u` and `J(c,d) = u + (A² - 1) C² / u`, and the optimum in the
weights is unique: `c = 0`, `d = 1` (Section 1.1 of the note).
-/

namespace SharpSDPRegularizer

private theorem weighted_scalar (A y c d x : ℝ) :
    weighted (residual (scalarModel A) 0) (residual scalarIdentity y) c d x =
      (c / A ^ 2) * x ^ 2 + d * (x - y) ^ 2 := by
  simp [weighted, residual, scalarModel, Real.norm_eq_abs, mul_pow, sq_abs,
    div_eq_mul_inv, inv_pow]
  ring

private theorem complete_square (C d y x : ℝ) (hs : 0 < C + d) :
    C * x ^ 2 + d * (x - y) ^ 2 = C * d * y ^ 2 / (C + d) +
      (C + d) * (x - d * y / (C + d)) ^ 2 := by
  field_simp [hs.ne']
  ring

/-- The first SDP constraint in the scalar family is `u = c / A² + d ≥ 1`. -/
theorem scalar_dominates_iff (A c d : ℝ) :
    Dominates (scalarModel A) scalarIdentity scalarIdentity c d ↔
      0 ≤ c ∧ 0 ≤ d ∧ 1 ≤ c / A ^ 2 + d := by
  have gram (h : ℝ) : c * ‖scalarModel A h‖ ^ 2 + d * ‖scalarIdentity h‖ ^ 2 =
      (c / A ^ 2 + d) * h ^ 2 := by
    simp [scalarModel, Real.norm_eq_abs, mul_pow, sq_abs, div_eq_mul_inv, inv_pow]
    ring
  constructor
  · rintro ⟨hc, hd, h⟩
    have hh := h 1
    rw [gram] at hh
    exact ⟨hc, hd, by simpa using hh⟩
  · rintro ⟨hc, hd, h⟩
    refine ⟨hc, hd, fun v => ?_⟩
    rw [gram]
    simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right h (sq_nonneg v)

/-- The weighted minimizer of the scalar family. -/
theorem scalar_weighted_minimizer (A y c d : ℝ) (hs : 0 < c / A ^ 2 + d) :
    Minimizer (residual (scalarModel A) 0) (residual scalarIdentity y) c d
      (d * y / (c / A ^ 2 + d)) := by
  intro x
  simp only [weighted_scalar]
  rw [complete_square (c / A ^ 2) d y (d * y / (c / A ^ 2 + d)) hs,
    complete_square (c / A ^ 2) d y x hs]
  have h := mul_nonneg hs.le (sq_nonneg (x - d * y / (c / A ^ 2 + d)))
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  linarith

/-- Closed form of the weighted minimum: `m(c,d) = C d y² / u`. -/
theorem scalar_minimum (A y c d : ℝ) (hs : 0 < c / A ^ 2 + d) :
    minimum (residual (scalarModel A) 0) (residual scalarIdentity y) c d =
      (c / A ^ 2) * d * y ^ 2 / (c / A ^ 2 + d) := by
  rw [minimum_eq_of_minimizer (scalar_weighted_minimizer A y c d hs), weighted_scalar,
    complete_square (c / A ^ 2) d y _ hs]
  simp

/-- Closed form of the reduced objective: `J(c,d) = u + (A² - 1) C² / u`. -/
theorem scalar_objective (A y c d : ℝ) (hA : A ≠ 0) (hs : 0 < c / A ^ 2 + d)
    (hy : y ^ 2 = A ^ 2 - 1) :
    objective (residual (scalarModel A) 0) (residual scalarIdentity y) 1 1 c d =
      (c / A ^ 2 + d) + (A ^ 2 - 1) * (c / A ^ 2) ^ 2 / (c / A ^ 2 + d) := by
  rw [objective, scalar_minimum A y c d hs, hy]
  have hc : c = A ^ 2 * (c / A ^ 2) := by field_simp
  set C := c / A ^ 2
  have hs' : C + d ≠ 0 := hs.ne'
  rw [mul_one, mul_one, hc]
  field_simp [hs']
  ring

/-- The optimum of the scalar SDP is unique in the weights: every feasible triple whose block
objective does not exceed the optimal value has `c = 0`, `d = 1`, and block scalar `t = y²`. -/
theorem scalar_optimal_weights_unique {A y : ℝ} (hA : 1 < A) (hy : y ^ 2 = A ^ 2 - 1)
    {c d t : ℝ} (hD : Dominates (scalarModel A) scalarIdentity scalarIdentity c d)
    (hB : Block (scalarModel A) scalarIdentity y c d t)
    (hopt : blockObjective y 1 1 c d t ≤ blockObjective y 1 1 0 1 (y ^ 2)) :
    c = 0 ∧ d = 1 ∧ t = y ^ 2 := by
  obtain ⟨hc, hd, hu⟩ := (scalar_dominates_iff A c d).1 hD
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hA2 : 0 < A ^ 2 := by positivity
  have hs : 0 < c / A ^ 2 + d := zero_lt_one.trans_le hu
  have hl := (block_iff (scalarModel A) scalarIdentity y hc hd
    (scalar_weighted_minimizer A y c d hs)).1 hB
  rw [scalar_minimum A y c d hs] at hl
  have hJ := scalar_objective A y c d hA₀.ne' hs hy
  rw [objective, scalar_minimum A y c d hs] at hJ
  set C := c / A ^ 2 with hCdef
  set u := C + d with hudef
  have hC : 0 ≤ C := div_nonneg hc hA2.le
  have hval : blockObjective y 1 1 0 1 (y ^ 2) = 1 := by
    simp [blockObjective, Real.norm_eq_abs, sq_abs]
  rw [hval] at hopt
  simp only [blockObjective, Real.norm_eq_abs, sq_abs] at hopt hl
  -- `J(c,d) ≤ 1`
  have hJle : u + (A ^ 2 - 1) * C ^ 2 / u ≤ 1 := by
    rw [← hJ]
    linarith
  have hterm : 0 ≤ (A ^ 2 - 1) * C ^ 2 / u :=
    div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) hs.le
  have hu1 : u = 1 := le_antisymm (by linarith) hu
  have hzero : (A ^ 2 - 1) * C ^ 2 = 0 := by
    rw [hu1, div_one] at hterm hJle
    linarith
  have hA1 : A ^ 2 - 1 ≠ 0 := by nlinarith
  have hC0 : C = 0 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h hA1
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  have hc0 : c = 0 := by
    rw [hCdef] at hC0
    rcases div_eq_zero_iff.1 hC0 with h | h
    · exact h
    · exact absurd h hA2.ne'
  have hd1 : d = 1 := by
    rw [hudef, hC0, zero_add] at hu1
    exact hu1
  refine ⟨hc0, hd1, ?_⟩
  rw [hC0, hd1] at hl
  rw [hc0, hd1] at hopt
  simp only [zero_mul, zero_div, sub_zero, one_mul] at hl
  linarith

end SharpSDPRegularizer
