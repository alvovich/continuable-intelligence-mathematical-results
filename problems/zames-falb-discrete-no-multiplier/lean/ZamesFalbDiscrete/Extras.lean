import ZamesFalbDiscrete.Main

set_option autoImplicit false

/-!
# Two remarks on the statement

* `zeroExcess_fails`: a sequence whose sum is `0` (zero excess, the LTI members of the class
  `M_LTI` of arXiv:2112.07456v1, Definition 4 and (2)) has transfer function `0` at `ω = 0`, so
  it fails the strict frequency inequality at `ω = 0`, for every plant and every `κ`.
* `no_margin_multiplier`: the form of the test with a margin `ε > 0`
  (arXiv:2210.14992v1, (6); arXiv:2607.23599v1, (2)) has no solution either; it follows
  from `main`.

Neither declaration enters `Statement`.
-/

namespace ZamesFalbDiscrete

open Complex

/-- At `ω = 0` the transfer function is the sum of the sequence. -/
theorem multiplierResponse_at_zero (m : ℤ → ℝ) :
    multiplierResponse m 0 = ((∑' j : ℤ, m j : ℝ) : ℂ) := by
  rw [multiplierResponse, Complex.ofReal_tsum]
  congr 1
  funext j
  simp

/-- A sequence with zero sum fails the strict test at `ω = 0`, for every plant and every `κ`. -/
theorem zeroExcess_fails {m : ℤ → ℝ} (h0 : ∑' j : ℤ, m j = 0) (G : ℂ → ℂ) (κ : ℝ) :
    ¬ ∀ ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (multiplierResponse m ω * (G (exp (ω * I)) - ((1 / κ : ℝ) : ℂ))).re < 0 := by
  intro h
  have h1 := h 0 ⟨le_rfl, by positivity⟩
  rw [multiplierResponse_at_zero, h0] at h1
  simp at h1

/-- No multiplier of the class satisfies the test with a margin `ε > 0` for `G₁` at `κ = 2`. -/
theorem no_margin_multiplier :
    ¬ ∃ m : ℤ → ℝ, ∃ ε : ℝ, IsOZFMultiplier m ∧ 0 < ε ∧
      ∀ ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (multiplierResponse m ω * (G1 (exp (ω * I)) - ((1 / 2 : ℝ) : ℂ))).re ≤ -ε := by
  rintro ⟨m, ε, hm, hε, h⟩
  exact main ⟨m, hm, fun ω hω => by linarith [h ω hω]⟩

end ZamesFalbDiscrete
