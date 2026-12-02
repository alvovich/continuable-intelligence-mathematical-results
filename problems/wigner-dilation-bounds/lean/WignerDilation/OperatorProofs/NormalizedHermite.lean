import WignerDilation.OperatorProofs.GaussianHermite

/-! # Orthonormal Hermite ladder weights and the vacuum mean -/

namespace WignerDilation.OperatorProofs

open Polynomial MeasureTheory ProbabilityTheory
open scoped Polynomial

private noncomputable def hermiteDenominator (n : ℕ) : ℝ := Real.sqrt (n.factorial : ℝ)

private theorem hermiteDenominator_pos (n : ℕ) : 0 < hermiteDenominator n :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)

private theorem hermiteDenominator_succ (n : ℕ) :
    hermiteDenominator (n + 1) = Real.sqrt (n + 1) * hermiteDenominator n := by
  simp only [hermiteDenominator, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact Real.sqrt_mul (by positivity) _

/-- The normalized real Hermite wavefunction. -/
noncomputable def normalizedHermite (n : ℕ) (x : ℝ) : ℝ :=
  (gaussianHermite n).eval x / hermiteDenominator n

@[simp] theorem normalizedHermite_zero (x : ℝ) : normalizedHermite 0 x = 1 := by
  simp [normalizedHermite, hermiteDenominator]

/-- Multiplication by the actual real Gaussian coordinate is the sum of the two ladder shifts. -/
theorem normalizedHermite_mul (n : ℕ) (x : ℝ) :
    x * normalizedHermite n x = Real.sqrt (n + 1) * normalizedHermite (n + 1) x +
      Real.sqrt n * normalizedHermite (n - 1) x := by
  cases n with
  | zero => simp [normalizedHermite, hermiteDenominator]
  | succ n =>
    have h₁ : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h₂ : 0 < Real.sqrt ((n : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
    have h₃ := hermiteDenominator_pos n
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
    simp only [normalizedHermite, Nat.cast_succ, Nat.add_sub_cancel]
    rw [← mul_div_assoc, gaussianHermite_eval_mul (n + 1) x]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [hermiteDenominator_succ (n + 1), hermiteDenominator_succ n]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [h₁.ne', h₂.ne', h₃.ne']
    linear_combination -(gaussianHermite n).eval x * hsq

/-- The normalized vacuum wavefunction has mean one and all other entries have mean zero. -/
theorem integral_normalizedHermite (n : ℕ) :
    ∫ x, normalizedHermite n x ∂gaussianReal 0 1 = if n = 0 then 1 else 0 := by
  simp only [normalizedHermite, integral_div, integral_gaussianHermite]
  split_ifs with h
  · subst n
    simp [hermiteDenominator]
  · simp

/-- The Gaussian vacuum functional on a product of normalized occupations. -/
theorem integral_normalizedHermite_product {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {G : ι → Ω → ℝ} (hi : iIndepFun G μ)
    (hg : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) (n : ι → ℕ) :
    ∫ ω, ∏ i, normalizedHermite (n i) (G i ω) ∂μ = if n = 0 then 1 else 0 := by
  simp only [normalizedHermite, Finset.prod_div_distrib, integral_div,
    integral_gaussianHermite_product hi hg]
  split_ifs with h
  · subst n
    simp [hermiteDenominator]
  · simp

end WignerDilation.OperatorProofs
