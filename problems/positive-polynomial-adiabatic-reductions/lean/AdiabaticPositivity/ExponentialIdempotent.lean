import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Exponentiation of idempotents -/

noncomputable section
open NormedSpace Nat

namespace AdiabaticPositivity.ExponentialIdempotent

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

theorem hasSum_complex_exp (c : ℂ) : HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ * c ^ n) (Complex.exp c) := by
  have := exp_series_hasSum_exp' (𝕂 := ℂ) c
  rw [← Complex.exp_eq_exp_ℂ] at this
  simpa [smul_eq_mul] using this

omit [NormOneClass 𝔸] in
/-- `exp(cE) = 1 + (e^c - 1)E` for `E² = E`. -/
theorem exp_smul_idem {E : 𝔸} (h : E * E = E) (c : ℂ) :
    exp (c • E) = 1 + (Complex.exp c - 1) • E := by
  have hpow : ∀ n : ℕ, E ^ (n + 1) = E := fun n => by
    induction n with
    | zero => rw [zero_add, pow_one]
    | succ n ih => rw [pow_succ, ih, h]
  have hs := exp_series_hasSum_exp' (𝕂 := ℂ) (c • E)
  have ht : HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ • (c • E) ^ n)
      (Complex.exp c • E + (1 - E)) := by
    have h1 : HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹ * c ^ n) • E) (Complex.exp c • E) :=
      (hasSum_complex_exp c).smul_const E
    have h2 : HasSum (fun n : ℕ => if n = 0 then (1 - E) else 0) (1 - E) :=
      hasSum_ite_eq 0 (1 - E)
    refine (h1.add h2).congr_fun fun n => ?_
    rcases n with _ | n
    · simp
    · rw [smul_pow, hpow, smul_smul, if_neg (succ_ne_zero n), add_zero]
  rw [hs.unique ht]
  module

end AdiabaticPositivity.ExponentialIdempotent
