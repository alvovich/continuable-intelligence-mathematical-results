import GaussianLine.Statement

/-!
# Satisfiability of the hypotheses
-/

set_option autoImplicit false

namespace GaussianLine

/-- The line `Im = 1`, that is `α_k = i + k`, satisfies the three hypotheses of `Statement`. -/
theorem witness_line : IsCoprime (1 : GaussianInt).re (1 : GaussianInt).im ∧
    IsCoprime (⟨0, 1⟩ : GaussianInt) 1 ∧ lineDet ⟨0, 1⟩ 1 ≠ 0 := by
  refine ⟨?_, isCoprime_one_right, ?_⟩
  · simpa using isCoprime_one_left (x := (0 : ℤ))
  · simp [lineDet]

/-- The line `α_k = 1 + i + (2 + i) k` has a nontrivial direction and `Δ = -1`. -/
theorem witness_line' : IsCoprime (⟨2, 1⟩ : GaussianInt).re (⟨2, 1⟩ : GaussianInt).im ∧
    IsCoprime (⟨1, 1⟩ : GaussianInt) ⟨2, 1⟩ ∧ lineDet ⟨1, 1⟩ ⟨2, 1⟩ ≠ 0 := by
  refine ⟨isCoprime_one_right, ⟨-1, 1, ?_⟩, ?_⟩
  · ext <;> simp
  · simp [lineDet]

/-- The hypotheses of `Statement` are satisfiable. -/
theorem statement_witness : ∃ α₀ δ : GaussianInt, ∃ (_ : IsCoprime δ.re δ.im)
    (_ : IsCoprime α₀ δ) (_ : lineDet α₀ δ ≠ 0), True :=
  ⟨⟨1, 1⟩, ⟨2, 1⟩, witness_line'.1, witness_line'.2.1, witness_line'.2.2, trivial⟩

end GaussianLine
