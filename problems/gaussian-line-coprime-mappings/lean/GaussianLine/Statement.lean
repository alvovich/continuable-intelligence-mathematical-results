import Mathlib

set_option autoImplicit false

namespace GaussianLine

/-- The Gaussian integers `α_k = α₀ + δ k` of a line. -/
def pt (α₀ δ : GaussianInt) (k : ℤ) : GaussianInt := α₀ + δ * (k : GaussianInt)

/-- The contiguous interval `[α_k, α_{k+n-1}]` of `n` Gaussian integers of a line. -/
def segment (α₀ δ : GaussianInt) (k : ℤ) (n : ℕ) : Set GaussianInt :=
  pt α₀ δ '' Set.Ico k (k + n)

/-- The determinant `Δ = a d - b c` of the line with `α₀ = a + b i` and `δ = c + d i`. -/
def lineDet (α₀ δ : GaussianInt) : ℤ := α₀.re * δ.im - α₀.im * δ.re

/-- For every primitive Gaussian line different from the real and the imaginary line there is a
bound `B` such that for every `n > B` a coprime mapping exists between any two contiguous
intervals of length `n` on the line. -/
def Statement : Prop :=
  ∀ α₀ δ : GaussianInt, IsCoprime δ.re δ.im → IsCoprime α₀ δ → lineDet α₀ δ ≠ 0 →
    ∃ B : ℕ, ∀ n : ℕ, B < n → ∀ k : ℤ, ∃ f : GaussianInt → GaussianInt,
      Set.BijOn f (segment α₀ δ k n) (segment α₀ δ (k + n) n) ∧
        ∀ α ∈ segment α₀ δ k n, IsCoprime α (f α)

end GaussianLine
