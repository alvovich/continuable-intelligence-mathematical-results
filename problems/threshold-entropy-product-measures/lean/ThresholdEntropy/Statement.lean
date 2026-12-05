import Mathlib

/-!
# The Fourier entropy of threshold functions under product measures

Y. Shmalo (arXiv:2610.16069v1, Section 9.2) asks whether an absolute constant `C` satisfies
`H⁺_μ(f) ≤ C (I_μ(f) - Var_μ(f))` for every weighted linear threshold function `f` and every product
measure `μ`. `Statement` says that there is such a constant.
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

/-- The cube. The bit `true` is the value `1` of the source, the bit `false` the value `0`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

variable {n : ℕ}

/-- The probability of the value `b` of the bit `i`, when it is `true` with probability `q i`. -/
def bitProb (q : Fin n → ℝ) (i : Fin n) (b : Bool) : ℝ := if b then q i else 1 - q i

/-- The product measure. -/
def mu (q : Fin n → ℝ) (y : Cube n) : ℝ := ∏ i, bitProb q i (y i)

/-- The expectation with respect to the product measure. -/
def expect (q : Fin n → ℝ) (f : Cube n → ℝ) : ℝ := ∑ y, mu q y * f y

/-- The sign `2 y - 1` of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- `σ_i = 2 √(q_i (1 - q_i))`. -/
noncomputable def sigma (q : Fin n → ℝ) (i : Fin n) : ℝ := 2 * √(q i * (1 - q i))

/-- The normalized coordinate `φ_i = (2 y_i - 1 - (2 q_i - 1)) / σ_i`. -/
noncomputable def phi (q : Fin n → ℝ) (i : Fin n) (b : Bool) : ℝ :=
  (sgn b - (2 * q i - 1)) / sigma q i

/-- The Fourier coefficient `E f φ_S`, `φ_S = ∏_{i ∈ S} φ_i`. -/
noncomputable def fourier (q : Fin n → ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect q fun y => f y * ∏ i ∈ S, phi q i (y i)

/-- The total influence `I_μ(f) = ∑ |S| f̂(S)²`. -/
noncomputable def influence (q : Fin n → ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (#S : ℝ) * fourier q f S ^ 2

/-- The variance. -/
def variance (q : Fin n → ℝ) (f : Cube n → ℝ) : ℝ :=
  expect q (fun y => f y ^ 2) - expect q f ^ 2

/-- `H⁺_μ(f) = ∑_{S ≠ ∅} f̂(S)² log₂ (∏_{i ∈ S} 4 q_i (1 - q_i) / f̂(S)²)`. -/
noncomputable def Hplus (q : Fin n → ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with S.Nonempty,
    fourier q f S ^ 2 * Real.logb 2 ((∏ i ∈ S, 4 * q i * (1 - q i)) / fourier q f S ^ 2)

/-- The linear threshold function `sgn (∑ w_i x_i - θ)`, `x_i = ±1`, `sgn 0 = 1`. -/
noncomputable def ltf (w : Fin n → ℝ) (θ : ℝ) (y : Cube n) : ℝ :=
  if θ ≤ ∑ i, w i * sgn (y i) then 1 else -1

/-- **FEI+ for all linear threshold functions under all product measures.** -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (w : Fin n → ℝ) (θ : ℝ) (q : Fin n → ℝ), (∀ i, 0 < q i ∧ q i < 1) →
    Hplus q (ltf w θ) ≤ C * (influence q (ltf w θ) - variance q (ltf w θ))

end ThresholdEntropy
