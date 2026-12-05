import Mathlib

set_option autoImplicit false

/-!
# No O'Shea-Zames-Falb multiplier for the plant `G₁` at slope bound `κ = 2`

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` of A. Kharitenko and C. W. Scherer,
arXiv:2210.14992v1, Section 4, and of A. Kharitenko, arXiv:2607.23599v1, Example 2. The
nonlinearities are the `(0, κ)`-slope-restricted ones, `Δ₁(0, κ)`, in positive feedback
(`e₂ = G e₁ + u₂`, `(e₂, e₁ - u₁) ∈ Δ`).

The multipliers are the LTI ones of the O'Shea-Zames-Falb test: doubly hyperdominant Toeplitz
matrices `M = (m_{i-j})`, that is `m_j ≤ 0` for `j ≠ 0` and `∑_j m_j ≥ 0` with a convergent series
(arXiv:2210.14992v1, Section 2.4; arXiv:2607.23599v1, Section 2.1). The transfer function is
`M(e^{iω}) = ∑_j m_j e^{-iωj}`.

The test for `Δ₁(0, κ)` is, after the loop transform `G ↦ G - 1/κ` (arXiv:2607.23599v1, end of
Section 2.2), the frequency-domain inequality `Re {M(e^{iω}) (G(e^{iω}) - 1/κ)} < 0` for all
`ω ∈ [0, 2π]` (arXiv:2112.07456v1, (3); arXiv:2210.14992v1, (6) and Theorem 11).

`Statement`: no such multiplier exists for `G₁` at `κ = 2`.
-/

namespace ZamesFalbDiscrete

open Complex

/-- The plant `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)`. -/
noncomputable def G1 (z : ℂ) : ℂ :=
  (11 / 10 * z + 3 / 5) / (z ^ 2 + 9 / 5 * z + 9 / 10)

/-- The sequence `m` of a doubly hyperdominant Toeplitz matrix `(m_{i-j})`: `m_j ≤ 0` for
`j ≠ 0`, the series `∑_j m_j` converges, and its sum is nonnegative. -/
def IsOZFMultiplier (m : ℤ → ℝ) : Prop :=
  (∀ j : ℤ, j ≠ 0 → m j ≤ 0) ∧ Summable m ∧ 0 ≤ ∑' j : ℤ, m j

/-- The transfer function `M(e^{iω}) = ∑_j m_j e^{-iωj}` of the multiplier with sequence `m`. -/
noncomputable def multiplierResponse (m : ℤ → ℝ) (ω : ℝ) : ℂ :=
  ∑' j : ℤ, (m j : ℂ) * exp (-(ω * j * I))

/-- The O'Shea-Zames-Falb test for the plant `G` against `Δ₁(0, κ)`: some multiplier satisfies
`Re {M(e^{iω}) (G(e^{iω}) - 1/κ)} < 0` for every `ω ∈ [0, 2π]`. -/
def OZFTest (G : ℂ → ℂ) (κ : ℝ) : Prop :=
  ∃ m : ℤ → ℝ, IsOZFMultiplier m ∧ ∀ ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    (multiplierResponse m ω * (G (exp (ω * I)) - ((1 / κ : ℝ) : ℂ))).re < 0

/-- No O'Shea-Zames-Falb multiplier certifies the plant `G₁` against `Δ₁(0, 2)`. -/
def Statement : Prop :=
  ¬ OZFTest G1 2

end ZamesFalbDiscrete
