import Mathlib

/-!
# Strictness of Parrilo's hierarchy over the copositive cone

The cones are written as in J. Shen and H. Zhong, arXiv:2608.27743v1: `K_n^{(r)}` is the set of real
symmetric `n × n` matrices `M` such that `(∑ xᵢ²)^r * ∑ Mᵢⱼ xᵢ² xⱼ²` is a sum of squares of real
polynomials.
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial Matrix

/-- The form `∑ xᵢ²` in `n` variables. -/
noncomputable def sqNorm (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, X i ^ 2

/-- The form `∑ Mᵢⱼ xᵢ² xⱼ²`. -/
noncomputable def biquadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ j, C (M i j) * (X i ^ 2 * X j ^ 2)

/-- The copositive cone `COP_n`. -/
def copositive (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | M.IsSymm ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ M *ᵥ x}

/-- Parrilo's cone `K_n^{(r)}`. -/
def parrilo (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | M.IsSymm ∧ IsSumSq (sqNorm n ^ r * biquadratic M)}

/-- The Horn matrix: `1` on the diagonal and for neighbours on the 5-cycle, `-1` otherwise. -/
def horn : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 1,  1, -1, -1,  1;
      1,  1,  1, -1, -1;
     -1,  1,  1,  1, -1;
     -1, -1,  1,  1,  1;
      1, -1, -1,  1,  1]

/-- Every consecutive inclusion `K_5^{(r)} ⊆ K_5^{(r+1)}` is strict
(arXiv:2608.27743v1, Remark 8.2, first formulation). -/
def StatementStrict : Prop :=
  ∀ r : ℕ, ∃ M : Matrix (Fin 5) (Fin 5) ℝ, M ∈ parrilo 5 (r + 1) ∧ M ∉ parrilo 5 r

/-- The entry level `ι(D) = min {r : D H D ∈ K_5^{(r)}}`, `D` a positive diagonal matrix, attains
every positive integer (arXiv:2608.27743v1, Remark 8.2, second formulation, and Conclusions). -/
def StatementOrbit : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ d : Fin 5 → ℝ, (∀ i, 0 < d i) ∧
    IsLeast {r : ℕ | diagonal d * horn * diagonal d ∈ parrilo 5 r} s

/-- For `n ≥ 5` the inclusion `K_n^{(r)} ⊂ K_n^{(r+1)}` is strict for every `r ≥ 1`
(arXiv:2509.15201v4, Question 8.21). -/
def StatementAll : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ r : ℕ, 1 ≤ r → parrilo n r ⊂ parrilo n (r + 1)

end CopositiveHierarchy
