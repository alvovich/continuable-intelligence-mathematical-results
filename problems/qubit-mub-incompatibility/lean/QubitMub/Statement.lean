import Mathlib

/-!
# The most incompatible pairs of rank-one projective measurements of `ℂ³`

The incompatibility depolarising robustness of a pair of measurements (arXiv:1906.00448v5,
Definition 3, Eq. (2), with the noise (22) of Section III.A), the number of Eq. (80), the conjecture
of Section IV.C.2 in dimension three, and two classes of pairs in every dimension.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

/-- Orthonormal bases of `ℂ^d` with the standard inner product. -/
abbrev Bases (d : ℕ) := OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))

/-- The rank-one projective measurement `A_i = |a_i⟩⟨a_i|` of a basis. -/
noncomputable def measurement {d : ℕ} (a : Bases d) (i : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  vecMulVec (a i).ofLp (star (a i).ofLp)

/-- Two families `A`, `B` of matrices are jointly measurable: they are the two marginals of a family
`G` of positive semidefinite matrices. -/
def JointlyMeasurable {d m n : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ G : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ,
    (∀ i j, (G i j).PosSemidef) ∧ (∀ i, ∑ j, G i j = A i) ∧ (∀ j, ∑ i, G i j = B j)

/-- The depolarised family `η A_i + (1 - η) tr(A_i) 1 / d`. -/
noncomputable def depolarise {d m : ℕ} (η : ℝ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  (η : ℂ) • A i + ((1 - η : ℝ) * (A i).trace / d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The incompatibility depolarising robustness `η^d`: the supremum of the `η ∈ [0, 1]` for
which the depolarised families are jointly measurable. -/
noncomputable def robustness {d m n : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {η : ℝ | 0 ≤ η ∧ η ≤ 1 ∧ JointlyMeasurable (depolarise η A) (depolarise η B)}

/-- The number `(1/2) (1 + √2 / (d + √2))` of Eq. (80). -/
noncomputable def qMUBValue (d : ℕ) : ℝ := 1 / 2 * (1 + √2 / (d + √2))

/-- The overlap matrix of Eq. (78): unbiased bases of a plane and a common third vector. -/
noncomputable def qMUBMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / (√2 : ℝ), 1 / (√2 : ℝ), 0; 1 / (√2 : ℝ), -1 / (√2 : ℝ), 0; 0, 0, 1]

/-- The pair `a`, `b` is a pair qMUB of `ℂ³`. -/
def IsQMUB (a b : Bases 3) : Prop := ∀ i j, ⟪a i, b j⟫_ℂ = qMUBMatrix i j

/-- Dimension three. For every pair of orthonormal bases of `ℂ³` the pair of measurements
depolarised with `η = (1/2) (1 + √2 / (3 + √2))` is jointly measurable; every pair qMUB has
exactly this robustness; so this number is the least robustness of the pairs of orthonormal bases
of `ℂ³`. -/
def Statement : Prop :=
  (∀ a b : Bases 3, JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
    (depolarise (qMUBValue 3) (measurement b))) ∧
  (∀ a b : Bases 3, IsQMUB a b → robustness (measurement a) (measurement b) = qMUBValue 3) ∧
  IsLeast {r : ℝ | ∃ a b : Bases 3, r = robustness (measurement a) (measurement b)} (qMUBValue 3)

/-- Every dimension. The pair depolarised with `η = (1/2) (1 + √2 / (d + √2))` is jointly
measurable, so its robustness is at least this number, if all overlaps but one arbitrary overlap are
at most `697 / 1000`, and if all overlaps but two overlaps in different rows and columns, both at
least `1 / √2`, are at most `681 / 1000`. -/
def StatementEvery : Prop :=
  (∀ (d : ℕ) (a b : Bases d) (i₀ j₀ : Fin d),
    (∀ i j, ¬(i = i₀ ∧ j = j₀) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000) →
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) ∧
    qMUBValue d ≤ robustness (measurement a) (measurement b)) ∧
  (∀ (d : ℕ) (a b : Bases d) (i₀ i₁ j₀ j₁ : Fin d), i₀ ≠ i₁ → j₀ ≠ j₁ →
    1 / √2 ≤ ‖⟪a i₀, b j₀⟫_ℂ‖ → 1 / √2 ≤ ‖⟪a i₁, b j₁⟫_ℂ‖ →
    (∀ i j, ¬(i = i₀ ∧ j = j₀) → ¬(i = i₁ ∧ j = j₁) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000) →
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) ∧
    qMUBValue d ≤ robustness (measurement a) (measurement b))

end QubitMub
