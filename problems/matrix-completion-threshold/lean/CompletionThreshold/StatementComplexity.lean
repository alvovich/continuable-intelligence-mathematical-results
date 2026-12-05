import Mathlib

set_option autoImplicit false

/-!
# Instances that are close to degenerate instances

Conjecture 1 of H. Zhang, B. Yalcin, J. Lavaei and S. Sojoudi: an instance whose ground truth is
close to the ground truth of a degenerate instance with the same weights has a spurious local
minimum. The statement says for which `ε` this is true, and that it also fails for a fixed weight
matrix.
-/

namespace CompletionThreshold

variable {n : ℕ}

/-- The objective function of the instance with the weights `C` and the ground truth `b`. -/
def value (C : Fin n → Fin n → ℝ) (b u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * (u i * u j - b i * b j) ^ 2

/-- The instance is degenerate: some `u` with `u uᵀ ≠ b bᵀ` has the value zero. -/
def Degenerate (C : Fin n → Fin n → ℝ) (b : Fin n → ℝ) : Prop :=
  ∃ u : Fin n → ℝ, value C b u = 0 ∧ ∃ i j, u i * u j ≠ b i * b j

/-- The instance has a spurious local minimum. -/
def HasSpuriousMin (C : Fin n → Fin n → ℝ) (b : Fin n → ℝ) : Prop :=
  ∃ u : Fin n → ℝ, IsLocalMin (value C b) u ∧ ∃ i j, u i * u j ≠ b i * b j

/-- The assertion of Conjecture 1 for the number `ε`: for a constant `Γ` every normalized instance
with weights in `{0} ∪ [ε, 1]` whose ground truth has the `ℓ₁`-distance at most `1 / Γ` from the
ground truth of a degenerate instance with the same weights has a spurious local minimum. -/
def ConjectureOne (ε : ℝ) : Prop :=
  ∃ Γ : ℝ, 0 < Γ ∧ ∀ (n : ℕ) (C : Fin n → Fin n → ℝ) (b : Fin n → ℝ),
    (∀ i j, C i j = C j i) → (∀ i j, C i j = 0 ∨ ε ≤ C i j ∧ C i j ≤ 1) → (∀ i j, 0 ≤ C i j) →
    ∑ i, ∑ j, C i j = 1 → ∑ i, |b i| = 1 →
    (∃ b' : Fin n → ℝ, ∑ i, |b' i| = 1 ∧ Degenerate C b' ∧ ∑ i, |b i - b' i| ≤ 1 / Γ) →
      HasSpuriousMin C b

/-- The assertion of Conjecture 1 holds for the number `ε` of `[0, 1]` if and only if `ε > 1 / 2`.
There are also fixed weights of `{0} ∪ [1 / 3, 1]` for which no constant `Γ` has the property of the
conjecture, with instances that are not degenerate. -/
def StatementComplexity : Prop :=
  (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (ConjectureOne ε ↔ 1 / 2 < ε)) ∧
    ∃ C : Fin 2 → Fin 2 → ℝ, (∀ i j, C i j = C j i) ∧
      (∀ i j, C i j = 0 ∨ 1 / 3 ≤ C i j ∧ C i j ≤ 1) ∧ ∑ i, ∑ j, C i j = 1 ∧
      ∀ Γ : ℝ, 0 < Γ → ∃ b : Fin 2 → ℝ, ∑ i, |b i| = 1 ∧ ¬ Degenerate C b ∧
        (∃ b' : Fin 2 → ℝ, ∑ i, |b' i| = 1 ∧ Degenerate C b' ∧ ∑ i, |b i - b' i| ≤ 1 / Γ) ∧
          ¬ HasSpuriousMin C b

end CompletionThreshold
