import Mathlib

/-!
# The matrix of the 120 lines of the root system `E₈`

The 120 lines through the roots of `E₈` are spanned by the unit vectors `(e_j ± e_i) / √2`, `i < j`,
and by the vectors `(ε₀, …, ε₆, 1) / (2 √2)` with an even number of minus signs. With their Gram
matrix `P` the matrix `P - (13/6) I` is considered (arXiv:2409.03739v4, Table I, the row of `E₈`;
the matrix `U₁₂₀` of arXiv:2611.22893v1, Section 5). The integer matrix `6 (P - (13/6) I)` has the
diagonal `-7` and off-diagonal entries `0, ±3`.
-/

set_option autoImplicit false

namespace EightBound

/-- The lines: a pair `i < j` with a sign, or a number `n < 64` whose bits are six signs. -/
abbrev Line := ({p : Fin 8 × Fin 8 // p.1 < p.2} × Bool) ⊕ Fin 64

/-- The sign given by a bit of `n`. -/
def bitSign (n : Fin 64) (i : ℕ) : ℤ := if n.1.testBit i then -1 else 1

/-- The signs `ε₀, …, ε₇` of the number `n`: the first six are given by the bits, the seventh makes
the number of minus signs even, the eighth is `1`. -/
def halfSpin (n : Fin 64) (c : Fin 8) : ℤ :=
  if c.1 < 6 then bitSign n c.1
  else if c.1 = 6 then
    bitSign n 0 * bitSign n 1 * bitSign n 2 * bitSign n 3 * bitSign n 4 * bitSign n 5
  else 1

/-- The unit vectors of the lines: `(e_j ± e_i) / √2` and `(ε₀, …, ε₆, 1) / (2 √2)`. -/
noncomputable def line : Line → EuclideanSpace ℝ (Fin 8)
  | Sum.inl l => (Real.sqrt 2)⁻¹ • (EuclideanSpace.single l.1.1.2 1 +
      (if l.2 then (1 : ℝ) else -1) • EuclideanSpace.single l.1.1.1 1)
  | Sum.inr n => (2 * Real.sqrt 2)⁻¹ • WithLp.toLp 2 fun c => (halfSpin n c : ℝ)

/-- The matrix `P - t I`. -/
noncomputable def F (t : ℝ) : Matrix Line Line ℝ :=
  Matrix.of fun l m => inner ℝ (line l) (line m) - if l = m then t else 0

/-- The classical bound `L₁ (M)`: the largest value of `∑ M_{l m} a_l b_m` for signs. -/
noncomputable def classical {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  sSup {v | ∃ a b : ι → ℝ, (∀ l, a l = 1 ∨ a l = -1) ∧ (∀ l, b l = 1 ∨ b l = -1) ∧
    v = ∑ l, ∑ m, M l m * a l * b m}

/-- The value of vector strategies of dimension `d`: the largest value of `∑ M_{l m} ⟨x_l, y_m⟩` for
unit vectors of `ℝ^d`. -/
noncomputable def vectorValue {ι : Type} [Fintype ι] (d : ℕ) (M : Matrix ι ι ℝ) : ℝ :=
  sSup {v | ∃ x y : ι → EuclideanSpace ℝ (Fin d), (∀ l, ‖x l‖ = 1) ∧ (∀ l, ‖y l‖ = 1) ∧
    v = ∑ l, ∑ m, M l m * inner ℝ (x l) (y m)}

/-- The classical bound of `P - (13/6) I` is `3052/3`: signs do not exceed it, and some signs attain
it. Unit vectors of any dimension do not exceed `1540`, the lines are unit vectors and attain `1540`
in dimension `8`, and the ratio of the two values is `165/109`. -/
def Statement : Prop :=
  (∀ a b : Line → ℝ, (∀ l, a l = 1 ∨ a l = -1) → (∀ l, b l = 1 ∨ b l = -1) →
      ∑ l, ∑ m, F (13 / 6) l m * a l * b m ≤ 3052 / 3) ∧
    (∃ a b : Line → ℝ, (∀ l, a l = 1 ∨ a l = -1) ∧ (∀ l, b l = 1 ∨ b l = -1) ∧
      ∑ l, ∑ m, F (13 / 6) l m * a l * b m = 3052 / 3) ∧
    (∀ (d : ℕ) (x y : Line → EuclideanSpace ℝ (Fin d)), (∀ l, ‖x l‖ = 1) → (∀ l, ‖y l‖ = 1) →
      ∑ l, ∑ m, F (13 / 6) l m * inner ℝ (x l) (y m) ≤ 1540) ∧
    (∀ l : Line, ‖line l‖ = 1) ∧
    ∑ l, ∑ m, F (13 / 6) l m * inner ℝ (line l) (line m) = 1540 ∧
    vectorValue 8 (F (13 / 6)) / classical (F (13 / 6)) = 165 / 109

end EightBound
