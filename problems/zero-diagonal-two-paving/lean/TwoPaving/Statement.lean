import Mathlib

set_option autoImplicit false

/-!
# Two-paving of zero-diagonal Hermitian matrices

The question is the one of G. Weiss and V. Zarikian, *Paving small matrices and the Kadison-Singer
extension problem*, Operators and Matrices 4 (2010), Remark 1.3.2 and Remark 1.4.6 (2): do there
exist `n` and a Hermitian matrix `A` of order `n` with zero diagonal such that `β₂(A) = 1`? Here
`β₂(A)` is the minimum of `max (‖A_S‖, ‖A_{Sᶜ}‖) / ‖A‖` over the partitions `{S, Sᶜ}` of the
indices, and the norms are operator norms on Euclidean spaces.

The statement: there are no such matrices, and for every order the numbers `β₂(A)` are bounded away
from one.
-/

namespace TwoPaving

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The compression `A_S` of a matrix to the coordinates in `S`: the principal submatrix with rows
and columns in `S`. -/
def compress {ι : Type*} (A : Matrix ι ι ℂ) (S : Finset ι) : Matrix S S ℂ :=
  A.submatrix (fun i => (i : ι)) (fun i => (i : ι))

/-- The number `β₂(A)`: the least value of `max ‖A_S‖ ‖A_{Sᶜ}‖ / ‖A‖` over the sets `S` of indices.
Norms are operator norms on Euclidean spaces. -/
noncomputable def beta₂ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun S : Finset (Fin n) => max ‖compress A S‖ ‖compress A Sᶜ‖) / ‖A‖

/-- Hermitian matrices with zero diagonal. -/
def IsZeroDiagHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ i, A i i = 0

/-- 1. For every nonzero Hermitian matrix with zero diagonal there is a partition of the indices
into two sets such that both compressions have smaller norm than the matrix.
2. There are no `n` and nonzero Hermitian `A` of order `n` with zero diagonal and `β₂(A) = 1`.
3. For every order `n` there is `c < 1` with `β₂(A) ≤ c` for all these matrices `A`. -/
def Statement : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsZeroDiagHermitian A → A ≠ 0 →
    ∃ S : Finset (Fin n), ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖) ∧
  (¬ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    IsZeroDiagHermitian A ∧ A ≠ 0 ∧ beta₂ A = 1) ∧
  ∀ n : ℕ, ∃ c : ℝ, c < 1 ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ,
    IsZeroDiagHermitian A → A ≠ 0 → beta₂ A ≤ c

end TwoPaving
