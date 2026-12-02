import SparseMomentExtension.RationalFeasibility.PhaseOne

/-!
# A total exact linear-alternative producer for free variables

The standard-form construction is `[A | -A | I] (u,v,s) = b`, with nonnegative
coordinates and original point `x = u-v`. The separator maps by negation to
`y ≥ 0`, `y A = 0`, and `y b < 0`, exactly the existing LP infeasibility checker
carrier. No new checker, real oracle, or caller-supplied feasible seed is used.
-/

namespace RationalFeasibility.FreeFeasibility

open scoped BigOperators
open Matrix

variable {m n : ℕ}

/-- Positive variables, negative variables, and inequality slacks. -/
def matrix (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin (n + (n + m))) ℚ :=
  fun i => Fin.addCases (A i)
    (Fin.addCases (fun j => -A i j) (fun k => if i = k then 1 else 0))

/-- Recover the free original coordinates from their positive and negative parts. -/
def point (z : Fin (n + (n + m)) → ℚ) : Fin n → ℚ :=
  fun j => z (Fin.castAdd (n + m) j) - z (Fin.natAdd n (Fin.castAdd m j))

/-- The last block is exactly the residual slack in the original inequality. -/
theorem matrix_mulVec (A : Matrix (Fin m) (Fin n) ℚ)
    (z : Fin (n + (n + m)) → ℚ) (i : Fin m) :
    (matrix A *ᵥ z) i = (A *ᵥ point z) i + z (Fin.natAdd n (Fin.natAdd n i)) := by
  simp [matrix, point, Matrix.mulVec, dotProduct, Fin.sum_univ_add, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul]
  ring

/-- The positive block retains the original dual coefficient. -/
theorem dual_positive (A : Matrix (Fin m) (Fin n) ℚ) (y : Fin m → ℚ) (j : Fin n) :
    (y ᵥ* matrix A) (Fin.castAdd (n + m) j) = (y ᵥ* A) j := by
  simp [matrix, Matrix.vecMul, dotProduct]

/-- The negative block retains its negation. -/
theorem dual_negative (A : Matrix (Fin m) (Fin n) ℚ) (y : Fin m → ℚ) (j : Fin n) :
    (y ᵥ* matrix A) (Fin.natAdd n (Fin.castAdd m j)) = -(y ᵥ* A) j := by
  simp [matrix, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]

/-- The slack block retains the row multiplier itself. -/
theorem dual_slack (A : Matrix (Fin m) (Fin n) ℚ) (y : Fin m → ℚ) (i : Fin m) :
    (y ᵥ* matrix A) (Fin.natAdd n (Fin.natAdd n i)) = y i := by
  simp [matrix, Matrix.vecMul, dotProduct]

/-- Exact producer data for the two original-variable alternatives. -/
inductive Outcome (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  | feasible (x : Fin n → ℚ) (constraints : ∀ i, (A *ᵥ x) i ≤ b i)
  | infeasible (y : Fin m → ℚ) (nonnegative : ∀ i, 0 ≤ y i)
      (annihilates : ∀ j, (y ᵥ* A) j = 0) (separation : y ⬝ᵥ b < 0)

/-- Produce a feasible point or the existing checker's exact Farkas-array shape. -/
def solve (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Outcome A b :=
  match PhaseOne.solve (matrix A) b with
  | .feasible z hz hnonneg =>
    .feasible (point z) (fun i => by
      have he := congrFun hz i
      rw [matrix_mulVec] at he
      have hs := hnonneg (Fin.natAdd n (Fin.natAdd n i))
      linarith)
  | .infeasible y hcoeff hvalue =>
    .infeasible (-y)
      (fun i => by
        have h := hcoeff (Fin.natAdd n (Fin.natAdd n i))
        rw [dual_slack] at h
        exact neg_nonneg.mpr h)
      (fun j => by
        have hp := hcoeff (Fin.castAdd (n + m) j)
        have hn := hcoeff (Fin.natAdd n (Fin.castAdd m j))
        rw [dual_positive] at hp
        rw [dual_negative] at hn
        have hz : (y ᵥ* A) j = 0 := le_antisymm hp (neg_nonpos.mp hn)
        simp [Matrix.neg_vecMul, hz])
      (by simpa using neg_neg_of_pos hvalue)

end RationalFeasibility.FreeFeasibility
