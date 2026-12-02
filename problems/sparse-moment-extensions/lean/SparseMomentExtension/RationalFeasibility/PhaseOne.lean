import SparseMomentExtension.RationalFeasibility.BlandRun
import Mathlib.Algebra.BigOperators.Fin

/-!
# An exact Phase-I feasibility producer

The auxiliary matrix is `[A | I]`, with structural costs zero and artificial
costs one. Its identity basis is feasible whenever the supplied right side is
nonnegative. The proved terminating Bland core yields either zero artificial
mass and an original feasible point, or a strict equality-form Farkas separator.
The auxiliary objective cannot have an improving nonnegative ray.
-/

namespace RationalFeasibility.PhaseOne

open scoped BigOperators
open Matrix Tableau

variable {m n : ℕ}

/-- Structural columns followed by the artificial identity block. -/
def matrix (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin (n + m)) ℚ :=
  fun i => Fin.addCases (A i) (fun k => if i = k then 1 else 0)

/-- Minimize the sum of artificial variables. -/
def cost (m n : ℕ) : Fin (n + m) → ℚ := Fin.addCases (fun _ => 0) (fun _ => 1)

/-- The auxiliary identity basis is explicit and feasible. -/
def initial (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (hb : ∀ i, 0 ≤ b i) :
    Tableau.State (matrix A) b where
  table := matrix A
  rhs := b
  basis := Fin.natAdd n
  transform := 1
  table_eq := (Matrix.one_mul _).symm
  rhs_eq := (Matrix.one_mulVec _).symm
  transform_injective := by intro x y h; simpa using h
  canonical := by intro i k; simp [matrix]
  rhs_nonneg := hb

/-- Structural extraction commutes with evaluating the augmented system. -/
theorem matrix_mulVec (A : Matrix (Fin m) (Fin n) ℚ) (z : Fin (n + m) → ℚ) (i : Fin m) :
    (matrix A *ᵥ z) i = (A *ᵥ fun j => z (Fin.castAdd m j)) i + z (Fin.natAdd n i) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, matrix]

/-- The auxiliary objective is exactly the artificial mass. -/
theorem cost_dot (z : Fin (n + m) → ℚ) :
    cost m n ⬝ᵥ z = ∑ i, z (Fin.natAdd n i) := by
  simp [cost, dotProduct, Fin.sum_univ_add]

/-- Nonnegative variables force a nonnegative auxiliary objective. -/
theorem cost_nonneg (z : Fin (n + m) → ℚ) (hz : ∀ j, 0 ≤ z j) :
    0 ≤ cost m n ⬝ᵥ z := by
  rw [cost_dot]
  exact Finset.sum_nonneg fun i _ => hz _

/-- At zero artificial mass every artificial coordinate vanishes. -/
theorem artificial_zero (z : Fin (n + m) → ℚ) (hz : ∀ j, 0 ≤ z j)
    (hzero : cost m n ⬝ᵥ z = 0) (i : Fin m) : z (Fin.natAdd n i) = 0 := by
  have hsum := Finset.single_le_sum (s := Finset.univ)
    (f := fun k => z (Fin.natAdd n k)) (fun k _ => hz _) (Finset.mem_univ i)
  rw [← cost_dot, hzero] at hsum
  exact le_antisymm hsum (hz _)

/-- The original structural dual coefficients are unchanged by augmentation. -/
theorem dual_structural (A : Matrix (Fin m) (Fin n) ℚ) (y : Fin m → ℚ) (j : Fin n) :
    (y ᵥ* matrix A) (Fin.castAdd m j) = (y ᵥ* A) j := by
  simp [Matrix.vecMul, dotProduct, matrix]

/-- Standard equality-form feasible point or strict separating multiplier. -/
inductive Outcome (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  | feasible (x : Fin n → ℚ) (equations : A *ᵥ x = b) (nonnegative : ∀ j, 0 ≤ x j)
  | infeasible (y : Fin m → ℚ) (coefficients : ∀ j, (y ᵥ* A) j ≤ 0)
      (separation : 0 < y ⬝ᵥ b)

/-- The returned separator refutes the exact original standard-form feasible set. -/
theorem separator_sound (A : Matrix (Fin m) (Fin n) ℚ) (b y : Fin m → ℚ)
    (hA : ∀ j, (y ᵥ* A) j ≤ 0) (hb : 0 < y ⬝ᵥ b) :
    ¬ ∃ x : Fin n → ℚ, A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := by
  rintro ⟨x, hx, hnonneg⟩
  have hle : (y ᵥ* A) ⬝ᵥ x ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hA j) (hnonneg j)
  rw [← Matrix.dotProduct_mulVec, hx] at hle
  exact (not_lt_of_ge hle) hb

/-- Exact, terminating feasibility production for a nonnegative right side. -/
def solveNonnegative (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hb : ∀ i, 0 ≤ b i) : Outcome A b :=
  match Tableau.run (cost m n) (initial A b hb) with
  | .unbounded _ d _ _ _ hd himprove =>
    False.elim ((not_lt_of_ge (cost_nonneg d hd)) himprove)
  | .optimal z y hz hnonneg hdual hmatched =>
    if hzero : cost m n ⬝ᵥ z = 0 then
      .feasible (fun j => z (Fin.castAdd m j))
        (by
          funext i
          have h := congrFun hz i
          rw [matrix_mulVec, artificial_zero z hnonneg hzero, add_zero] at h
          exact h)
        (fun j => hnonneg _)
    else
      .infeasible y
        (fun j => by simpa [dual_structural, cost] using hdual (Fin.castAdd m j))
        (hmatched ▸ lt_of_le_of_ne (cost_nonneg z hnonneg) (Ne.symm hzero))

/-- Flip exactly the rows whose original right side is negative. -/
def rowSign (b : Fin m → ℚ) (i : Fin m) : ℚ := if b i < 0 then -1 else 1

/-- The signed-row matrix has the same standard-form feasible points. -/
def normalizedMatrix (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Matrix (Fin m) (Fin n) ℚ := fun i j => rowSign b i * A i j

/-- Signed right side, computed without division. -/
def normalizedBound (b : Fin m → ℚ) : Fin m → ℚ := fun i => rowSign b i * b i

/-- Every normalized right side is nonnegative. -/
theorem normalizedBound_nonneg (b : Fin m → ℚ) : ∀ i, 0 ≤ normalizedBound b i := by
  intro i
  by_cases hi : b i < 0 <;> simp [normalizedBound, rowSign, hi, le_of_not_gt, le_of_lt]

theorem rowSign_ne_zero (b : Fin m → ℚ) (i : Fin m) : rowSign b i ≠ 0 := by
  simp only [rowSign]
  split_ifs <;> norm_num

/-- Row signs commute with evaluation of the original equality system. -/
theorem normalized_mulVec (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) :
    normalizedMatrix A b *ᵥ x = fun i => rowSign b i * (A *ᵥ x) i := by
  funext i
  simp [normalizedMatrix, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Both directions of the original-input row-normalization map. -/
theorem normalized_equations (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : normalizedMatrix A b *ᵥ x = normalizedBound b ↔ A *ᵥ x = b := by
  rw [normalized_mulVec]
  constructor
  · intro h
    funext i
    exact mul_left_cancel₀ (rowSign_ne_zero b i) (congrFun h i)
  · intro h
    funext i
    exact congrArg (fun z => rowSign b i * z) (congrFun h i)

/-- Transport the auxiliary separator through the row signs. -/
def liftDual (b y : Fin m → ℚ) : Fin m → ℚ := fun i => y i * rowSign b i

theorem liftDual_coefficients (A : Matrix (Fin m) (Fin n) ℚ) (b y : Fin m → ℚ) :
    liftDual b y ᵥ* A = y ᵥ* normalizedMatrix A b := by
  ext j
  simp [liftDual, normalizedMatrix, Matrix.vecMul, dotProduct, mul_assoc]

theorem liftDual_value (b y : Fin m → ℚ) :
    liftDual b y ⬝ᵥ b = y ⬝ᵥ normalizedBound b := by
  simp [liftDual, normalizedBound, dotProduct, mul_assoc]

/-- A total exact standard-form feasibility producer for arbitrary rational input. -/
def solve (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Outcome A b :=
  match solveNonnegative (normalizedMatrix A b) (normalizedBound b) (normalizedBound_nonneg b) with
  | .feasible x hx hn => .feasible x ((normalized_equations A b x).mp hx) hn
  | .infeasible y hA hb => .infeasible (liftDual b y)
      (fun j => by rw [liftDual_coefficients]; exact hA j)
      (by rw [liftDual_value]; exact hb)

end RationalFeasibility.PhaseOne
