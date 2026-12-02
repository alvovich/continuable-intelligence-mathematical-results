import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact normalized tableau pivot and transport

A simplex tableau can be stored in two ways: with the right side kept separately, or with the
right side and the identity transport columns inside one augmented tableau. In both, a pivot
divides one row by its pivot entry and subtracts multiples of that normalized row from the other
rows. This common operation works over any field, and is executable over `ℚ`. The guarded pivot
formula of each storage convention is checked below.

This module establishes algebra for one admitted nonzero pivot. It does not
choose entering/leaving variables, prove Bland termination, or extract LP outcomes.
-/

namespace RationalFeasibility

variable {I J L K : Type*} [DecidableEq I] [Field K]

/-- Apply one normalized row operation to a column. `v` is the old pivot column. -/
def rowStep (v : I → K) (r : I) (x : I → K) : I → K :=
  fun i => if i = r then x r / v r else x i - v i * (x r / v r)

/-- Inverse row operation, using the old pivot column. -/
def undoRowStep (v : I → K) (r : I) (x : I → K) : I → K :=
  fun i => if i = r then v r * x r else x i + v i * x r

/-- A nonzero pivot admits exact recovery of every original column. -/
theorem undo_rowStep (v : I → K) (r : I) (hp : v r ≠ 0) (x : I → K) :
    undoRowStep v r (rowStep v r x) = x := by
  funext i
  by_cases hi : i = r
  · subst i
    simp only [undoRowStep, rowStep, ↓reduceIte]
    field_simp
  · simp [undoRowStep, rowStep, hi]

/-- The inverse also recovers every transformed column, including a separate right side. -/
theorem rowStep_undo (v : I → K) (r : I) (hp : v r ≠ 0) (x : I → K) :
    rowStep v r (undoRowStep v r x) = x := by
  funext i
  by_cases hi : i = r
  · subst i
    simp [undoRowStep, rowStep, hp]
  · simp [undoRowStep, rowStep, hi, hp]

/-- Row operations are injective; this is the reverse direction of equation preservation. -/
theorem rowStep_injective (v : I → K) (r : I) (hp : v r ≠ 0) :
    Function.Injective (rowStep v r) :=
  Function.LeftInverse.injective (undo_rowStep v r hp)

/-- Apply the same row operation to every column, including transport columns. -/
def pivotRows (v : I → K) (r : I) (A : Matrix I J K) : Matrix I J K :=
  fun i j => rowStep v r (fun k => A k j) i

section StorageConventions

variable [DecidableEq K]

/-- Pivot formula for a tableau with a separate right side, including its zero-factor shortcut. -/
def separateRightPivotRows (A : Matrix I J K) (r : I) (c : J) : Matrix I J K :=
  fun i j => if i = r then A r j / A r c
    else if A i c = 0 then A i j else A i j - A i c * (A r j / A r c)

/-- Pivot formula for the augmented tableau, including both zero-factor shortcuts. -/
def augmentedPivotRows (A : Matrix I J K) (r : I) (c : J) : Matrix I J K :=
  fun i j => if i = r then A r j / A r c
    else if A i c = 0 then A i j
    else if A r j / A r c = 0 then A i j
    else A i j - A i c * (A r j / A r c)

/-- The branches of the separate-right-side formula implement the common row operation exactly. -/
theorem separateRightPivotRows_eq (A : Matrix I J K) (r : I) (c : J) :
    separateRightPivotRows A r c = pivotRows (fun i => A i c) r A := by
  funext i j
  by_cases hi : i = r <;> by_cases hz : A i c = 0 <;>
    simp [separateRightPivotRows, pivotRows, rowStep, hi, hz]

/-- The branches of the augmented-tableau formula implement the same operation exactly. -/
theorem augmentedPivotRows_eq (A : Matrix I J K) (r : I) (c : J) :
    augmentedPivotRows A r c = pivotRows (fun i => A i c) r A := by
  funext i j
  by_cases hi : i = r <;> by_cases hz : A i c = 0 <;>
    by_cases hr : A r j / A r c = 0 <;>
    simp [augmentedPivotRows, pivotRows, rowStep, hi, hz, hr]

/-- A single pivot operation covers both storage conventions. -/
theorem augmentedPivotRows_eq_separateRightPivotRows (A : Matrix I J K) (r : I) (c : J) :
    augmentedPivotRows A r c = separateRightPivotRows A r c :=
  (augmentedPivotRows_eq A r c).trans (separateRightPivotRows_eq A r c).symm

end StorageConventions

/-- A pivot column becomes the unit vector at the leaving row. -/
theorem pivot_column (v : I → K) (r : I) (hp : v r ≠ 0) :
    rowStep v r v = fun i => if i = r then 1 else 0 := by
  funext i
  by_cases hi : i = r <;> simp [rowStep, hi, hp]

/-- Columns that already vanish at the leaving row remain unchanged. -/
theorem rowStep_of_pivot_zero (v : I → K) (r : I) (x : I → K) (hx : x r = 0) :
    rowStep v r x = x := by
  funext i
  by_cases hi : i = r <;> simp [rowStep, hi, hx]

/-- Replace the leaving basic column by the entering column and preserve all unit columns. -/
theorem pivot_basis (A : Matrix I J K) (basis : I → J) (r : I) (c : J)
    (hp : A r c ≠ 0) (hb : ∀ i k, A i (basis k) = if i = k then 1 else 0) :
    ∀ i k, pivotRows (fun j => A j c) r A i (Function.update basis r c k) =
      if i = k then 1 else 0 := by
  intro i k
  by_cases hk : k = r
  · subst k
    simpa [pivotRows] using congrFun (pivot_column (fun j => A j c) r hp) i
  · rw [Function.update_of_ne hk]
    have hzero : A r (basis k) = 0 := by simp [hb, Ne.symm hk]
    have hs := congrFun (rowStep_of_pivot_zero (fun j => A j c) r
      (fun j => A j (basis k)) hzero) i
    exact hs.trans (hb i k)

/-- Pack a separate right side as the distinguished final column. -/
def augment (A : Matrix I J K) (b : I → K) : Matrix I (Option J) K :=
  fun i j => j.elim (b i) (A i)

/-- Augmented storage and a separate right side have the same pivot transport. -/
theorem pivotRows_augment (v : I → K) (r : I) (A : Matrix I J K) (b : I → K) :
    pivotRows v r (augment A b) = augment (pivotRows v r A) (rowStep v r b) := by
  funext i j
  cases j <;> rfl

/-- The ratio-test condition preserves nonnegative basic values, including degenerate steps. -/
theorem rowStep_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (v b : I → K) (r : I) (hp : 0 < v r) (hb : ∀ i, 0 ≤ b i)
    (hmin : ∀ i, 0 < v i → b r / v r ≤ b i / v i) :
    ∀ i, 0 ≤ rowStep v r b i := by
  intro i
  have hr : 0 ≤ b r / v r := div_nonneg (hb r) hp.le
  by_cases hi : i = r
  · simpa [rowStep, hi] using hr
  · simp only [rowStep, if_neg hi]
    apply sub_nonneg.mpr
    by_cases hv : 0 < v i
    · simpa [mul_comm] using (le_div_iff₀ hv).mp (hmin i hv)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hr).trans (hb i)

section Finite

variable [Fintype J]

/-- Row elimination commutes with evaluating a linear system. -/
theorem pivotRows_mulVec (v : I → K) (r : I) (A : Matrix I J K) (x : J → K) :
    (pivotRows v r A).mulVec x = rowStep v r (A.mulVec x) := by
  funext i
  by_cases hi : i = r
  · subst i
    simp only [Matrix.mulVec, dotProduct, pivotRows, rowStep, ↓reduceIte]
    simp only [div_mul_eq_mul_div, Finset.sum_div]
  · simp only [Matrix.mulVec, dotProduct, pivotRows, rowStep, if_neg hi]
    simp only [sub_mul, mul_assoc, div_mul_eq_mul_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_div]

/-- Both directions of the equality-system invariant; nonnegativity of variables is untouched. -/
theorem pivot_equations_iff (v : I → K) (r : I) (hp : v r ≠ 0)
    (A : Matrix I J K) (b : I → K) (x : J → K) :
    (pivotRows v r A).mulVec x = rowStep v r b ↔ A.mulVec x = b := by
  rw [pivotRows_mulVec]
  exact (rowStep_injective v r hp).eq_iff

/-- The same transformation preserves a tracked matrix product, in particular `T = U A`. -/
theorem pivotRows_mul (v : I → K) (r : I) (U : Matrix I J K) (A : Matrix J L K) :
    pivotRows v r (U * A) = pivotRows v r U * A := by
  funext i j
  exact (congrFun (pivotRows_mulVec v r U (fun k => A k j)) i).symm

end Finite

/-- The artificial identity block is exactly the row transformation. -/
theorem pivotRows_eq_transform [Fintype I] (v : I → K) (r : I) (A : Matrix I J K) :
    pivotRows v r A = pivotRows v r (1 : Matrix I I K) * A := by
  simpa using pivotRows_mul v r (1 : Matrix I I K) A

end RationalFeasibility
