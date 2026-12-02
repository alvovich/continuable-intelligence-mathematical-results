import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Rank-one increments in Löwner intervals
-/

open scoped ComplexOrder MatrixOrder

namespace OrderConvexMasses

open Matrix

variable {n : Type*} [Fintype n]

/-- The positive outer product of a complex vector. -/
def outer (u : n → ℂ) : Matrix n n ℂ := vecMulVec u (star u)

/-- The real trace pairing of a test matrix with a mass. -/
def pair (H A : Matrix n n ℂ) : ℝ := (H * A).trace.re

@[simp] theorem pair_zero (H : Matrix n n ℂ) : pair H 0 = 0 := by simp [pair]

@[simp] theorem pair_add (H A B : Matrix n n ℂ) : pair H (A + B) = pair H A + pair H B := by
  simp [pair, mul_add, trace_add]

@[simp] theorem pair_neg_test (H A : Matrix n n ℂ) : pair (-H) A = -pair H A := by
  simp [pair, neg_mul, trace_neg]

@[simp] theorem pair_smul (H A : Matrix n n ℂ) (t : ℝ) :
    pair H (t • A) = t * pair H A := by
  simp [pair, mul_smul_comm, trace_smul]

theorem pair_outer (H : Matrix n n ℂ) (u : n → ℂ) :
    pair H (outer u) = (star u ⬝ᵥ (H *ᵥ u)).re := by
  simp [pair, outer, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [Fintype n] in
theorem outer_nonneg [Finite n] (u : n → ℂ) : 0 ≤ outer u :=
  (posSemidef_vecMulVec_self_star u).nonneg

/-- A positive test pairs nonnegatively with a positive mass. -/
theorem pair_nonneg_of_nonneg {H A : Matrix n n ℂ}
    (hH : H.PosSemidef) (hA : A.PosSemidef) : 0 ≤ pair H A := by
  obtain ⟨m, u, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hA
  have sum_nonneg_aux (s : Finset (Fin m)) : 0 ≤ pair H (∑ i ∈ s, outer (u i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, pair_add, pair_outer]
      exact add_nonneg (RCLike.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg _)).1 ih
  exact sum_nonneg_aux Finset.univ

/-- Closure under all increments bounded by a feasible upper endpoint. -/
def RankOneClosed (M : Set (Matrix n n ℂ)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, ∀ u : n → ℂ, A + outer u ≤ B → A + outer u ∈ M

/-- Order convexity of a set of Hermitian masses, expressed in the matrix order. -/
def OrderConvex (M : Set (Matrix n n ℂ)) : Prop :=
  ∀ ⦃A B X⦄, A ∈ M → B ∈ M → A ≤ X → X ≤ B → X ∈ M

omit [Fintype n] in
theorem orderConvex_iff_rankOneClosed [Finite n] (M : Set (Matrix n n ℂ)) :
    OrderConvex M ↔ RankOneClosed M := by
  let := Fintype.ofFinite n
  constructor
  · intro h A hA B hB u hub
    exact h hA hB (le_add_of_nonneg_right (outer_nonneg u)) hub
  · intro h A B X hA hB hAX hXB
    have hpos : (X - A).PosSemidef := Matrix.le_iff.mp hAX
    obtain ⟨m, u, hsum⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hpos
    have hx : X = A + ∑ i, outer (u i) := by
      rw [← sub_eq_iff_eq_add']
      simpa [outer] using hsum
    have hsub (s : Finset (Fin m)) : A + ∑ i ∈ s, outer (u i) ≤ B := by
      calc
        _ ≤ A + ∑ i, outer (u i) := add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (fun i _ _ ↦ outer_nonneg (u i))) A
        _ = X := hx.symm
        _ ≤ B := hXB
    have hp (s : Finset (Fin m)) : A + ∑ i ∈ s, outer (u i) ∈ M := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa
      | insert i s hi ih =>
        have ht := hsub (insert i s)
        simp only [Finset.sum_insert hi] at ht ⊢
        rw [add_comm (outer (u i)), ← add_assoc] at ht ⊢
        exact h _ ih B hB (u i) ht
    rw [hx]
    exact hp Finset.univ

end OrderConvexMasses
