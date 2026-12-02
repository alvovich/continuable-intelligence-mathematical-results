import SparseMomentExtension.RationalFeasibility.ExactTableauPivot
import Mathlib.Tactic.Linarith

/-!
# Exact tableau state, transitions, and terminal certificate extraction

Both source ports normalize to the standard minimization problem `A x = b`,
`x ≥ 0`. The common state tracks the row transformation explicitly. This file
constructs feasible primal points and equality duals from the state and proves
the terminal reduced-cost criterion. It does not assume a terminating pivot loop.
-/

namespace RationalFeasibility.Tableau

open scoped BigOperators
open Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Place the basic values in their named coordinates. -/
def basicPoint (basis : I → J) (rhs : I → ℚ) : J → ℚ :=
  fun j => ∑ i, if basis i = j then rhs i else 0

omit [DecidableEq I] in
/-- Evaluating any cost vector on the basic point reads its basic coordinates. -/
theorem dot_basicPoint (basis : I → J) (rhs : I → ℚ) (cost : J → ℚ) :
    cost ⬝ᵥ basicPoint basis rhs = (cost ∘ basis) ⬝ᵥ rhs := by
  simp only [dotProduct, basicPoint, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Unit basic columns make the constructed point solve the tableau equations. -/
theorem basicPoint_solves (T : Matrix I J ℚ) (basis : I → J) (rhs : I → ℚ)
    (hB : ∀ i k, T i (basis k) = if i = k then 1 else 0) :
    T *ᵥ basicPoint basis rhs = rhs := by
  funext i
  rw [Matrix.mulVec, dot_basicPoint]
  simp [dotProduct, hB]

omit [Fintype J] [DecidableEq I] in
/-- Nonnegative basic values give a nonnegative primal vector. -/
theorem basicPoint_nonneg (basis : I → J) (rhs : I → ℚ) (h : ∀ i, 0 ≤ rhs i) :
    ∀ j, 0 ≤ basicPoint basis rhs j :=
  fun j => Finset.sum_nonneg fun i _ => by split_ifs <;> simp_all

/-- A canonical feasible tableau and its invertible row transformation. -/
structure State (A : Matrix I J ℚ) (b : I → ℚ) where
  table : Matrix I J ℚ
  rhs : I → ℚ
  basis : I → J
  transform : Matrix I I ℚ
  table_eq : table = transform * A
  rhs_eq : rhs = transform *ᵥ b
  transform_injective : Function.Injective transform.mulVec
  canonical : ∀ i k, table i (basis k) = if i = k then 1 else 0
  rhs_nonneg : ∀ i, 0 ≤ rhs i

variable {A : Matrix I J ℚ} {b : I → ℚ}

/-- Both source pivots act on the same state and preserve its complete row invariant. -/
def pivot (s : State A b) (r : I) (c : J) (hp : 0 < s.table r c)
    (hmin : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c) :
    State A b where
  table := pivotRows (fun i => s.table i c) r s.table
  rhs := rowStep (fun i => s.table i c) r s.rhs
  basis := Function.update s.basis r c
  transform := pivotRows (fun i => s.table i c) r s.transform
  table_eq := by rw [s.table_eq, pivotRows_mul]
  rhs_eq := by rw [pivotRows_mulVec, s.rhs_eq]
  transform_injective := by
    intro x y h
    apply s.transform_injective
    apply rowStep_injective (fun i => s.table i c) r (ne_of_gt hp)
    simpa only [pivotRows_mulVec] using h
  canonical := pivot_basis s.table s.basis r c (ne_of_gt hp) s.canonical
  rhs_nonneg := rowStep_nonneg _ _ _ hp s.rhs_nonneg hmin

/-- Primal readout from the transformed right side. -/
def primal (s : State A b) : J → ℚ := basicPoint s.basis s.rhs

/-- Equality-dual readout from the tracked transformation, as in both source implementations. -/
def dual (s : State A b) (cost : J → ℚ) : I → ℚ :=
  (cost ∘ s.basis) ᵥ* s.transform

/-- The source reduced-cost formula. -/
def reduced (s : State A b) (cost : J → ℚ) : J → ℚ :=
  cost - (cost ∘ s.basis) ᵥ* s.table

/-- Primal readout solves the original equations, not only the transformed system. -/
theorem primal_feasible (s : State A b) :
    A *ᵥ primal s = b ∧ ∀ j, 0 ≤ primal s j := by
  refine ⟨?_, basicPoint_nonneg s.basis s.rhs s.rhs_nonneg⟩
  apply s.transform_injective
  rw [Matrix.mulVec_mulVec, ← s.table_eq, ← s.rhs_eq]
  exact basicPoint_solves s.table s.basis s.rhs s.canonical

omit [Fintype J] [DecidableEq J] in
/-- The reduced costs are exactly the original-coordinate dual slacks. -/
theorem reduced_eq (s : State A b) (cost : J → ℚ) :
    reduced s cost = cost - dual s cost ᵥ* A := by
  simp only [reduced, dual, Matrix.vecMul_vecMul, s.table_eq]

/-- The extracted primal and equality dual have exactly the same objective value. -/
theorem objective_eq (s : State A b) (cost : J → ℚ) :
    cost ⬝ᵥ primal s = dual s cost ⬝ᵥ b := by
  rw [primal, dot_basicPoint, s.rhs_eq, Matrix.dotProduct_mulVec]
  rfl

/-- Every admitted nonnegative reduced-cost terminal state produces a matched standard pair. -/
theorem optimal_readout (s : State A b) (cost : J → ℚ)
    (hstop : ∀ j, 0 ≤ reduced s cost j) :
    A *ᵥ primal s = b ∧ (∀ j, 0 ≤ primal s j) ∧
      (∀ j, (dual s cost ᵥ* A) j ≤ cost j) ∧
      cost ⬝ᵥ primal s = dual s cost ⬝ᵥ b ∧
      ∀ x : J → ℚ, A *ᵥ x = b → (∀ j, 0 ≤ x j) →
        cost ⬝ᵥ primal s ≤ cost ⬝ᵥ x := by
  obtain ⟨hAx, hx⟩ := primal_feasible s
  have hdual : ∀ j, (dual s cost ᵥ* A) j ≤ cost j := by
    intro j
    have h := hstop j
    rw [reduced_eq] at h
    exact sub_nonneg.mp h
  refine ⟨hAx, hx, hdual, objective_eq s cost, ?_⟩
  intro x he hnonneg
  rw [objective_eq]
  calc
    dual s cost ⬝ᵥ b = (dual s cost ᵥ* A) ⬝ᵥ x :=
      (congrArg (fun z => dual s cost ⬝ᵥ z) he.symm).trans
      (Matrix.dotProduct_mulVec _ _ _)
    _ ≤ cost ⬝ᵥ x := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdual j) (hnonneg j)

/-- The usual entering-column ray when no positive pivot coefficient remains. -/
def ray (s : State A b) (c : J) : J → ℚ :=
  Pi.single c 1 + basicPoint s.basis (fun i => -s.table i c)

/-- The ray stays in the kernel of the original constraint matrix. -/
theorem ray_kernel (s : State A b) (c : J) : A *ᵥ ray s c = 0 := by
  apply s.transform_injective
  rw [Matrix.mulVec_mulVec, ← s.table_eq, Matrix.mulVec_zero]
  rw [ray, Matrix.mulVec_add, basicPoint_solves _ _ _ s.canonical]
  ext i
  simp

/-- Its objective slope is exactly the selected reduced cost. -/
theorem ray_cost (s : State A b) (cost : J → ℚ) (c : J) :
    cost ⬝ᵥ ray s c = reduced s cost c := by
  rw [ray, dotProduct_add, dot_basicPoint, dotProduct_single]
  simp [reduced, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]

/-- Absence of a leaving row constructs a nonnegative improving direction. -/
theorem improving_ray (s : State A b) (cost : J → ℚ) (c : J)
    (hc : reduced s cost c < 0) (hcol : ∀ i, s.table i c ≤ 0) :
    A *ᵥ ray s c = 0 ∧ (∀ j, 0 ≤ ray s c j) ∧ cost ⬝ᵥ ray s c < 0 ∧
      ∀ t : ℚ, 0 ≤ t → A *ᵥ (primal s + t • ray s c) = b ∧
        (∀ j, 0 ≤ (primal s + t • ray s c) j) ∧
        cost ⬝ᵥ (primal s + t • ray s c) = cost ⬝ᵥ primal s + t * reduced s cost c := by
  have hr : ∀ j, 0 ≤ ray s c j := by
    intro j
    apply add_nonneg
    · by_cases hj : j = c <;> simp [hj]
    · exact basicPoint_nonneg _ _ (fun i => neg_nonneg.mpr (hcol i)) j
  refine ⟨ray_kernel s c, hr, (ray_cost s cost c).trans_lt hc, ?_⟩
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, ray_kernel, smul_zero, add_zero]
    exact (primal_feasible s).1
  · intro j
    exact add_nonneg ((primal_feasible s).2 j) (mul_nonneg ht (hr j))
  · rw [dotProduct_add, dotProduct_smul, ray_cost]
    rfl

end RationalFeasibility.Tableau
