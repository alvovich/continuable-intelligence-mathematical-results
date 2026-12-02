import SparseMomentExtension.RationalFeasibility.BlandStep

/-!
# Primal and objective change at the exact Bland pivot

The update is `x' = x + θ d`, with `θ = rhs[r]/table[r,c]` and the
explicit entering-column ray `d`. A zero objective change therefore forces
zero primal movement. These identities include degenerate pivots.
-/

namespace RationalFeasibility.Tableau

open scoped BigOperators
open Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq I] in
/-- Lifting basic values to named coordinates is additive. -/
theorem basicPoint_add (B : I → J) (x y : I → ℚ) :
    basicPoint B (x + y) = basicPoint B x + basicPoint B y := by
  funext j
  simp only [basicPoint, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

omit [Fintype J] [DecidableEq I] in
/-- Lifting basic values commutes with scaling. -/
theorem basicPoint_smul (B : I → J) (a : ℚ) (x : I → ℚ) :
    basicPoint B (a • x) = a • basicPoint B x := by
  funext j
  simp only [basicPoint, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

omit [Fintype J] in
/-- A single row contribution is placed at its named basic coordinate. -/
theorem basicPoint_single (B : I → J) (r : I) (a : ℚ) :
    basicPoint B (Pi.single r a) = Pi.single (B r) a := by
  funext j
  change (∑ i, if B i = j then Pi.single r a i else 0) = _
  rw [Finset.sum_eq_single r]
  · simp [Pi.single_apply, eq_comm]
  · intro i _ hi
    simp [hi]
  · simp

omit [Fintype J] in
/-- Replacing the name of a zero-valued basic coordinate changes no point. -/
theorem basicPoint_update_zero (B : I → J) (r : I) (c : J) (x : I → ℚ) (hx : x r = 0) :
    basicPoint (Function.update B r c) x = basicPoint B x := by
  funext j
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = r
  · subst i
    simp [hx]
  · simp [Function.update_of_ne hi]

omit [Fintype I] in
/-- The exact row update splits into motion along the column and the entering coordinate. -/
theorem rowStep_decompose (v x : I → ℚ) (r : I) (hp : v r ≠ 0) :
    rowStep v r x = (x + (-(x r / v r)) • v) + Pi.single r (x r / v r) := by
  funext i
  by_cases hi : i = r
  · subst i
    simp only [rowStep, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same]
    field_simp
    ring
  · simp [rowStep, hi]
    ring

variable {A : Matrix I J ℚ} {b : I → ℚ}

omit [Fintype J] in
/-- The constructed point changes by the exact minimum-ratio step, including zero-length pivots. -/
theorem primal_pivot (s : State A b) (r : I) (c : J) (hp : 0 < s.table r c)
    (hmin : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c) :
    primal (pivot s r c hp hmin) =
      primal s + (s.rhs r / s.table r c) • ray s c := by
  change basicPoint (Function.update s.basis r c)
    (rowStep (fun i => s.table i c) r s.rhs) = _
  rw [rowStep_decompose (fun i => s.table i c) s.rhs r (ne_of_gt hp),
    basicPoint_add, basicPoint_single]
  have hz : (s.rhs + (-(s.rhs r / s.table r c)) • (fun i => s.table i c)) r = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [basicPoint_update_zero _ _ _ _ hz, basicPoint_add, basicPoint_smul]
  simp only [Function.update_self, primal, ray]
  have hneg : basicPoint s.basis (fun i => -s.table i c) =
      (-1 : ℚ) • basicPoint s.basis (fun i => s.table i c) :=
    by
      have hv : (-1 : ℚ) • (fun i => s.table i c) = (fun i => -s.table i c) := by
        funext i
        simp
      rw [← hv]
      exact basicPoint_smul s.basis (-1) (fun i => s.table i c)
  rw [hneg]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = c
  · simp [hj]
    ring
  · simp [hj]

/-- The objective change is the ratio times the chosen reduced cost. -/
theorem objective_pivot (s : State A b) (cost : J → ℚ) (r : I) (c : J)
    (hp : 0 < s.table r c)
    (hmin : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c) :
    cost ⬝ᵥ primal (pivot s r c hp hmin) =
      cost ⬝ᵥ primal s + (s.rhs r / s.table r c) * reduced s cost c := by
  rw [primal_pivot, dotProduct_add, dotProduct_smul, ray_cost]
  rfl

/-- Every improving pivot weakly decreases the objective. -/
theorem objective_pivot_le (s : State A b) (cost : J → ℚ) (r : I) (c : J)
    (hp : 0 < s.table r c) (hc : reduced s cost c < 0)
    (hmin : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c) :
    cost ⬝ᵥ primal (pivot s r c hp hmin) ≤ cost ⬝ᵥ primal s := by
  rw [objective_pivot]
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (s.rhs_nonneg r) hp.le) hc.le)

/-- An improving pivot with unchanged objective is degenerate and leaves the whole point fixed. -/
theorem primal_pivot_eq_of_objective_eq (s : State A b) (cost : J → ℚ) (r : I) (c : J)
    (hp : 0 < s.table r c) (hc : reduced s cost c < 0)
    (hmin : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c)
    (he : cost ⬝ᵥ primal (pivot s r c hp hmin) = cost ⬝ᵥ primal s) :
    primal (pivot s r c hp hmin) = primal s := by
  rw [objective_pivot] at he
  have hz : s.rhs r / s.table r c = 0 :=
    (mul_eq_zero.mp (add_eq_left.mp he)).resolve_right (ne_of_lt hc)
  rw [primal_pivot, hz, zero_smul, add_zero]

end RationalFeasibility.Tableau
