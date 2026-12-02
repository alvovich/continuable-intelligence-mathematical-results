import SparseMomentExtension.RationalFeasibility.BlandProgress

/-!
# The largest-changing-variable obstruction for Bland's rule

Two dictionaries at the same primal point cannot have the Bland entering/leaving
pattern required of a cycle at its greatest changing variable. This is the
algebraic core of the no-cycling argument; finite-trace extraction remains separate.
-/

namespace RationalFeasibility.Tableau

open scoped BigOperators
open Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}

/-- Membership of a coordinate in the current basis. -/
def IsBasic (s : State A b) (j : Fin n) : Prop := ∃ i, s.basis i = j

/-- A canonical basic coordinate reads the corresponding right side. -/
theorem primal_basic (s : State A b) (i : Fin m) : primal s (s.basis i) = s.rhs i := by
  simp [primal, basicPoint, (basis_injective s).eq_iff]

/-- A nonbasic coordinate of the constructed point is zero. -/
theorem primal_nonbasic (s : State A b) (j : Fin n) (hj : ¬ IsBasic s j) :
    primal s j = 0 := by
  simp only [IsBasic, not_exists] at hj
  simp [primal, basicPoint, hj]

/-- An entering ray has only its unit entering coordinate outside the old basis. -/
theorem ray_nonbasic (s : State A b) (c j : Fin n) (hj : ¬ IsBasic s j) :
    ray s c j = (Pi.single c (1 : ℚ) : Fin n → ℚ) j := by
  simp only [IsBasic, not_exists] at hj
  simp [ray, basicPoint, hj]

/-- At a basic coordinate, an admissible entering ray is minus the entering column. -/
theorem ray_basic (s : State A b) (c : Fin n) (hc : ∀ i, s.basis i ≠ c) (i : Fin m) :
    ray s c (s.basis i) = -s.table i c := by
  simp [ray, basicPoint, (basis_injective s).eq_iff, hc i]

/-- Original-coordinate feasibility evaluates in every tracked tableau. -/
theorem table_primal (s t : State A b) : s.table *ᵥ primal t = s.rhs := by
  calc
    s.table *ᵥ primal t = s.transform *ᵥ (A *ᵥ primal t) := by
      rw [s.table_eq, Matrix.mulVec_mulVec]
    _ = s.transform *ᵥ b := congrArg s.transform.mulVec (primal_feasible t).1
    _ = s.rhs := s.rhs_eq.symm

/-- Repeating the same ordered basis necessarily repeats the primal point. -/
theorem primal_eq_of_basis_eq (s t : State A b) (hB : s.basis = t.basis) :
    primal s = primal t := by
  have ht : s.table *ᵥ primal t = t.rhs := by
    change s.table *ᵥ basicPoint t.basis t.rhs = t.rhs
    rw [← hB]
    exact basicPoint_solves s.table s.basis t.rhs s.canonical
  have hb : s.rhs = t.rhs := (table_primal s t).symm.trans ht
  simp only [primal, hB, hb]

/-- A kernel direction has the same slope under any tableau's reduced costs. -/
theorem reduced_ray (s t : State A b) (cost : Fin n → ℚ) (c : Fin n) :
    reduced t cost ⬝ᵥ ray s c = cost ⬝ᵥ ray s c := by
  rw [reduced_eq, sub_dotProduct, ← Matrix.dotProduct_mulVec, ray_kernel,
    dotProduct_zero, sub_zero]

/-- Below the leaving basic index, a variable absent from an equal-point dictionary
cannot have a negative ray component without violating Bland's ratio tie rule. -/
theorem ray_nonneg_below (s t : State A b) (cost : Fin n → ℚ) (r : Fin m) (c j : Fin n)
    (hc : entering s cost = some c) (hr : leaving s c = some r)
    (hpoint : primal s = primal t) (hjt : ¬ IsBasic t j) (hj : j < s.basis r) :
    0 ≤ ray s c j := by
  by_cases hjs : IsBasic s j
  · obtain ⟨i, hi⟩ := hjs
    have hz : s.rhs i = 0 := by
      calc
        s.rhs i = primal s j := by rw [← hi, primal_basic]
        _ = primal t j := congrFun hpoint j
        _ = 0 := primal_nonbasic t j hjt
    have hcol : s.table i c ≤ 0 := by
      by_contra hn
      have hip : 0 < s.table i c := lt_of_not_ge hn
      have hratio := (leaving_some s c r hr).2 i hip
      have hzratio : s.rhs i / s.table i c = 0 := by rw [hz, zero_div]
      have hrnonneg : 0 ≤ s.rhs r / s.table r c :=
        div_nonneg (s.rhs_nonneg r) (leaving_some s c r hr).1.le
      have heq : s.rhs r / s.table r c = s.rhs i / s.table i c := by
        rw [hzratio] at hratio ⊢
        exact le_antisymm hratio.1 hrnonneg
      have hle := hratio.2 heq
      rw [hi] at hle
      exact (not_le_of_gt hj) hle
    rw [← hi, ray_basic s c (entering_nonbasic s cost c hc)]
    exact neg_nonneg.mpr hcol
  · rw [ray_nonbasic s c j hjs]
    by_cases hjc : j = c <;> simp [hjc]

/-- The local configuration forced by a greatest fickle variable is impossible. -/
theorem greatest_change_impossible (s t : State A b) (cost : Fin n → ℚ)
    (r : Fin m) (c : Fin n)
    (hc : entering s cost = some c) (hr : leaving s c = some r)
    (ht : entering t cost = some (s.basis r))
    (hpoint : primal s = primal t) (hlt : c < s.basis r)
    (hhigher : ∀ j, s.basis r < j → (IsBasic s j ↔ IsBasic t j)) : False := by
  have hslope : cost ⬝ᵥ ray s c < 0 :=
    (ray_cost s cost c).trans_lt (entering_some s cost c hc).1
  have hnonneg : 0 ≤ reduced t cost ⬝ᵥ ray s c := by
    apply Finset.sum_nonneg
    intro j _
    by_cases hjt : IsBasic t j
    · obtain ⟨i, hi⟩ := hjt
      rw [← hi, reduced_basis, zero_mul]
    · rcases lt_trichotomy j (s.basis r) with hj | hj | hj
      · have hred : 0 ≤ reduced t cost j := by
          by_contra hn
          have hle := (entering_some t cost (s.basis r) ht).2 j (lt_of_not_ge hn)
          exact (not_le_of_gt hj) hle
        exact mul_nonneg hred (ray_nonneg_below s t cost r c j hc hr hpoint hjt hj)
      · subst j
        rw [ray_basic s c (entering_nonbasic s cost c hc)]
        exact mul_nonneg_of_nonpos_of_nonpos (entering_some t cost (s.basis r) ht).1.le
          (neg_nonpos.mpr (leaving_some s c r hr).1.le)
      · have hjs : ¬ IsBasic s j := fun h => hjt ((hhigher j hj).mp h)
        rw [ray_nonbasic s c j hjs, Pi.single_eq_of_ne (ne_of_gt (hlt.trans hj)), mul_zero]
  rw [reduced_ray] at hnonneg
  exact (not_lt_of_ge hnonneg) hslope

end RationalFeasibility.Tableau
