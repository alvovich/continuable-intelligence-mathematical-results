import FranklCoatom.Optimality

/-! # The same feasibility law for prescribed unequal block sizes -/

namespace FranklCoatom

open Finset
open scoped BigOperators

/-- The least achievable maximum incidence for prescribed lengths is the average rounded up. -/
theorem prescribed_degree_iff {n m q : ℕ} (positive : 0 < n) (size : Fin m → ℕ)
    (bound : ∀ j, size j ≤ n) :
    (∃ blocks : Fin m → Finset (Fin n), (∀ j, (blocks j).card = size j) ∧
      ∀ x, degree blocks x ≤ q) ↔ (∑ j, size j) ≤ n * q := by
  constructor
  · rintro ⟨blocks, same, degrees⟩
    calc
      ∑ j, size j = ∑ j, (blocks j).card := by simp only [same]
      _ = ∑ x, degree blocks x := (sum_degree_eq_sum_card blocks).symm
      _ ≤ ∑ _x : Fin n, q := sum_le_sum fun x _ ↦ degrees x
      _ = n * q := by simp
  · intro capacity
    exact ⟨variableBlock positive size, variableBlock_card positive size bound,
      variableBlock_degree_le positive size capacity⟩


/-- For prescribed sizes of the three-member fibers, total incidence is the exact criterion. -/
theorem prescribed_certificate_iff {n m : ℕ} (n_pos : 0 < n) (two_le : 2 ≤ m)
    (size : Fin m → ℕ) (bound : ∀ j, 0 < size j ∧ size j < n) :
    (∃ blocks : Fin m → Finset (Fin n), (∀ j, (blocks j).card = size j) ∧
      ∀ x : Fin n, 2 * frequency (family blocks) (Sum.inr x) < (family blocks).card) ↔
      (∑ j, size j) ≤ n * ((m - 1) / 2) := by
  have proper_of_size (blocks : Fin m → Finset (Fin n)) (same : ∀ j, (blocks j).card = size j) :
      ProperBlocks blocks := by
    intro j
    constructor
    · exact card_pos.mp (by rw [same]; exact (bound j).1)
    · intro equal
      have eq := same j
      rw [equal, card_univ, Fintype.card_fin] at eq
      exact (bound j).2.ne eq.symm
  let q := (m - 1) / 2
  have criterion := prescribed_degree_iff (q := q) n_pos size (fun j ↦ (bound j).2.le)
  constructor
  · rintro ⟨blocks, same, minority⟩
    have degrees := (strict_core_iff n_pos two_le (proper_of_size blocks same)).mp minority
    exact criterion.mp ⟨blocks, same, degrees⟩
  · intro capacity
    obtain ⟨blocks, same, degrees⟩ := criterion.mpr capacity
    exact ⟨blocks, same, (strict_core_iff n_pos two_le (proper_of_size blocks same)).mpr degrees⟩

/-- Least cap for total incidence `total`, given a nonempty core of size `n`. -/
def incidenceCeiling (n total : ℕ) : ℕ := (total + n - 1) / n

/-- The arithmetic expression for the ceiling is the exact smallest feasible cap. -/
theorem incidenceCeiling_le_iff {n total q : ℕ} (positive : 0 < n) :
    incidenceCeiling n total ≤ q ↔ total ≤ n * q := by
  unfold incidenceCeiling
  rw [Nat.div_le_iff_le_mul positive, Nat.mul_comm q n]
  omega

/-- The rounded-up average is attained for the prescribed sizes. -/
theorem incidenceCeiling_attained {n m : ℕ} (positive : 0 < n) (size : Fin m → ℕ)
    (bound : ∀ j, size j ≤ n) :
    ∃ blocks : Fin m → Finset (Fin n), (∀ j, (blocks j).card = size j) ∧
      ∀ x, degree blocks x ≤ incidenceCeiling n (∑ j, size j) := by
  apply (prescribed_degree_iff positive size bound).mpr
  exact (incidenceCeiling_le_iff positive).mp le_rfl

/-- Every other uniform bound on the point degrees is at least the rounded-up average. -/
theorem incidenceCeiling_minimal {n m q : ℕ} (positive : 0 < n) (size : Fin m → ℕ)
    (bound : ∀ j, size j ≤ n) {blocks : Fin m → Finset (Fin n)}
    (same : ∀ j, (blocks j).card = size j) (degrees : ∀ x, degree blocks x ≤ q) :
    incidenceCeiling n (∑ j, size j) ≤ q :=
  (incidenceCeiling_le_iff positive).mpr ((prescribed_degree_iff positive size bound).mp
    ⟨blocks, same, degrees⟩)

end FranklCoatom
