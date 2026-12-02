import GuardedReachability.Certificates
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace GuardedReachability

open scoped BigOperators

variable {V A : Type*} [Fintype V] [Fintype A]

/-- Ceil after scaling by one more than the number of vertices. This works
for any real witness of the unit-gap branch inequalities. -/
noncomputable def roundRanks (V : Type*) [Fintype V] (r : A → ℝ) (a : A) : ℕ :=
  ⌈(Fintype.card V + 1 : ℝ) * r a⌉₊

theorem roundRanks_cost {C : Context V A} {F : Selection V A} {r : A → ℝ}
    (hF : F.Valid C) (hr : ∀ a, 0 ≤ r a) :
    let L : ℝ := Fintype.card V + 1
    L * F.cost C r ≤ F.cost C (fun a => roundRanks V r a) ∧
    F.cost C (fun a => roundRanks V r a) ≤ L * F.cost C r + Fintype.card V := by
  classical
  dsimp
  let L : ℝ := Fintype.card V + 1
  have hL : 0 ≤ L := by positivity
  rw [Selection.cost_eq_sum hF, Selection.cost_eq_sum hF, Finset.mul_sum]
  have bounds (v : V) :
      let x := if C.root v = none then (F.label v).elim 0 r else 0
      let y := if C.root v = none then (F.label v).elim 0 (fun a => (roundRanks V r a : ℝ)) else 0
      L * x ≤ y ∧ y ≤ L * x + 1 := by
    dsimp
    by_cases hv : C.root v = none
    · obtain ⟨a, ha, _, _⟩ := (if_pos hv) ▸ hF.1 v
      simp only [hv, if_true, ha, Option.elim_some]
      exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg hL (hr a))).le⟩
    · simp [hv]
  constructor
  · exact Finset.sum_le_sum fun v _ => (bounds v).1
  · calc
      _ ≤ ∑ v, (L * (if C.root v = none then (F.label v).elim 0 r else 0) + 1) :=
        Finset.sum_le_sum fun v _ => (bounds v).2
      _ = _ := by simp [Finset.sum_add_distrib, L]

theorem roundRanks_feasible {C : Context V A} {s : V} {G : Selection V A} {r : A → ℝ}
    (h : Feasible C s G r) :
    Feasible C s G (fun a => roundRanks V r a) := by
  refine ⟨h.1, h.2.1, fun a => Nat.cast_nonneg (roundRanks V r a), ?_⟩
  intro B hB hb
  let L : ℝ := Fintype.card V + 1
  have hL : 0 ≤ L := by positivity
  have hbLower := (roundRanks_cost hB h.2.2.1).1
  have hgUpper := (roundRanks_cost h.1 h.2.2.1).2
  have hgap := mul_le_mul_of_nonneg_left (h.2.2.2 B hB hb) hL
  rw [mul_sub, mul_one] at hgap
  dsimp [L] at hgap
  linarith

end GuardedReachability
