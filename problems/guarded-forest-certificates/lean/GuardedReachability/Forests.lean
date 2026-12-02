import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate

namespace GuardedReachability

open scoped BigOperators

/-- The effective graph after the finite controller update, support, and absorbing
root classification have been fixed. A root marked true is a goal root. -/
structure Context (V A : Type*) where
  root : V → Option Bool
  enabled : A → Prop
  transition : V → A → V → ℝ

/-- At each nonroot, choose one successor and one action label. Roots have a
fixed successor and carry no action label. -/
structure Selection (V A : Type*) where
  next : V → V
  label : V → Option A

namespace Selection

variable {V A : Type*}

/-- Every chosen path eventually reaches a root, and every chosen edge is
justified by an enabled action with positive transition weight. -/
def Valid (C : Context V A) (F : Selection V A) : Prop :=
  (∀ v, if C.root v = none then
    ∃ a, F.label v = some a ∧ C.enabled a ∧ 0 < C.transition v a (F.next v)
  else F.next v = v ∧ F.label v = none) ∧
  ∀ v, ∃ n : ℕ, C.root ((F.next^[n]) v) ≠ none

def Drains (C : Context V A) (F : Selection V A) (s : V) (good : Bool) : Prop :=
  ∃ n : ℕ, C.root ((F.next^[n]) s) = some good

theorem fixed_at_root {C : Context V A} {F : Selection V A} (hF : F.Valid C)
    {v : V} (hv : C.root v ≠ none) : F.next v = v :=
  ((if_neg hv) ▸ hF.1 v).1

theorem drains_exclusive {C : Context V A} {F : Selection V A} {s : V}
    (hF : F.Valid C) (hG : F.Drains C s true) (hB : F.Drains C s false) : False := by
  obtain ⟨i, hi⟩ := hG
  obtain ⟨j, hj⟩ := hB
  have stay {n : ℕ} (hn : C.root ((F.next^[n]) s) ≠ none) (k : ℕ) :
      (F.next^[k + n]) s = (F.next^[n]) s := by
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed (fixed_at_root hF hn) k
  rcases le_total i j with hij | hji
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_comm i k, stay (by simp [hi]) k, hi] at hj
    simp at hj
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [Nat.add_comm j k, stay (by simp [hj]) k, hj] at hi
    simp at hi

theorem drains_one {C : Context V A} {F : Selection V A} (hF : F.Valid C) (s : V) :
    F.Drains C s true ∨ F.Drains C s false := by
  obtain ⟨n, hn⟩ := hF.2 s
  cases h : C.root ((F.next^[n]) s) with
  | none => exact False.elim (hn h)
  | some b =>
    cases b with
    | false => exact Or.inr ⟨n, h⟩
    | true => exact Or.inl ⟨n, h⟩

variable [Fintype V]

/-- The number of nonroot edges that use label a. -/
noncomputable def count (F : Selection V A) (C : Context V A) (a : A) : ℕ :=
  letI := Classical.decEq A
  (Finset.univ.filter fun v => C.root v = none ∧ F.label v = some a).card

variable [Fintype A]

/-- Dot product of the label-count vector with the rank vector. -/
noncomputable def cost (F : Selection V A) (C : Context V A) (r : A → ℝ) : ℝ :=
  ∑ a, (F.count C a : ℝ) * r a

theorem cost_eq_sum {F : Selection V A} {C : Context V A} {r : A → ℝ}
    (hF : F.Valid C) :
    F.cost C r = ∑ v, if C.root v = none then (F.label v).elim 0 r else 0 := by
  classical
  simp only [cost, count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs with hv
  · obtain ⟨a, ha, _, _⟩ := (if_pos hv) ▸ hF.1 v
    simp [hv, ha]
  · simp [hv]

end Selection

end GuardedReachability
