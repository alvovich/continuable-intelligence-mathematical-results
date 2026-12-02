import SparseMomentExtension.RationalFeasibility.TableauReadout
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Mathlib.Data.Prod.Lex

/-!
# Deterministic Bland selectors and one certified simplex decision

Only columns and rows are scanned. The source order is the smallest improving
column; the leaving key is `(rhs / pivot, basic variable index)`. There is no
basis enumeration or iteration cutoff. Termination of the repeated pivot loop
is a separate no-cycling obligation; this total function classifies one state.
-/

namespace RationalFeasibility.Tableau

open Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}

/-- Scan the improving columns and take the smallest index. -/
def entering (s : State A b) (cost : Fin n → ℚ) : Option (Fin n) :=
  ((List.finRange n).filter fun j => decide (reduced s cost j < 0)).argmin id

/-- The source ratio rule breaks ties by the basic variable index. -/
def leavingKey (s : State A b) (c : Fin n) (r : Fin m) : ℚ ×ₗ Fin n :=
  toLex (s.rhs r / s.table r c, s.basis r)

/-- A linear row scan chooses the least ratio and the Bland tie key. -/
def leaving (s : State A b) (c : Fin n) : Option (Fin m) :=
  ((List.finRange m).filter fun i => decide (0 < s.table i c)).argmin (leavingKey s c)

/-- No entering index means every reduced cost is nonnegative. -/
theorem entering_none (s : State A b) (cost : Fin n → ℚ) (h : entering s cost = none) :
    ∀ j, 0 ≤ reduced s cost j := by
  have hz := List.argmin_eq_none.mp h
  intro j
  by_contra hj
  have hm : j ∈ (List.finRange n).filter (fun j => decide (reduced s cost j < 0)) := by
    simp [lt_of_not_ge hj]
  rw [hz] at hm
  simp at hm

/-- The chosen entering index is negative and is the smallest such index. -/
theorem entering_some (s : State A b) (cost : Fin n → ℚ) (c : Fin n)
    (h : entering s cost = some c) :
    reduced s cost c < 0 ∧ ∀ j, reduced s cost j < 0 → c ≤ j := by
  have hm := List.argmin_mem h
  refine ⟨by simpa using hm, ?_⟩
  intro j hj
  exact List.le_of_mem_argmin (by simp [hj]) h

/-- No leaving index means that the selected column gives an unbounded ray. -/
theorem leaving_none (s : State A b) (c : Fin n) (h : leaving s c = none) :
    ∀ i, s.table i c ≤ 0 := by
  have hz := List.argmin_eq_none.mp h
  intro i
  by_contra hi
  have hm : i ∈ (List.finRange m).filter (fun i => decide (0 < s.table i c)) := by
    simp [lt_of_not_ge hi]
  rw [hz] at hm
  simp at hm

/-- The chosen row satisfies the ratio test and the exact source tie rule. -/
theorem leaving_some (s : State A b) (c : Fin n) (r : Fin m)
    (h : leaving s c = some r) :
    0 < s.table r c ∧
      ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c ∧
        (s.rhs r / s.table r c = s.rhs i / s.table i c → s.basis r ≤ s.basis i) := by
  have hm := List.argmin_mem h
  refine ⟨by simpa using hm, ?_⟩
  intro i hi
  have hk : leavingKey s c r ≤ leavingKey s c i :=
    List.le_of_mem_argmin (by simp [hi]) h
  exact Prod.Lex.toLex_le_toLex'.mp hk

/-- Every state has one of the two proved terminal certificates or a proved legal next pivot. -/
inductive Decision (s : State A b) (cost : Fin n → ℚ)
  | optimal (nonnegative : ∀ j, 0 ≤ reduced s cost j)
  | unbounded (c : Fin n) (improving : reduced s cost c < 0)
      (nonpositive : ∀ i, s.table i c ≤ 0)
  | advance (r : Fin m) (c : Fin n) (improving : reduced s cost c < 0)
      (positive : 0 < s.table r c)
      (ratio : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c)
      (enter_min : ∀ j, reduced s cost j < 0 → c ≤ j)
      (leave_tie : ∀ i, 0 < s.table i c →
        s.rhs r / s.table r c = s.rhs i / s.table i c → s.basis r ≤ s.basis i)

/-- Executable all-admissible source branch selection with proof-carrying outcomes. -/
def decideStep (s : State A b) (cost : Fin n → ℚ) : Decision s cost :=
  match hc : entering s cost with
  | none => .optimal (entering_none s cost hc)
  | some c =>
    match hr : leaving s c with
    | none => .unbounded c (entering_some s cost c hc).1 (leaving_none s c hr)
    | some r => .advance r c (entering_some s cost c hc).1 (leaving_some s c r hr).1
        (fun i hi => ((leaving_some s c r hr).2 i hi).1) (entering_some s cost c hc).2
        (fun i hi => ((leaving_some s c r hr).2 i hi).2)

/-- A canonical tableau names distinct basic variables. -/
theorem basis_injective (s : State A b) : Function.Injective s.basis := by
  intro i j hij
  by_contra hne
  have h1 := s.canonical i i
  have h0 := s.canonical i j
  rw [hij] at h1
  simp [hne] at h0
  simp only [ite_true] at h1
  linarith

/-- Basic variables have zero reduced cost, so an explicit skip of basic columns is redundant. -/
theorem reduced_basis (s : State A b) (cost : Fin n → ℚ) (i : Fin m) :
    reduced s cost (s.basis i) = 0 := by
  simp [reduced, Matrix.vecMul, dotProduct, s.canonical]

/-- In particular, the selected improving column never names a current basic variable. -/
theorem entering_nonbasic (s : State A b) (cost : Fin n → ℚ) (c : Fin n)
    (h : entering s cost = some c) : ∀ i, s.basis i ≠ c := by
  intro i hi
  have hc := (entering_some s cost c h).1
  rw [← hi, reduced_basis] at hc
  exact (lt_irrefl 0) hc

/-- Materialize the next invariant-preserving state exactly when the decision is a pivot. -/
def Decision.next? {s : State A b} {cost : Fin n → ℚ} : Decision s cost → Option (State A b)
  | .optimal _ => none
  | .unbounded _ _ _ => none
  | .advance r c _ hp hmin _ _ => some (pivot s r c hp hmin)

end RationalFeasibility.Tableau
