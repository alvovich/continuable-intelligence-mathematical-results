import SparseMomentExtension.RationalFeasibility.BlandTrace
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.WellFounded

/-!
# A terminating exact Bland loop from a feasible canonical tableau

No fuel or iteration cutoff is supplied. The well-founded relation is the actual
pair of deterministic selectors followed by the shared pivot. An infinite run
would repeat one of finitely many ordered bases, contradicting `no_closed_trace`.
The result carries the exact standard-form optimal pair or improving ray.
-/

namespace RationalFeasibility.Tableau

open Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}

/-- The actual deterministic successor relation, oriented for well-founded recursion. -/
def Next (cost : Fin n → ℚ) (t s : State A b) : Prop :=
  ∃ r c, ∃ (_hc : entering s cost = some c) (hr : leaving s c = some r),
    t = pivot s r c (leaving_some s c r hr).1
      (fun i hi => ((leaving_some s c r hr).2 i hi).1)

/-- Bland's loop terminates even when some or all pivots are degenerate. -/
theorem next_wellFounded (cost : Fin n → ℚ) : WellFounded (Next (A := A) (b := b) cost) := by
  classical
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  simp only [Next] at hf
  choose R C hc hr hn using hf
  have hclosed : ∀ i j, i < j → (f i).basis = (f j).basis → False := by
    intro i j hij hB
    apply no_closed_trace (fun k => f (i + k)) cost (fun k => R (i + k))
      (fun k => C (i + k)) (j - i)
      (fun k _ => hc (i + k)) (fun k _ => hr (i + k))
      (fun k _ => by simpa [Nat.add_assoc] using hn (i + k)) (by omega)
    simpa [Nat.add_sub_of_le hij.le] using hB
  obtain ⟨i, j, hij, hB⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => (f k).basis)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hclosed i j h hB
  · exact hclosed j i h hB.symm

/-- Exact standard-form output, obtained from an actual terminal tableau. -/
inductive Outcome (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (cost : Fin n → ℚ)
  | optimal (x : Fin n → ℚ) (y : Fin m → ℚ)
      (primal_eq : A *ᵥ x = b) (primal_nonneg : ∀ j, 0 ≤ x j)
      (dual_le : ∀ j, (y ᵥ* A) j ≤ cost j) (matched : cost ⬝ᵥ x = y ⬝ᵥ b)
  | unbounded (x d : Fin n → ℚ)
      (primal_eq : A *ᵥ x = b) (primal_nonneg : ∀ j, 0 ≤ x j)
      (kernel : A *ᵥ d = 0) (direction_nonneg : ∀ j, 0 ≤ d j)
      (improving : cost ⬝ᵥ d < 0)

/-- Materialize each numeric field before the next pivot, avoiding nested tableau closures. -/
def State.materialize (s : State A b) : State A b :=
  let T := Vector.ofFn (fun i => Vector.ofFn (s.table i))
  let rhs := Vector.ofFn s.rhs
  let B := Vector.ofFn s.basis
  let U := Vector.ofFn (fun i => Vector.ofFn (s.transform i))
  { table := fun i j => T[i.val][j.val]
    rhs := fun i => rhs[i.val]
    basis := fun i => B[i.val]
    transform := fun i j => U[i.val][j.val]
    table_eq := by simpa [T, U] using s.table_eq
    rhs_eq := by simpa [rhs, U] using s.rhs_eq
    transform_injective := by simpa [U] using s.transform_injective
    canonical := by simpa [T, B] using s.canonical
    rhs_nonneg := by simpa [rhs] using s.rhs_nonneg }

/-- Tabulation changes the representation but not any state field or certificate. -/
theorem State.materialize_eq (s : State A b) : s.materialize = s := by
  cases s
  simp [State.materialize]

/-- Preserve the terminal dictionary for Phase-I/II assembly and extract certificates separately. -/
inductive Terminal (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (cost : Fin n → ℚ)
  | optimal (state : State A b) (nonnegative : ∀ j, 0 ≤ reduced state cost j)
  | unbounded (state : State A b) (c : Fin n) (improving : reduced state cost c < 0)
      (nonpositive : ∀ i, state.table i c ≤ 0)

/-- The complete source Bland loop, retaining its final feasible tableau. -/
def runTableau (cost : Fin n → ℚ) : State A b → Terminal A b cost :=
  WellFounded.fix (next_wellFounded cost) (fun s previous =>
    match hc : entering s cost with
    | none => .optimal s (entering_none s cost hc)
    | some c =>
      match hr : leaving s c with
      | none => .unbounded s c (entering_some s cost c hc).1 (leaving_none s c hr)
      | some r =>
        let t := (pivot s r c (leaving_some s c r hr).1
          (fun i hi => ((leaving_some s c r hr).2 i hi).1)).materialize
        previous t ⟨r, c, hc, hr, State.materialize_eq _⟩)

/-- Run the source Bland selectors to completion and extract an exact certificate. -/
def run (cost : Fin n → ℚ) (s : State A b) : Outcome A b cost :=
  match runTableau cost s.materialize with
  | .optimal t hstop =>
    let h := optimal_readout t cost hstop
    .optimal (primal t) (dual t cost) h.1 h.2.1 h.2.2.1 h.2.2.2.1
  | .unbounded t c hc hcol =>
    let h := improving_ray t cost c hc hcol
    .unbounded (primal t) (ray t c) (primal_feasible t).1 (primal_feasible t).2
      h.1 h.2.1 h.2.2.1

end RationalFeasibility.Tableau
