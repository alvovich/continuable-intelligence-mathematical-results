import Mathlib

set_option autoImplicit false

/-!
# Minimality and observability of fixed switched linear systems

A fixed switched linear system consists of linear systems `0, …, l`, jump maps and switching times
`t 1 < … < t l`. The system `k` is active on `[t k, t (k + 1))`, the first one from `-∞` and the
last one up to `∞`, and the initial state is arbitrary. A realization of it is a system with the
same switching times and the same set of input-output pairs; it is minimal when the dimension of
each of its linear systems is the least one among all realizations.

The statement refutes both directions of the conjecture that a realization is minimal if and only if
all systems obtained by removing the first linear systems are observable.
-/

namespace SwitchedObservability

open Filter Topology

/-- Coefficients of a fixed switched linear system with `p` inputs and `q` outputs: in mode `k`,
`x' = A k x + B k u`, `y = C k x + D k u`, and `J k` is the jump map from mode `k` to mode `k + 1`.
Only the modes `0, …, l` of a system with `l` switches play a role. -/
structure System (p q : ℕ) where
  /-- the dimensions -/
  n : ℕ → ℕ
  /-- the state matrices -/
  A : ∀ k, (Fin (n k) → ℝ) →L[ℝ] (Fin (n k) → ℝ)
  /-- the input matrices -/
  B : ∀ k, (Fin p → ℝ) →L[ℝ] (Fin (n k) → ℝ)
  /-- the output matrices -/
  C : ∀ k, (Fin (n k) → ℝ) →L[ℝ] (Fin q → ℝ)
  /-- the feedthrough matrices -/
  D : ∀ _ : ℕ, (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)
  /-- the jump maps -/
  J : ∀ k, (Fin (n k) → ℝ) →L[ℝ] (Fin (n (k + 1)) → ℝ)

/-- The times at which mode `k` is active, when there are `l` switches at `t 1, …, t l`. -/
def active (l : ℕ) (t : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  {r | (0 < k → t k ≤ r) ∧ (k < l → r < t (k + 1))}

/-- Piecewise continuous functions: continuous from the right with limits from the left, and every
bounded interval contains only finitely many points of discontinuity. -/
def PiecewiseContinuous {E : Type*} [TopologicalSpace E] (u : ℝ → E) : Prop :=
  (∀ r, ContinuousWithinAt u (Set.Ici r) r) ∧ (∀ r, ∃ L, Tendsto u (𝓝[<] r) (𝓝 L)) ∧
    ∀ a b, {r ∈ Set.Icc a b | ¬ ContinuousAt u r}.Finite

namespace System

variable {p q : ℕ} (S : System p q)

/-- The solution of mode `k` at time `b` with the value `x` at time `a`. -/
noncomputable def flow (k : ℕ) (a b : ℝ) (x : Fin (S.n k) → ℝ) (u : ℝ → Fin p → ℝ) :
    Fin (S.n k) → ℝ :=
  NormedSpace.exp ((b - a) • S.A k) x +
    ∫ r in a..b, NormedSpace.exp ((b - r) • S.A k) (S.B k (u r))

/-- `(u, x, y)` is a solution: `x k` solves mode `k` where it is active, the jumps are respected,
and `y` is the output. -/
def IsSolution (l : ℕ) (t : ℕ → ℝ) (u : ℝ → Fin p → ℝ) (x : ∀ k, ℝ → Fin (S.n k) → ℝ)
    (y : ℝ → Fin q → ℝ) : Prop :=
  PiecewiseContinuous u ∧
  (∀ k ≤ l, ∀ a ∈ active l t k, ∀ b ∈ active l t k, a ≤ b → x k b = S.flow k a b (x k a) u) ∧
  (∀ k < l, ∀ a ∈ active l t k, x (k + 1) (t (k + 1)) = S.J k (S.flow k a (t (k + 1)) (x k a) u)) ∧
  ∀ k ≤ l, ∀ r ∈ active l t k, y r = S.C k (x k r) + S.D k (u r)

/-- The set of input-output pairs. -/
def behaviour (l : ℕ) (t : ℕ → ℝ) : Set ((ℝ → Fin p → ℝ) × (ℝ → Fin q → ℝ)) :=
  {uy | ∃ x, S.IsSolution l t uy.1 x uy.2}

/-- `S'` is a fixed switched realization of `S`: the same switching times and the same input-output
pairs. -/
def IsRealization (l : ℕ) (t : ℕ → ℝ) (S' : System p q) : Prop :=
  S'.behaviour l t = S.behaviour l t

/-- `S'` is a minimal fixed switched realization of `S`: the dimension of each linear system is the
least one. -/
def IsMinimalRealization (l : ℕ) (t : ℕ → ℝ) (S' : System p q) : Prop :=
  S.IsRealization l t S' ∧
    ∀ S'' : System p q, S.IsRealization l t S'' → ∀ k ≤ l, S'.n k ≤ S''.n k

/-- Solutions with the same input and output have the same states. -/
def IsObservable (l : ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ u x x' y, S.IsSolution l t u x y → S.IsSolution l t u x' y →
    ∀ k ≤ l, ∀ r ∈ active l t k, x k r = x' k r

/-- The system without its first `i` linear systems. -/
def tail (i : ℕ) : System p q where
  n k := S.n (i + k)
  A k := S.A (i + k)
  B k := S.B (i + k)
  C k := S.C (i + k)
  D k := S.D (i + k)
  J k := S.J (i + k)

/-- The system without its first `i` linear systems is observable. -/
def TailObservable (l : ℕ) (t : ℕ → ℝ) (i : ℕ) : Prop :=
  (S.tail i).IsObservable (l - i) fun k => t (i + k)

end System

/-- Both directions of the conjecture fail: there is a minimal realization for which some system
obtained by removing first linear systems is not observable, and a realization that is not minimal
although all these systems are observable. -/
def Statement : Prop :=
  (∃ (p q l : ℕ) (t : ℕ → ℝ) (S S' : System p q), StrictMono t ∧ S.IsMinimalRealization l t S' ∧
    ∃ i < l, ¬ S'.TailObservable l t i) ∧
  ∃ (p q l : ℕ) (t : ℕ → ℝ) (S S' : System p q), StrictMono t ∧ S.IsRealization l t S' ∧
    (∀ i ≤ l, S'.TailObservable l t i) ∧ ¬ S.IsMinimalRealization l t S'

end SwitchedObservability
