import Mathlib

/-!
# Token sliding of `k`-path vertex covers on trees: the quadratic question

A `k`-path vertex cover (`k`-PVC) of a graph is a set of vertices that meets every path on `k`
vertices. One slide moves one token along one edge to an empty vertex, and the sets before and after
it are `k`-PVCs. The question is whether, for every fixed `k ≥ 3`, a quadratic number of slides
suffices between any two reachable `k`-PVCs of a tree.
-/

set_option autoImplicit false

namespace TreeSlides

variable {V : Type}

/-- `S` meets every path on exactly `k` vertices. -/
def IsPVC (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length + 1 = k → ∃ x ∈ p.support, x ∈ S

/-- One slide: a token moves along an edge to an empty vertex; both sets are `k`-PVCs. -/
def Slide [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (S T : Finset V) : Prop :=
  IsPVC G k S ∧ IsPVC G k T ∧ ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S ∧ T = insert v (S.erase u)

/-- `Route G k m S T`: a sequence of exactly `m` slides from the `k`-PVC `S` to the `k`-PVC `T`. -/
inductive Route [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : ℕ → Finset V → Finset V → Prop
  | nil {S : Finset V} : IsPVC G k S → Route G k 0 S S
  | cons {m : ℕ} {S T U : Finset V} : Slide G k S T → Route G k m T U → Route G k (m + 1) S U

/-- `Y` is reachable from `X` by slides. -/
def Reachable [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (X Y : Finset V) : Prop :=
  ∃ m, Route G k m X Y

/-- For the fixed `k`, a quadratic number of slides suffices: some `C` is such that any two
reachable `k`-PVCs of any tree on `n` vertices are joined by at most `C * n ^ 2` slides. -/
def QuadraticSuffices (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ X Y : Finset V, Reachable G k X Y →
      ∃ m, m ≤ C * Fintype.card V ^ 2 ∧ Route G k m X Y

/-- For every fixed `k ≥ 3` a quadratic number of slides does not suffice on trees. -/
def Statement : Prop := ∀ k : ℕ, 3 ≤ k → ¬ QuadraticSuffices k

/-- For every `k ≥ 3` and `p ≥ 1` there are a tree on at most `34 * k * p` vertices and two
reachable `k`-PVCs of it such that every sequence of slides between them has at least `p ^ 3`
slides. -/
def StatementCubic : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ p : ℕ, 1 ≤ p → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (X Y : Finset V), G.IsTree ∧ Fintype.card V ≤ 34 * k * p ∧
      Reachable G k X Y ∧ ∀ m, Route G k m X Y → p ^ 3 ≤ m

/-- Every reachable pair of `k`-PVCs of every tree on `n` vertices, for every `k ≥ 2`, is joined by
at most `C * n ^ d` slides. -/
def TreeBound (C d : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ X Y : Finset V, Reachable G k X Y → ∃ m, m ≤ C * Fintype.card V ^ d ∧ Route G k m X Y

/-- A cubic number of slides suffices on all trees, with one constant for all `k ≥ 2`. -/
def StatementUpper : Prop := TreeBound 18 3

end TreeSlides
