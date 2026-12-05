import Mathlib

/-!
# Subdivided trees that are not e-positive

S. Dahlberg, A. She and S. van Willigenburg (arXiv:1901.02468) conjecture that a tree with a vertex
of degree at least four is not e-positive. `Statement`: if all edges of a tree with at least three
vertices are subdivided once and two leaves are attached at one of its vertices, the resulting tree
is not e-positive. The degree of that vertex grows by two.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset

open Classical in
/-- The chromatic symmetric polynomial in `N` variables: the sum of `∏ x_{κ(v)}` over the proper
colourings `κ` with `N` colours. -/
noncomputable def chromatic {V : Type*} [Fintype V] (G : SimpleGraph V) (N : ℕ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ κ : V → Fin N with ∀ u v, G.Adj u v → κ u ≠ κ v, ∏ v, MvPolynomial.X (κ v)

/-- The graph is e-positive: its chromatic symmetric polynomial is a combination of products of
elementary symmetric polynomials with nonnegative coefficients. -/
def IsEPositive {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ c : (Fintype.card V).Partition → ℝ, (∀ μ, 0 ≤ c μ) ∧
    chromatic G (Fintype.card V) =
      ∑ μ, c μ • MvPolynomial.esymmPart (Fin (Fintype.card V)) ℝ μ

/-- The vertices: the vertices and the edges of the given graph, and two leaves. -/
abbrev Vertex {V : Type*} (G : SimpleGraph V) : Type _ := V ⊕ (G.edgeSet ⊕ Fin 2)

/-- An edge is joined to its ends; the two leaves are joined to `r`. -/
def link {V : Type*} (G : SimpleGraph V) (r : V) : Vertex G → Vertex G → Prop
  | Sum.inl v, Sum.inr (Sum.inl e) => v ∈ (e : Sym2 V)
  | Sum.inl v, Sum.inr (Sum.inr _) => v = r
  | _, _ => False

/-- All edges of `G` are subdivided once and two leaves are attached at `r`. -/
def subdivided {V : Type*} (G : SimpleGraph V) (r : V) : SimpleGraph (Vertex G) :=
  SimpleGraph.fromRel (link G r)

/-- **Subdivided trees with two leaves at a vertex are not e-positive.** -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : V), G.IsTree →
    3 ≤ Fintype.card V → ¬ IsEPositive (subdivided G r)

end SubdividedTrees
