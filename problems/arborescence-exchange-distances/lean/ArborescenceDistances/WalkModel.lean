import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace TokenSlidingDistances

universe u

/-- An exact-cost walk in a graph whose edge relation records natural-number weights. -/
inductive Walk {V : Type u} (edge : ℕ → V → V → Prop) : ℕ → V → V → Prop
  | nil (x : V) : Walk edge 0 x x
  | cons {a b : ℕ} {x y z : V} : edge a x y → Walk edge b y z → Walk edge (a + b) x z

theorem Walk.append {V : Type u} {edge : ℕ → V → V → Prop}
    {a b : ℕ} {x y z : V} (p : Walk edge a x y) (q : Walk edge b y z) :
    Walk edge (a + b) x z := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa only [Nat.add_assoc] using Walk.cons h (ih q)

theorem Walk.map {V W : Type u} {e : ℕ → V → V → Prop} {f : ℕ → W → W → Prop}
    {n : ℕ} {x y : V} (p : Walk e n x y) (g : V → W)
    (hg : ∀ {w x y}, e w x y → f w (g x) (g y)) : Walk f n (g x) (g y) := by
  induction p with
  | nil => exact Walk.nil _
  | cons h _ ih => exact Walk.cons (hg h) ih

theorem Walk.reverse {V : Type u} {edge : ℕ → V → V → Prop}
    {n : ℕ} {x y : V} (p : Walk edge n x y)
    (hs : ∀ {w x y}, edge w x y → edge w y x) : Walk edge n y x := by
  induction p with
  | nil => exact Walk.nil _
  | @cons a b x y z h p ih =>
    have q := ih.append (Walk.cons (hs h) (Walk.nil x))
    simpa only [Nat.add_zero, Nat.add_comm b a] using q

/-- A walk of length `n` exists and every walk with the same endpoints has length at least `n`. -/
def ExactDistance {V : Type u} (edge : ℕ → V → V → Prop) (x y : V) (n : ℕ) : Prop :=
  Walk edge n x y ∧ ∀ m, Walk edge m x y → n ≤ m

end TokenSlidingDistances
