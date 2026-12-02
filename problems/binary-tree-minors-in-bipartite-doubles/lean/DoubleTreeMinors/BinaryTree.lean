import DoubleTreeMinors.Tar
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # The actual complete binary tree, indexed by its edge-height -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Binary

/-- Vertices at height h, with a separate root and two labeled copies of the lower tree. -/
abbrev Node : ℕ → Type :=
  Nat.rec PUnit fun _ smaller => Option (Bool × smaller)

instance (h : ℕ) : Fintype (Node h) :=
  Nat.rec (motive := fun h => Fintype (Node h)) (inferInstanceAs (Fintype PUnit))
    (fun j smaller => let : Fintype (Node j) := smaller; inferInstance) h

instance (h : ℕ) : DecidableEq (Node h) :=
  Nat.rec (motive := fun h => DecidableEq (Node h)) (inferInstanceAs (DecidableEq PUnit))
    (fun j smaller => let : DecidableEq (Node j) := smaller; inferInstance) h

/-- The original root. -/
def root (h : ℕ) : Node h :=
  Nat.rec (motive := fun h => Node h) PUnit.unit (fun _ _ => none) h

instance (h : ℕ) : Nonempty (Node h) := ⟨root h⟩

/-- One of the two actual child embeddings. -/
def child {h : ℕ} (b : Bool) (x : Node h) : Node (h + 1) := some (b, x)

private def graftAdj {X : Type*} (G : SimpleGraph X) (r : X) :
    Option (Bool × X) → Option (Bool × X) → Prop
  | none, none => False
  | none, some (_, v) => v = r
  | some (_, u), none => u = r
  | some (i, u), some (j, v) => i = j ∧ G.Adj u v

private def graft {X : Type*} (G : SimpleGraph X) (r : X) : SimpleGraph (Option (Bool × X)) where
  Adj := graftAdj G r
  symm := ⟨by
    intro x y h
    rcases x with _ | ⟨i, x⟩ <;> rcases y with _ | ⟨j, y⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x e
    rcases x with _ | ⟨i, x⟩
    · exact e
    · exact G.loopless.irrefl _ e.2⟩

/-- The simple graph of a complete binary tree, with edges to each child. -/
def tree (h : ℕ) : SimpleGraph (Node h) :=
  Nat.rec (motive := fun h => SimpleGraph (Node h)) ⊥ (fun j G => graft G (root j)) h

@[simp] theorem child_inj {h : ℕ} {i j : Bool} {u v : Node h} :
    child i u = child j v ↔ i = j ∧ u = v := by simp [child]

@[simp] theorem child_ne_root {h : ℕ} (i : Bool) (u : Node h) : child i u ≠ root (h + 1) := by
  simp [child, root]

@[simp] theorem adj_root_child {h : ℕ} (i : Bool) (u : Node h) :
    (tree (h + 1)).Adj (root (h + 1)) (child i u) ↔ u = root h := Iff.rfl

@[simp] theorem adj_child_child {h : ℕ} {i j : Bool} {u v : Node h} :
    (tree (h + 1)).Adj (child i u) (child j v) ↔ i = j ∧ (tree h).Adj u v := Iff.rfl

def childEmbedding {h : ℕ} (b : Bool) : tree h ↪g tree (h + 1) where
  toFun := child b
  inj' := fun _ _ h => (child_inj.mp h).2
  map_rel_iff' := by
    intro u v
    exact (adj_child_child (i := b) (j := b)).trans ⟨And.right, fun h => ⟨rfl, h⟩⟩

@[simp] theorem childEmbedding_apply {h : ℕ} (i : Bool) (x : Node h) :
    (childEmbedding (h := h) i).toEmbedding x = child i x := rfl

/-- A walk from the root, staying within the selected branch after its first edge. -/
def fromRoot (h : ℕ) : ∀ x : Node h, (tree h).Walk (root h) x :=
  Nat.rec (motive := fun h => ∀ x : Node h, (tree h).Walk (root h) x)
    (fun x => (Walk.nil : (tree 0).Walk (root 0) (root 0)).copy rfl (Subsingleton.elim _ x))
    (fun j recurse =>
      fun
      | none => Walk.nil
      | some (i, x) => Walk.cons ((adj_root_child i (root j)).mpr rfl)
          ((recurse x).map (childEmbedding i).toHom)) h

theorem connected (h : ℕ) : (tree h).Connected := by
  apply (SimpleGraph.connected_iff _).mpr
  exact ⟨fun u v => ⟨(fromRoot h u).reverse.append (fromRoot h v)⟩, inferInstance⟩

/-- Depth parity, relative to the top root. -/
def oddDepth (h : ℕ) : Node h → Bool :=
  Nat.rec (motive := fun h => Node h → Bool) (fun _ => false)
    (fun _ recurse =>
      fun
      | none => false
      | some (_, x) => !recurse x) h

@[simp] theorem odd_root (h : ℕ) : oddDepth h (root h) = false := by cases h <;> rfl

@[simp] theorem odd_child {h : ℕ} (i : Bool) (x : Node h) :
    oddDepth (h + 1) (child i x) = !oddDepth h x := rfl

theorem opposite_parity {h : ℕ} {x y : Node h} (edge : (tree h).Adj x y) :
    oddDepth h x ≠ oddDepth h y := by
  induction h with
  | zero => exact edge.elim
  | succ h ih =>
    rcases x with _ | ⟨i, x⟩ <;> rcases y with _ | ⟨j, y⟩
    · exact edge.elim
    · change (tree (h+1)).Adj (root (h + 1)) (child j y) at edge
      have eq := (adj_root_child j y).mp edge
      subst y
      change oddDepth (h + 1) (root (h + 1)) ≠ oddDepth (h + 1) (child j (root h))
      simp
    · change (tree (h+1)).Adj (child i x) (root (h + 1)) at edge
      have eq := (adj_root_child i x).mp edge.symm
      subst x
      change oddDepth (h + 1) (child i (root h)) ≠ oddDepth (h + 1) (root (h + 1))
      simp
    · intro he
      change (!oddDepth h x) = (!oddDepth h y) at he
      exact ih (adj_child_child.mp edge).2 (by simpa only [Bool.not_not] using congrArg Bool.not he)

end DoubleTreeMinors.Binary
