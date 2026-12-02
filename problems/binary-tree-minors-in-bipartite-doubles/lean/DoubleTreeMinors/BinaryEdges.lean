import DoubleTreeMinors.BinaryTree
import DoubleTreeMinors.Minor

/-! # The edge orientation of the actual binary tree -/

open Finset SimpleGraph

namespace DoubleTreeMinors.Binary

/-- Root edges and the indexed edges of each of its two child trees. -/
abbrev Edge : ℕ → Type :=
  Nat.rec PEmpty fun _ E => Bool ⊕ (Bool × E)

instance (h : ℕ) : Fintype (Edge h) :=
  Nat.rec (motive := fun h => Fintype (Edge h)) (inferInstanceAs (Fintype PEmpty))
    (fun n recurse => let : Fintype (Edge n) := recurse; inferInstance) h

/-- Every tree edge is oriented away from the chosen root. -/
def source (h : ℕ) : Edge h → Node h :=
  Nat.rec (motive := fun h => Edge h → Node h) PEmpty.elim
    (fun _ smaller => fun
      | .inl _ => root _
      | .inr (b, e) => child b (smaller e)) h

def target (h : ℕ) : Edge h → Node h :=
  Nat.rec (motive := fun h => Edge h → Node h) PEmpty.elim
    (fun n smaller => fun
      | .inl b => child b (root n)
      | .inr (b, e) => child b (smaller e)) h

@[simp] theorem source_first (h : ℕ) (b : Bool) :
    source (h + 1) (.inl b) = root (h + 1) := rfl

@[simp] theorem source_branch (h : ℕ) (b : Bool) (e : Edge h) :
    source (h + 1) (.inr (b, e)) = child b (source h e) := rfl

@[simp] theorem target_first (h : ℕ) (b : Bool) :
    target (h + 1) (.inl b) = child b (root h) := rfl

@[simp] theorem target_branch (h : ℕ) (b : Bool) (e : Edge h) :
    target (h + 1) (.inr (b, e)) = child b (target h e) := rfl

theorem edge_adj (h : ℕ) (e : Edge h) : (tree h).Adj (source h e) (target h e) := by
  induction h with
  | zero => exact e.elim
  | succ n ih =>
    rcases e with b | ⟨b, e⟩
    · simp
    · simp [ih e]

private theorem target_ne_root (h : ℕ) (e : Edge h) : target h e ≠ root h := by
  cases h with
  | zero => exact e.elim
  | succ n =>
    rcases e with b | ⟨b, e⟩
    · exact child_ne_root b (root n)
    · exact child_ne_root b (target n e)

theorem targets_injective (h : ℕ) : Function.Injective (target h) := by
  induction h with
  | zero => exact fun e => e.elim
  | succ n ih =>
    intro e f eq
    rcases e with b | ⟨b, e⟩ <;> rcases f with c | ⟨c, f⟩
    · rw [target_first, target_first, child_inj] at eq
      exact congrArg Sum.inl eq.1
    · rw [target_first, target_branch, child_inj] at eq
      exact (target_ne_root n _ eq.2.symm).elim
    · rw [target_first, target_branch, child_inj] at eq
      exact (target_ne_root n _ eq.2).elim
    · rw [target_branch, target_branch, child_inj] at eq
      exact congrArg Sum.inr (Prod.ext eq.1 (ih eq.2))

theorem parents (h : ℕ) (v : Node h) :
    (univ.filter fun e => target h e = v).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro e f he hf
  exact targets_injective h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

private def firstEmbed (h : ℕ) : Bool ↪ Edge (h + 1) :=
  ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩

private def edgeEmbed (h : ℕ) (b : Bool) : Edge h ↪ Edge (h + 1) :=
  ⟨fun e => Sum.inr (b, e), fun _ _ eq => (Prod.mk.inj (Sum.inr.inj eq)).2⟩

theorem children (h : ℕ) (v : Node h) :
    (univ.filter fun e => source h e = v).card ≤ 2 := by
  induction h with
  | zero =>
    have empty : (univ.filter fun e : Edge 0 => source 0 e = v) = ∅ := by
      ext e
      exact e.elim
    simp [empty]
  | succ n ih =>
    rcases v with _ | ⟨b, v⟩
    · have only : (univ.filter fun e => source (n + 1) e = root (n + 1)) =
          (univ : Finset Bool).map (firstEmbed n) := by
        ext a
        constructor
        · intro ha
          have h := (mem_filter.mp ha).2
          rcases a with c | ⟨c, e⟩
          · exact mem_map.mpr ⟨c, mem_univ _, rfl⟩
          · exact (child_ne_root c (source n e) h).elim
        · intro ha
          obtain ⟨c, _, rfl⟩ := mem_map.mp ha
          exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      change (univ.filter fun e => source (n + 1) e = root (n + 1)).card ≤ 2
      rw [only, card_map, card_univ, Fintype.card_bool]
    · have only : (univ.filter fun e => source (n + 1) e = child b v) =
          (univ.filter fun e => source n e = v).map (edgeEmbed n b) := by
        ext a
        constructor
        · intro ha
          have h := (mem_filter.mp ha).2
          rcases a with c | ⟨c, e⟩
          · exact (child_ne_root b v h.symm).elim
          · have eq : c = b ∧ source n e = v := child_inj.mp h
            obtain ⟨rfl, hv⟩ := eq
            exact mem_map.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
        · intro ha
          obtain ⟨e, he, rfl⟩ := mem_map.mp ha
          exact mem_filter.mpr ⟨mem_univ _, congrArg (child b) (mem_filter.mp he).2⟩
      change (univ.filter fun e => source (n + 1) e = child b v).card ≤ 2
      rw [only, card_map]
      exact ih v

end DoubleTreeMinors.Binary
