import WignerDilation.OperatorProofs.ContourDelete
import Mathlib.GroupTheory.Perm.List

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D]

private theorem formPerm_rotate_append (u v : List D) (h : (u ++ v).Nodup) :
    (u ++ v).formPerm = (v ++ u).formPerm := by
  rw [← List.rotate_append_length_eq u v, List.formPerm_rotate _ h]

private theorem skipDart_formPerm_cons (x : D) (l : List D) (h : (x :: l).Nodup) :
    skipDart (x :: l).formPerm x = l.formPerm := by
  cases l with
  | nil => simp [skipDart, ← Perm.one_def]
  | cons y l =>
    rw [skipDart, List.formPerm_apply_head _ _ _ h, List.formPerm_cons_cons,
      ← mul_assoc, swap_mul_self, one_mul]

/-- Peeling two consecutive darts amounts to deleting both from the list of the old face. -/
theorem cutDarts_formPerm_append_pair (before after : List D) (x y : D)
    (h : (before ++ x :: y :: after).Nodup) :
    cutDarts (before ++ x :: y :: after).formPerm [x,y] = (before ++ after).formPerm := by
  rw [formPerm_rotate_append before (x :: y :: after) h]
  have hn : (x :: y :: (after ++ before)).Nodup := by
    exact List.nodup_append_comm.mp h
  change skipDart (skipDart (x :: y :: (after ++ before)).formPerm x) y = _
  rw [skipDart_formPerm_cons _ _ hn, skipDart_formPerm_cons _ _ hn.of_cons,
    formPerm_rotate_append after before hn.of_cons.of_cons]

/-- The circular adjacent pair through the root disappears from both ends of the linear list. -/
theorem cutDarts_formPerm_wrap_pair (inner : List D) (x y : D)
    (h : (y :: (inner ++ [x])).Nodup) :
    cutDarts (y :: (inner ++ [x])).formPerm [x,y] = inner.formPerm := by
  rw [← List.cons_append, formPerm_rotate_append (y :: inner) [x] h]
  have hn : (x :: y :: inner).Nodup := by
    exact List.nodup_append_comm.mp (show ((y :: inner) ++ [x]).Nodup from h)
  exact cutDarts_formPerm_append_pair [] inner x y hn

/-- In a cyclic list an arc appears either internally as consecutive entries or across the cut. -/
theorem list_split_at_formPerm (l : List D) (h : l.Nodup) {x y : D}
    (hx : x ∈ l) (hn : x ≠ y) (hy : l.formPerm x = y) :
    (∃ before after, l = before ++ x :: y :: after) ∨
      ∃ inner, l = y :: (inner ++ [x]) := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hx
  cases after with
  | nil =>
    cases before with
    | nil =>
      have hh : x = y := by simpa using hy
      exact (hn hh).elim
    | cons z inner =>
      rw [formPerm_rotate_append (z :: inner) [x] h] at hy
      have hN : (x :: z :: inner).Nodup := by
        exact List.nodup_append_comm.mp (show ((z :: inner) ++ [x]).Nodup from h)
      change (x :: z :: inner).formPerm x = y at hy
      rw [List.formPerm_apply_head _ _ _ hN] at hy
      subst y
      exact Or.inr ⟨inner, rfl⟩
  | cons z after =>
    have hN : (x :: z :: (after ++ before)).Nodup := List.nodup_append_comm.mp h
    rw [formPerm_rotate_append before (x :: z :: after) h] at hy
    change (x :: z :: (after ++ before)).formPerm x = y at hy
    rw [List.formPerm_apply_head _ _ _ hN] at hy
    subst y
    exact Or.inl ⟨before, after, rfl⟩

end WignerDilation.OperatorProofs
