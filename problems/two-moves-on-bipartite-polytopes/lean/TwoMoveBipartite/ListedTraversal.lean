import TwoMoveBipartite.Components
import Mathlib.Data.Finset.Card

/-! # The induced traversal on actual adjacency lists -/

namespace TwoMoveBipartite

open Finset Relation

variable {n : ℕ}

/-- A simple graph in its adjacency-list representation. -/
structure ListedGraph (n : ℕ) where
  neighbors : Vector (List (Fin n)) n
  symmetric : ∀ a b : Fin n, b ∈ neighbors[a.1] ↔ a ∈ neighbors[b.1]
  loopless : ∀ a : Fin n, a ∉ neighbors[a.1]
  unique : ∀ a : Fin n, (neighbors[a.1]).Nodup

def ListedGraph.toSimpleGraph (g : ListedGraph n) : SimpleGraph (Fin n) where
  Adj a b := b ∈ g.neighbors[a.1]
  symm := ⟨fun _ _ h => (g.symmetric _ _).mp h⟩
  loopless := ⟨g.loopless⟩

/-- Directly indexed determined membership in an allowed or discovered subset. -/
abbrev Mask (n : ℕ) := Vector Bool n

namespace Mask

def has (m : Mask n) (v : Fin n) : Bool := m[v.1]

def mark (m : Mask n) (v : Fin n) : Mask n := m.set v.1 true

/-- Its mathematical selected finset. -/
def selected (m : Mask n) : Finset (Fin n) := univ.filter fun v => m.has v = true

@[simp] theorem mem_selected (m : Mask n) (v : Fin n) : v ∈ m.selected ↔ m.has v = true := by
  simp [selected]

@[simp] theorem mem_mark (m : Mask n) (v u : Fin n) :
    u ∈ (m.mark v).selected ↔ u = v ∨ u ∈ m.selected := by
  rw [mem_selected, mem_selected]
  by_cases h : u = v
  · subst u
    simp [mark, has]
  · have hh : v.1 ≠ u.1 := fun e => h (Fin.ext e.symm)
    simp [mark, has, Vector.getElem_set_ne v.2 u.2 hh, h]

def empty (n : ℕ) : Mask n := Vector.replicate n false

@[simp] theorem empty_selected : (empty n).selected = ∅ := by
  ext v
  simp [has, empty]

/-- Compute a bit mask by one assignment per graph vertex. -/
def ofFinset (S : Finset (Fin n)) : Mask n := Vector.ofFn fun v => decide (v ∈ S)

@[simp] theorem ofFinset_selected (S : Finset (Fin n)) : (ofFinset S).selected = S := by
  ext v
  simp [ofFinset, has]

end Mask

/-- During traversal, all queued vertices have already been marked. -/
structure QueueState (n : ℕ) where
  seen : Mask n
  todo : List (Fin n)

/-- Mark an allowed vertex on scheduling, so no vertex enters the stack twice. -/
def QueueState.add (allowed : Mask n) (q : QueueState n) (v : Fin n) : QueueState n :=
  if allowed.has v && !q.seen.has v then ⟨q.seen.mark v, v :: q.todo⟩ else q

theorem QueueState.mem_seen_add (allowed : Mask n) (q : QueueState n) (v u : Fin n) :
    u ∈ (q.add allowed v).seen.selected ↔
      u ∈ q.seen.selected ∨ u = v ∧ v ∈ allowed.selected := by
  by_cases av : v ∈ allowed.selected <;> by_cases sv : v ∈ q.seen.selected
  · have av' := (Mask.mem_selected _ _).mp av
    have sv' := (Mask.mem_selected _ _).mp sv
    simp only [QueueState.add, av', sv', Bool.not_true, Bool.and_false, Bool.false_eq_true,
      if_false]
    exact ⟨Or.inl, fun h => h.elim id (fun e => e.1.symm ▸ sv)⟩
  · have av' := (Mask.mem_selected _ _).mp av
    have sv' : q.seen.has v = false :=
      Bool.eq_false_iff.mpr fun h => sv ((Mask.mem_selected _ _).mpr h)
    simp only [QueueState.add, av', sv', Bool.not_false, Bool.and_self, ite_true, Mask.mem_mark,
      av, and_true, or_comm]
  · have av' : allowed.has v = false :=
      Bool.eq_false_iff.mpr fun h => av ((Mask.mem_selected _ _).mpr h)
    simp only [QueueState.add, av', Bool.false_and, Bool.false_eq_true, if_false, av,
      and_false, or_false]
  · have av' : allowed.has v = false :=
      Bool.eq_false_iff.mpr fun h => av ((Mask.mem_selected _ _).mpr h)
    simp only [QueueState.add, av', Bool.false_and, Bool.false_eq_true, if_false, av,
      and_false, or_false]

theorem QueueState.mem_todo_add (allowed : Mask n) (q : QueueState n) (v u : Fin n) :
    u ∈ (q.add allowed v).todo ↔ u ∈ q.todo ∨
      u = v ∧ v ∈ allowed.selected ∧ v ∉ q.seen.selected := by
  by_cases h : v ∈ allowed.selected ∧ v ∉ q.seen.selected
  · have h1 : allowed.has v = true := (Mask.mem_selected _ _).mp h.1
    have h2 : q.seen.has v = false := Bool.eq_false_iff.mpr fun e =>
      h.2 ((Mask.mem_selected _ _).mpr e)
    simp only [QueueState.add, h1, h2, Bool.not_false, Bool.and_self, ite_true,
      List.mem_cons, h.1, h.2, not_false_eq_true, and_true, or_comm]
  · have he : (allowed.has v && !q.seen.has v) = false := Bool.eq_false_iff.mpr fun e => h (by
      simpa only [Mask.mem_selected, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        using e)
    simp only [QueueState.add, he, Bool.false_eq_true, if_false]
    exact ⟨Or.inl, fun h' => h'.elim id fun e => (h e.2).elim⟩

/-- Scan one row of the adjacency list. -/
def QueueState.scan (allowed : Mask n) (q : QueueState n) (row : List (Fin n)) :
    QueueState n := row.foldl (QueueState.add allowed) q

theorem QueueState.mem_seen_scan (allowed : Mask n) (q : QueueState n) (row : List (Fin n))
    (v : Fin n) : v ∈ (q.scan allowed row).seen.selected ↔
      v ∈ q.seen.selected ∨ v ∈ row ∧ v ∈ allowed.selected := by
  induction row generalizing q with
  | nil => simp [QueueState.scan]
  | cons u us ih =>
    change v ∈ ((q.add allowed u).scan allowed us).seen.selected ↔ _
    rw [ih, QueueState.mem_seen_add, List.mem_cons]
    by_cases h : v = u
    · subst u
      simp only [true_or, true_and]
      tauto
    · simp only [h, false_and, false_or, or_false]

theorem QueueState.mem_todo_scan (allowed : Mask n) (q : QueueState n) (row : List (Fin n))
    (v : Fin n) : v ∈ (q.scan allowed row).todo ↔ v ∈ q.todo ∨
      v ∈ row ∧ v ∈ allowed.selected ∧ v ∉ q.seen.selected := by
  induction row generalizing q with
  | nil => simp [QueueState.scan]
  | cons u us ih =>
    change v ∈ ((q.add allowed u).scan allowed us).todo ↔ _
    rw [ih, QueueState.mem_todo_add, QueueState.mem_seen_add, List.mem_cons]
    by_cases h : v = u
    · subst u
      simp only [true_or, true_and]
      tauto
    · simp only [h, false_or, false_and, or_false]

theorem QueueState.todo_nodup_scan (allowed : Mask n) (q : QueueState n) (row : List (Fin n))
    (done : ∀ v ∈ q.todo, v ∈ q.seen.selected) (nodup : q.todo.Nodup) :
    (q.scan allowed row).todo.Nodup := by
  induction row generalizing q with
  | nil => exact nodup
  | cons v vs ih =>
    change ((q.add allowed v).scan allowed vs).todo.Nodup
    apply ih
    · intro u hu
      rcases (QueueState.mem_todo_add allowed q v u).mp hu with h | h
      · exact (QueueState.mem_seen_add allowed q v u).mpr (Or.inl (done u h))
      · exact (QueueState.mem_seen_add allowed q v u).mpr (Or.inr ⟨h.1, h.2.1⟩)
    · unfold QueueState.add
      split
      · rename_i add
        have hn : v ∉ q.seen.selected := by
          have he := (Bool.and_eq_true_iff.mp add).2
          exact fun h => by rw [(Mask.mem_selected _ _).mp h] at he; cases he
        exact List.nodup_cons.mpr ⟨fun h => hn (done v h), nodup⟩
      · exact nodup

end TwoMoveBipartite
