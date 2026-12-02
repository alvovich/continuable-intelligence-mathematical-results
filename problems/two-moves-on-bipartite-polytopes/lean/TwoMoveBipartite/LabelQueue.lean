import TwoMoveBipartite.TraversalExecution

/-! # Component labels are assigned in the same scan that schedules vertices -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

abbrev Labels (n : ℕ) := Vector (Option (Fin n)) n

namespace Labels

def owner (L : Labels n) (v : Fin n) : Option (Fin n) := L[v.1]

def setOwner (L : Labels n) (v r : Fin n) : Labels n := L.set v.1 (some r)

@[simp] theorem owner_setOwner (L : Labels n) (v r u : Fin n) :
    (L.setOwner v r).owner u = if u = v then some r else L.owner u := by
  by_cases h : u = v
  · subst u
    simp [setOwner, owner]
  · have hvu : v.1 ≠ u.1 := fun e => h (Fin.ext e.symm)
    simp [setOwner, owner, Vector.getElem_set_ne v.2 u.2 hvu, h]

def empty (n : ℕ) : Labels n := Vector.replicate n none

@[simp] theorem owner_empty (v : Fin n) : (empty n).owner v = none := by
  simp [empty, owner]

end Labels

structure LabelQueue (n : ℕ) where
  queue : QueueState n
  label : Labels n

def LabelQueue.add (allowed : Mask n) (r : Fin n) (q : LabelQueue n) (v : Fin n) : LabelQueue n :=
  if allowed.has v && !q.queue.seen.has v then
    ⟨q.queue.add allowed v, q.label.setOwner v r⟩
  else q

theorem LabelQueue.project_add (allowed : Mask n) (r : Fin n) (q : LabelQueue n) (v : Fin n) :
    (q.add allowed r v).queue = q.queue.add allowed v := by
  unfold LabelQueue.add QueueState.add
  split <;> rfl

theorem LabelQueue.owner_add {allowed : Mask n} {r : Fin n} {q : LabelQueue n}
    {v u b : Fin n} (coherent : ∀ x, (q.label.owner x).isSome = true ↔ x ∈ q.queue.seen.selected) :
    (q.add allowed r v).label.owner u = some b ↔
      q.label.owner u = some b ∨
        u = v ∧ v ∈ allowed.selected ∧ v ∉ q.queue.seen.selected ∧ b = r := by
  by_cases hn : v ∈ allowed.selected ∧ v ∉ q.queue.seen.selected
  · have he : (allowed.has v && !(q.queue.seen.has v)) = true := by
      simpa only [Mask.mem_selected, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        using hn
    simp only [LabelQueue.add, he, ite_true, Labels.owner_setOwner]
    by_cases uv : u = v
    · subst u
      have no : q.label.owner v ≠ some b := by
        intro e
        exact hn.2 ((coherent v).mp (by rw [e]; rfl))
      simp only [ite_true, Option.some.injEq, no, false_or, hn.1, hn.2, not_false_eq_true,
        true_and, eq_comm]
    · simp only [uv, if_false, false_and, or_false]
  · have hf : (allowed.has v && !(q.queue.seen.has v)) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp he
      exact hn ⟨(Mask.mem_selected _ _).mpr hv, fun seen => by
        rw [(Mask.mem_selected _ _).mp seen] at hs
        cases hs⟩
    simp only [LabelQueue.add, hf, Bool.false_eq_true, if_false]
    exact ⟨Or.inl, fun h => h.elim id fun e => (hn ⟨e.2.1, e.2.2.1⟩).elim⟩

theorem LabelQueue.coherent_add {allowed : Mask n} {r : Fin n} {q : LabelQueue n} {v : Fin n}
    (coherent : ∀ x, (q.label.owner x).isSome = true ↔ x ∈ q.queue.seen.selected) :
    ∀ x, ((q.add allowed r v).label.owner x).isSome = true ↔
      x ∈ (q.add allowed r v).queue.seen.selected := by
  intro x
  rw [LabelQueue.project_add, QueueState.mem_seen_add, Option.isSome_iff_exists]
  constructor
  · rintro ⟨b, hb⟩
    rcases (LabelQueue.owner_add coherent).mp hb with h | h
    · exact Or.inl ((coherent x).mp (by rw [h]; rfl))
    · exact Or.inr ⟨h.1, h.2.1⟩
  · rintro (h | ⟨rfl, hallow⟩)
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((coherent x).mpr h)
      exact ⟨b, (LabelQueue.owner_add coherent).mpr (Or.inl hb)⟩
    · by_cases h : x ∈ q.queue.seen.selected
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((coherent x).mpr h)
        exact ⟨b, (LabelQueue.owner_add coherent).mpr (Or.inl hb)⟩
      · exact ⟨r, (LabelQueue.owner_add coherent).mpr (Or.inr ⟨rfl, hallow, h, rfl⟩)⟩

def LabelQueue.scan (allowed : Mask n) (r : Fin n) (q : LabelQueue n) (row : List (Fin n)) :
    LabelQueue n := row.foldl (LabelQueue.add allowed r) q

theorem LabelQueue.project_scan (allowed : Mask n) (r : Fin n) (q : LabelQueue n)
    (row : List (Fin n)) : (q.scan allowed r row).queue = q.queue.scan allowed row := by
  induction row generalizing q with
  | nil => rfl
  | cons v vs ih =>
    change ((q.add allowed r v).scan allowed r vs).queue =
      (q.queue.add allowed v).scan allowed vs
    rw [ih, LabelQueue.project_add]

theorem LabelQueue.coherent_scan {allowed : Mask n} {r : Fin n} {q : LabelQueue n}
    (coherent : ∀ x, (q.label.owner x).isSome = true ↔ x ∈ q.queue.seen.selected)
    (row : List (Fin n)) :
    ∀ x, ((q.scan allowed r row).label.owner x).isSome = true ↔
      x ∈ (q.scan allowed r row).queue.seen.selected := by
  induction row generalizing q with
  | nil => exact coherent
  | cons v vs ih => exact ih (LabelQueue.coherent_add (v := v) (r := r) coherent)

theorem LabelQueue.owner_scan {allowed : Mask n} {r : Fin n} {q : LabelQueue n}
    (coherent : ∀ x, (q.label.owner x).isSome = true ↔ x ∈ q.queue.seen.selected)
    (row : List (Fin n)) (u b : Fin n) :
    (q.scan allowed r row).label.owner u = some b ↔
      q.label.owner u = some b ∨
        u ∈ row ∧ u ∈ allowed.selected ∧ u ∉ q.queue.seen.selected ∧ b = r := by
  induction row generalizing q with
  | nil => simp [LabelQueue.scan]
  | cons v vs ih =>
    change ((q.add allowed r v).scan allowed r vs).label.owner u = some b ↔ _
    rw [ih (LabelQueue.coherent_add coherent), LabelQueue.owner_add coherent,
      LabelQueue.project_add, QueueState.mem_seen_add, List.mem_cons]
    by_cases hv : u = v
    · subst v
      simp only [true_or, true_and]
      tauto
    · simp only [hv, false_and, or_false, false_or]

end TwoMoveBipartite
