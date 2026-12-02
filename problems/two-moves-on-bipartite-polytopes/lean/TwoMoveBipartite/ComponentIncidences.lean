import TwoMoveBipartite.ForestExecution
import Mathlib.Data.List.Induction

/-! # Count distinct forced components adjacent to each optional component -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

abbrev Buckets (n : ℕ) := Vector (List (Fin n)) n

namespace Buckets

def row (B : Buckets n) (r : Fin n) : List (Fin n) := B[r.1]

def push (B : Buckets n) (r v : Fin n) : Buckets n := B.set r.1 (v :: B.row r)

@[simp] theorem row_push (B : Buckets n) (r v s : Fin n) :
    (B.push r v).row s = if s = r then v :: B.row s else B.row s := by
  by_cases h : s = r
  · subst s
    simp [push, row]
  · have hne : r.1 ≠ s.1 := fun e => h (Fin.ext e.symm)
    simp [push, row, Vector.getElem_set_ne r.2 s.2 hne, h]

end Buckets

/-- Group assigned vertices by their labels in one vertex scan. -/
def componentBuckets (L : Labels n) : Buckets n :=
  (List.finRange n).foldl (fun B v =>
    match L.owner v with
    | none => B
    | some r => B.push r v) (Vector.replicate n [])

private theorem mem_bucket_fold (L : Labels n) (vs : List (Fin n)) (B : Buckets n)
    (u r : Fin n) :
    u ∈ (vs.foldl (fun B v =>
      match L.owner v with | none => B | some t => B.push t v) B).row r ↔
        u ∈ B.row r ∨ u ∈ vs ∧ L.owner u = some r := by
  induction vs generalizing B with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih, List.mem_cons]
    cases he : L.owner v with
    | none =>
      by_cases hu : u = v
      · subst u
        simp [he]
      · simp [hu]
    | some t =>
      rw [Buckets.row_push]
      by_cases hrt : r = t
      · subst r
        by_cases huv : u = v
        · subst u
          simp [he]
        · simp [huv]
      · rw [if_neg hrt]
        by_cases huv : u = v
        · subst u
          simp [he, Ne.symm hrt]
        · simp [huv]

theorem mem_componentBuckets (L : Labels n) (u r : Fin n) :
    u ∈ (componentBuckets L).row r ↔ L.owner u = some r := by
  rw [componentBuckets, mem_bucket_fold]
  simp [Buckets.row]

theorem componentBuckets_nodup (L : Labels n) (r : Fin n) :
    ((componentBuckets L).row r).Nodup := by
  let starts : Buckets n := Vector.replicate n []
  let update (B : Buckets n) (v : Fin n) :=
    match L.owner v with | none => B | some t => B.push t v
  have loop (xs : List (Fin n)) (h : xs.Nodup) : ((xs.foldl update starts).row r).Nodup := by
    induction xs using List.reverseRecOn with
    | nil => simp [starts, Buckets.row]
    | append_singleton xs v ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hx := List.nodup_append.mp h
      have nv : v ∉ xs := fun hm => hx.2.2 v hm v (List.mem_singleton_self _) rfl
      have not_in_row : v ∉ (xs.foldl update starts).row r := by
        intro hv
        have hh := (mem_bucket_fold L xs starts v r).mp hv
        have hi : v ∉ starts.row r := by simp [starts, Buckets.row]
        exact nv ((hh.resolve_left hi).1)
      by_cases eqn : L.owner v = some r
      · simp only [update, eqn, Buckets.row_push, ite_true]
        exact List.nodup_cons.mpr ⟨not_in_row, ih hx.1⟩
      · cases he : L.owner v with
        | none => simpa only [update, he] using ih hx.1
        | some u =>
          have hru : r ≠ u := fun e => eqn (e.symm ▸ he)
          simpa only [update, he, Buckets.row_push, if_neg hru] using ih hx.1
  exact loop _ (List.nodup_finRange n)

/-- Repeated entries are allowed here. The next pass will count each source label once. -/
def touchingLabels (g : ListedGraph n) (B : Buckets n) (optional : Labels n)
    (r : Fin n) : List (Fin n) :=
  (B.row r).flatMap fun u => g.neighbors[u.1].filterMap optional.owner

theorem mem_touchingLabels (g : ListedGraph n) (forced optional : Labels n) (r s : Fin n) :
    s ∈ touchingLabels g (componentBuckets forced) optional r ↔
      ∃ u v, forced.owner u = some r ∧ optional.owner v = some s ∧ g.toSimpleGraph.Adj u v := by
  simp only [touchingLabels, List.mem_flatMap, List.mem_filterMap, mem_componentBuckets,
    ListedGraph.toSimpleGraph]
  constructor
  · rintro ⟨u, hu, v, hv, hs⟩
    exact ⟨u, v, hu, hs, hv⟩
  · rintro ⟨u, v, hu, hv, edge⟩
    exact ⟨u, hu, v, edge, hv⟩

/-- The indices read and updated for distinct component incidences. -/
structure IncidenceTally (n : ℕ) where
  counts : Vector ℕ n
  last : Labels n

namespace IncidenceTally

def empty (n : ℕ) : IncidenceTally n := ⟨Vector.replicate n 0, Labels.empty n⟩

def count (T : IncidenceTally n) (s : Fin n) : ℕ := T.counts[s.1]

def bump (T : IncidenceTally n) (r s : Fin n) : IncidenceTally n :=
  if T.last.owner s = some r then T
  else ⟨T.counts.set s.1 (T.count s + 1), T.last.setOwner s r⟩

theorem last_bump (T : IncidenceTally n) (r s x : Fin n) :
    (T.bump r s).last.owner x = if x = s then some r else T.last.owner x := by
  by_cases h : T.last.owner s = some r
  · by_cases ex : x = s
    · subst x
      simp [bump, h]
    · simp [bump, h, ex]
  · simp [bump, h]

theorem count_bump (T : IncidenceTally n) (r s x : Fin n) :
    (T.bump r s).count x = T.count x + if x = s ∧ T.last.owner s ≠ some r then 1 else 0 := by
  by_cases h : T.last.owner s = some r
  · simp [bump, h]
  · by_cases ex : x = s
    · subst x
      simp [bump, h, count]
    · have hne : s.1 ≠ x.1 := fun he => ex (Fin.ext he.symm)
      simp [bump, h, ex, count, Vector.getElem_set_ne s.2 x.2 hne]

def addGroup (T : IncidenceTally n) (r : Fin n) (targets : List (Fin n)) : IncidenceTally n :=
  targets.foldl (fun M s => M.bump r s) T

theorem last_addGroup (T : IncidenceTally n) (r s : Fin n) (targets : List (Fin n)) :
    (T.addGroup r targets).last.owner s =
      if s ∈ targets then some r else T.last.owner s := by
  induction targets generalizing T with
  | nil => simp [addGroup]
  | cons a tail ih =>
    change ((T.bump r a).addGroup r tail).last.owner s = _
    rw [ih, last_bump]
    by_cases es : s = a <;> by_cases hm : s ∈ tail <;> simp [List.mem_cons, es, hm]

theorem count_addGroup (T : IncidenceTally n) (r s : Fin n) (targets : List (Fin n)) :
    (T.addGroup r targets).count s = T.count s +
        if s ∈ targets ∧ T.last.owner s ≠ some r then 1 else 0 := by
  induction targets generalizing T with
  | nil => simp [addGroup]
  | cons a tail ih =>
    change ((T.bump r a).addGroup r tail).count s = _
    rw [ih, count_bump, last_bump]
    by_cases es : s = a
    · subst a
      simp [List.mem_cons]
    · simp [List.mem_cons, es]

/-- Fold the forced labels in order, counting only the first incidence for each pair. -/
def tally (roots : List (Fin n)) (targets : Fin n → List (Fin n)) : IncidenceTally n :=
  roots.foldl (fun T r => T.addGroup r (targets r)) (empty n)

theorem tally_correct (roots : List (Fin n)) (targets : Fin n → List (Fin n))
    (unique : roots.Nodup) (s : Fin n) :
    (tally roots targets).count s = (roots.filter fun r => s ∈ targets r).length ∧
      ∀ r, (tally roots targets).last.owner s = some r → r ∈ roots := by
  induction roots using List.reverseRecOn with
  | nil => simp [tally, empty, count]
  | append_singleton roots r ih =>
    have hnd := List.nodup_append.mp unique
    have fresh : r ∉ roots := fun hr => hnd.2.2 r hr r (List.mem_singleton_self _) rfl
    obtain ⟨hcount, hlast⟩ := ih hnd.1
    have freshLast : (tally roots targets).last.owner s ≠ some r :=
      fun he => fresh (hlast r he)
    have he : tally (roots ++ [r]) targets =
        (tally roots targets).addGroup r (targets r) := by
      simp only [tally, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [he, count_addGroup, last_addGroup, hcount]
    constructor
    · by_cases hs : s ∈ targets r
      · simp [hs, freshLast]
      · simp [hs]
    · intro j h
      by_cases hs : s ∈ targets r
      · have e : r = j := by simpa only [if_pos hs, Option.some.injEq] using h
        subst j
        exact List.mem_append_right _ (List.mem_singleton_self r)
      · exact List.mem_append_left _ (hlast j (by simpa only [if_neg hs] using h))

end IncidenceTally
end TwoMoveBipartite
