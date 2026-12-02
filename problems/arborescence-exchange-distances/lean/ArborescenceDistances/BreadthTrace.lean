import ArborescenceDistances.BreadthSearch

/-! # Reverse-layer predecessor recovery and probe cost -/

namespace ArborescenceDistances

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An explicit sequence of vertices whose consecutive pairs are actual checked edges. -/
inductive SearchTrace (edge : X → X → Bool) : X → X → ℕ → List X → Prop
  | stop (x : X) : SearchTrace edge x x 0 [x]
  | extend {s u t : X} {n : ℕ} {rest : List X}
      (h : edge s u = true) (trace : SearchTrace edge u t n rest) :
      SearchTrace edge s t (n + 1) (s :: rest)

/-- Recover a route by selecting a successor in the preceding certified layer. -/
def recoverReachTrace (vertices : List X) (edge : X → X → Bool) (t : X) :
    ℕ → X → Option (List X) :=
  Nat.rec (fun s => if s = t then some [s] else none)
    (fun n rec s =>
      (vertices.find? fun u => edge s u && decide (u ∈ reachLayer edge t n)) >>= fun u =>
        (rec u).map (List.cons s))

private theorem recoverReachTrace_succ (vertices : List X) (edge : X → X → Bool) (s t : X)
    (n : ℕ) :
    recoverReachTrace vertices edge t (n + 1) s =
      ((vertices.find? fun u => edge s u && decide (u ∈ reachLayer edge t n)) >>= fun u =>
        (recoverReachTrace vertices edge t n u).map (List.cons s)) := rfl

theorem recoverReachTrace_some (vertices : List X) (full : ∀ x, x ∈ vertices)
    {edge : X → X → Bool} {s t : X} {n : ℕ}
    (h : Shortest (fun u v => edge u v = true) n s t) :
    ∃ xs, recoverReachTrace vertices edge t n s = some xs ∧ SearchTrace edge s t n xs := by
  induction n generalizing s with
  | zero =>
    have hmem := (mem_reachLayer 0).mpr ⟨0, le_rfl, h.1⟩
    rw [reachLayer_zero] at hmem
    obtain rfl := mem_singleton.mp hmem
    exact ⟨[s], by simp [recoverReachTrace], SearchTrace.stop s⟩
  | succ n ih =>
    have hmem := (mem_reachLayer (n + 1)).mpr ⟨n + 1, le_rfl, h.1⟩
    rw [reachLayer_succ, mem_reachStep] at hmem
    have earlier : s ∉ reachLayer edge t n := by
      intro hm
      obtain ⟨j, hj, hp⟩ := (mem_reachLayer n).mp hm
      exact Nat.not_succ_le_self n ((h.2 _ hp).trans hj)
    obtain ⟨u, hu, he⟩ := hmem.resolve_left earlier
    let q := fun u => edge s u && decide (u ∈ reachLayer edge t n)
    have hsome : vertices.find? q ≠ none := by
      intro hn
      have hq := List.find?_eq_none.mp hn u (full u)
      exact hq (by simp [q, he, hu])
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hsome
    have hval : edge s v = true ∧ v ∈ reachLayer edge t n := by
      simpa [q] using (List.find?_some hv)
    obtain ⟨m, hmn, hw⟩ := (mem_reachLayer n).mp hval.2
    have consecutive (k : ℕ) (p : Walk (fun u v => edge u v = true) k v t) :
        Walk (fun u v => edge u v = true) (k + 1) s t := by
      simpa only [Nat.add_comm] using TokenSlidingDistances.Walk.cons ⟨rfl, hval.1⟩ p
    have heq : m = n := by
      have hl := h.2 _ (consecutive _ hw)
      omega
    obtain rfl := heq
    have shortest : Shortest (fun u v => edge u v = true) m v t :=
      ⟨hw, fun j hp => by have hl := h.2 _ (consecutive _ hp); omega⟩
    obtain ⟨xs, hxs, hroute⟩ := ih shortest
    refine ⟨s :: xs, ?_, hroute.extend hval.1⟩
    rw [recoverReachTrace_succ, show vertices.find? (fun u =>
      edge s u && decide (u ∈ reachLayer edge t m)) = some v from hv]
    change (recoverReachTrace vertices edge t m v).map (List.cons s) = _
    rw [hxs]
    rfl

/-- Find an exact shortest route, returning failure precisely on the unreachable pairs. -/
def searchTrace (vertices : List X) (edge : X → X → Bool) (s t : X) :
    Option (ℕ × List X) :=
  (firstReach edge s t).bind fun n : ℕ =>
    (recoverReachTrace vertices edge t n s).map fun xs => (n, xs)

theorem searchTrace_complete (vertices : List X) (full : ∀ x, x ∈ vertices)
    {edge : X → X → Bool} {s t : X} {n : ℕ}
    (h : Shortest (fun u v => edge u v = true) n s t) :
    ∃ xs, searchTrace vertices edge s t = some (n, xs) ∧ SearchTrace edge s t n xs := by
  obtain ⟨xs, hx, hw⟩ := recoverReachTrace_some vertices full h
  exact ⟨xs, by simp [searchTrace, firstReach_eq_some.mpr h, hx], hw⟩

/-- The algorithm with an exact account of candidate-pair scans in the breadth passes. -/
def measuredReachLayer (edge : X → X → Bool) (t : X) : ℕ → ℕ × Finset X :=
  Nat.rec (0, {t}) (fun _ acc => (acc.1 + Fintype.card X * acc.2.card, reachStep edge acc.2))

theorem measuredReachLayer_same (edge : X → X → Bool) (t : X) (n : ℕ) :
    (measuredReachLayer edge t n).2 = reachLayer edge t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change reachStep edge (measuredReachLayer edge t n).2 = reachStep edge (reachLayer edge t n)
    rw [ih]

theorem measuredReachLayer_probes (edge : X → X → Bool) (t : X) (n : ℕ) :
    (measuredReachLayer edge t n).1 ≤ n * (Fintype.card X * Fintype.card X) := by
  induction n with
  | zero => change 0 ≤ _; exact Nat.zero_le _
  | succ n ih =>
    change (measuredReachLayer edge t n).1 + Fintype.card X *
      (measuredReachLayer edge t n).2.card ≤ (n + 1) * (Fintype.card X * Fintype.card X)
    calc
      _ ≤ n * (Fintype.card X * Fintype.card X) + Fintype.card X * Fintype.card X :=
        Nat.add_le_add ih (Nat.mul_le_mul_left _ (card_le_univ _))
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]

end ArborescenceDistances
