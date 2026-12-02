import TokenSlidingDistances.Shortest.EdgeCounts
open scoped List

namespace TokenSlidingDistances

/-- At one level, a monotone start and finish have an interval of upward obligations. -/
theorem upward_threshold_between {k : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v) (c : ℕ) {i j h : Fin k}
    (hij : i ≤ j) (hjh : j ≤ h) (hi : c ≤ v i) (hh : u h < c) :
    u j < c ∧ c ≤ v j :=
  ⟨(hu hjh).trans_lt hh, hi.trans (hv hij)⟩

/-- At one level, a monotone start and finish have an interval of downward obligations. -/
theorem downward_threshold_between {k : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v) (c : ℕ) {i j h : Fin k}
    (hij : i ≤ j) (hjh : j ≤ h) (hi : c ≤ u i) (hh : v h < c) :
    v j < c ∧ c ≤ u j :=
  upward_threshold_between hv hu c hij hjh hi hh

/-- This is the exact threshold transfer at the updated coordinate of a greedy up slide. -/
theorem greedy_up_level {k : ℕ} (u : Fin k → ℕ) (i : Fin k) (cap c : ℕ) :
    c ≤ greedyUp u i cap i ↔ c ≤ cap ∧
      ∀ h : i.val + 1 < k, c ≤ u ⟨i.val + 1, h⟩ := by
  unfold greedyUp
  rw [Function.update_self]
  split <;> simp [*]

/-- Greedy increment acts only on the exposed crossing label. -/
theorem greedy_up_frozen {k : ℕ} (u : Fin k → ℕ) (i j : Fin k) (cap : ℕ) (hij : j ≠ i) :
    greedyUp u i cap j = u j :=
  Function.update_of_ne hij _ _

/-- A level need is an ordered list of events. A greedy scan either consumes its head or waits. -/
def serveOne {α : Type*} [DecidableEq α] (need : List α) (event : α) : List α :=
  if need.head? = some event then need.tail else need

/-- A subsequence requirement is satisfied exactly when greedy head service consumes it. -/
theorem threshold_service_iff {α : Type*} [DecidableEq α] (need trace : List α) :
    trace.foldl serveOne need = [] ↔ need <+ trace := by
  induction trace generalizing need with
  | nil => simp
  | cons event trace ih =>
    cases need with
    | nil => simp [serveOne, ih]
    | cons req rest =>
      rw [List.foldl_cons]
      by_cases h : req = event
      · subst req
        simp only [serveOne, List.head?_cons, ↓reduceIte, List.tail_cons, ih,
          List.cons_sublist_cons]
      · simp only [serveOne, List.head?_cons, Option.some.injEq, h, ↓reduceIte, ih]
        rw [List.sublist_cons_iff]
        simp [h]

/-- Replacing a step outside a given threshold word can never make an unmatching head vanish. -/
theorem serveOne_no_change {α : Type*} [DecidableEq α] (need : List α) (event : α)
    (h : need.head? ≠ some event) : serveOne need event = need := by
  simp [serveOne, h]

/-- A matched step removes exactly the next satisfied prerequisite. -/
theorem serveOne_match {α : Type*} [DecidableEq α] (req : α) (rest : List α) :
    serveOne (req :: rest) req = rest := by
  simp [serveOne]

end TokenSlidingDistances
