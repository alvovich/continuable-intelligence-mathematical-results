import TwoMoveBipartite.IncidenceCosts
import TwoMoveBipartite.RouteCorrectness
import Mathlib.Data.List.TakeWhile

/-! # Explicit-list work and space envelopes for both endpoint regimes -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

namespace ForestState

theorem seed_cursor_le (allowed : Mask n) (q : ForestState n) :
    (q.seed allowed).seeds.length ≤ q.seeds.length := by
  cases pending : q.frontier.queue.todo with
  | cons u rest => simp only [seed, pending, le_rfl]
  | nil =>
    cases h : q.seeds.dropWhile (skipSeed allowed q) with
    | nil => simp only [seed, pending, h, List.length_nil, Nat.zero_le]
    | cons v rest =>
      have len := List.length_dropWhile_le (skipSeed allowed q) q.seeds
      rw [h, List.length_cons] at len
      simp only [seed, pending, h]
      omega

theorem run_stack_le (g : ListedGraph n) (allowed : Mask n) (fuel : ℕ) :
    (run g allowed fuel (initial n)).frontier.queue.todo.length ≤ n := by
  have h := run_valid (valid_initial g allowed) fuel
  rw [← List.toFinset_card_of_nodup h.pending_nodup]
  simpa only [Fintype.card_fin] using
    card_le_univ (run g allowed fuel (initial n)).frontier.queue.todo.toFinset

end ForestState

/-- One traversal initializes masks and a stack, processes at most one row per vertex,
and visits at most all adjacency entries. -/
def traversalCharge (vertices entries : ℕ) : ℕ := 6 * vertices + entries

/-- Two traversals and one upper-closure scan validate a proposed middle state. -/
def validationCharge (vertices entries : ℕ) : ℕ :=
  2 * traversalCharge vertices entries + 4 * vertices + entries

/-- One interval option needs a component and a single validation. -/
def intervalCharge (vertices entries : ℕ) : ℕ :=
  traversalCharge vertices entries + validationCharge vertices entries + 4 * vertices

/-- Two labelings, bucketing and the incidence scan, extraction and validation. -/
def comparableCharge (vertices entries : ℕ) : ℕ :=
  2 * traversalCharge vertices entries + 10 * vertices + 2 * entries +
    validationCharge vertices entries

/-- Each pruning round is two induced traversals and one scan of successor incidences. -/
def pruningCharge (vertices entries : ℕ) : ℕ :=
  2 * traversalCharge vertices entries + 8 * vertices + entries

/-- The resource envelope follows the four checked witness calls.
Only an incomparable upper or lower query can invoke the bounded pruning loop. -/
def routeScanCharge (vertices entries : ℕ) (comparable : Bool) : ℕ :=
  10 * vertices + traversalCharge vertices entries + 2 * intervalCharge vertices entries +
    2 * comparableCharge vertices entries +
    if comparable then 0 else 2 * vertices * pruningCharge vertices entries

/-- Comparability of the two actual flipped input masks. -/
def comparableInputs (R I J : Mask n) : Bool :=
  ((I.flipped R).subsetOf (J.flipped R)) || ((J.flipped R).subsetOf (I.flipped R))

theorem comparableInputs_correct (R I J : Mask n) :
    comparableInputs R I J = true ↔
      (I.flipped R).selected ⊆ (J.flipped R).selected ∨
        (J.flipped R).selected ⊆ (I.flipped R).selected := by
  simp only [comparableInputs, Bool.or_eq_true, Mask.subsetOf_correct]

/-- The comparable branches of the executed upper test call no pruning loop. -/
theorem upperWitness_comparable {g : ListedGraph n} {R P Q : Mask n}
    (h : P.selected ⊆ Q.selected ∨ Q.selected ⊆ P.selected) :
    upperWitness g R P Q = comparableUpper g R P Q ∨
      upperWitness g R P Q = comparableUpper g R Q P := by
  by_cases hpq : P.selected ⊆ Q.selected
  · exact Or.inl (if_pos ((Mask.subsetOf_correct _ _).mpr hpq))
  · apply Or.inr
    have neg : ¬ P.subsetOf Q = true := fun he => hpq ((Mask.subsetOf_correct _ _).mp he)
    have pos := (Mask.subsetOf_correct _ _).mpr (h.resolve_left hpq)
    rw [upperWitness, if_neg neg, if_pos pos]

/-- The optional-mask counter in the actual pruning call uses at most one pass per vertex. -/
theorem pruning_fuel_le (O : Mask n) : O.selected.card ≤ n := by
  simpa only [Fintype.card_fin] using card_le_univ O.selected

/-- Budgets stated in ordinary graph edges, rather than directed adjacency-list entries. -/
theorem route_comparable_scan_bound (g : ListedGraph n) (R I J : Mask n)
    (h : comparableInputs R I J = true) :
    routeScanCharge n g.entries (comparableInputs R I J) ≤
      256 * (n + g.toSimpleGraph.edgeFinset.card) := by
  rw [h, g.entries_eq_twice_edges]
  simp only [routeScanCharge, traversalCharge, intervalCharge, comparableCharge,
    validationCharge, if_true, Nat.add_zero]
  omega

/-- For a nonempty original graph the worst-case schedule uses (O(n(n+m))) list operations. -/
theorem route_general_scan_bound (g : ListedGraph n) (R I J : Mask n) (positive : 0 < n) :
    routeScanCharge n g.entries (comparableInputs R I J) ≤
      256 * (n * (n + g.toSimpleGraph.edgeFinset.card)) := by
  let m := g.toSimpleGraph.edgeFinset.card
  have base : 10 * n + traversalCharge n g.entries + 2 * intervalCharge n g.entries +
      2 * comparableCharge n g.entries ≤ 192 * (n + m) := by
    rw [g.entries_eq_twice_edges]
    simp only [traversalCharge, intervalCharge, comparableCharge, validationCharge]
    omega
  have rounds : 2 * pruningCharge n g.entries ≤ 64 * (n + m) := by
    rw [g.entries_eq_twice_edges]
    unfold pruningCharge traversalCharge
    omega
  have enlarge : n + m ≤ n * (n + m) := by
    have h := Nat.mul_le_mul_right (n + m) (show 1 ≤ n from positive)
    rwa [one_mul] at h
  have hbase := base.trans (Nat.mul_le_mul_left 192 enlarge)
  have hround := Nat.mul_le_mul_left n rounds
  unfold routeScanCharge
  cases comparableInputs R I J with
  | true =>
    simp only [ite_true, Nat.add_zero]
    exact hbase.trans (Nat.mul_le_mul_right _ (by decide : 192 ≤ 256))
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have h := Nat.add_le_add hbase (show 2 * n * pruningCharge n g.entries ≤
        64 * (n * (n + m)) by
      calc
        _ = n * (2 * pruningCharge n g.entries) := by ring
        _ ≤ n * (64 * (n + m)) := hround
        _ = _ := by ring)
    exact h.trans_eq (by ring)

/-- The two traversal frontiers and masks are linear in vertices, and incidence lists
occupy at most all adjacency entries. The route retains a fixed number of such buffers. -/
def routeStorageCharge (vertices entries : ℕ) : ℕ := 40 * vertices + 4 * entries

theorem route_storage_bound (g : ListedGraph n) :
    routeStorageCharge n g.entries ≤ 40 * (n + g.toSimpleGraph.edgeFinset.card) := by
  rw [g.entries_eq_twice_edges]
  unfold routeStorageCharge
  omega

end TwoMoveBipartite
