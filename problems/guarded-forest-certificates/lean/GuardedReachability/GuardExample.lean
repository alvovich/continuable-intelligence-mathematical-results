import GuardedReachability.Policy
import Mathlib.Tactic.NormNum

namespace GuardedReachability

namespace ThreeAction

inductive State where
  | start | goal | trap
  deriving DecidableEq

inductive Action where
  | split | escape | direct
  deriving DecidableEq

open State Action

instance : Fintype State := ⟨{start, goal, trap}, by intro v; cases v <;> decide⟩
instance : Fintype Action := ⟨{split, escape, direct}, by intro a; cases a <;> decide⟩

@[simp] theorem start_ne_goal : start ≠ goal := by decide
@[simp] theorem start_ne_trap : start ≠ trap := by decide
@[simp] theorem goal_ne_start : goal ≠ start := by decide
@[simp] theorem goal_ne_trap : goal ≠ trap := by decide
@[simp] theorem trap_ne_start : trap ≠ start := by decide
@[simp] theorem trap_ne_goal : trap ≠ goal := by decide
@[simp] theorem split_ne_escape : split ≠ escape := by decide
@[simp] theorem split_ne_direct : split ≠ direct := by decide
@[simp] theorem escape_ne_split : escape ≠ split := by decide
@[simp] theorem escape_ne_direct : escape ≠ direct := by decide
@[simp] theorem direct_ne_split : direct ≠ split := by decide
@[simp] theorem direct_ne_escape : direct ≠ escape := by decide

theorem sum_states (f : State → ℝ) : (∑ v, f v) = f start + (f goal + f trap) := by
  change (∑ v ∈ ({start, goal, trap} : Finset State), f v) = _
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp
  · simp

/-- A blind transition law. Split sends the start equally to goal and trap.
Escape loops at the start and frees the trap. Direct sends the start to goal. -/
noncomputable def transition (v : State) (a : Action) (w : State) : ℝ :=
  if v = goal then if w = goal then 1 else 0
  else if v = trap then
    if a = escape then if w = goal then 1 else 0
    else if w = trap then 1 else 0
  else if a = split then if w = goal ∨ w = trap then 1 / 2 else 0
  else if a = escape then if w = start then 1 else 0
  else if w = goal then 1 else 0

noncomputable def context (withEscape withDirect : Bool) : Context State Action where
  root v := if v = goal then some true
    else if v = trap ∧ withEscape = false then some false else none
  enabled a := a = split ∨ (a = escape ∧ withEscape = true) ∨
    (a = direct ∧ withDirect = true)
  transition := transition

def splitForest (target : State) : Selection State Action where
  next v := if v = start then target else v
  label v := if v = start then some split else none

def directForest : Selection State Action where
  next v := if v = start then goal else v
  label v := if v = start then some direct else none

def escapeForest : Selection State Action where
  next v := if v = goal then v else goal
  label v := if v = goal then none else if v = start then some split else some escape

theorem transition_nonneg (v : State) (a : Action) (w : State) :
    0 ≤ transition v a w := by
  unfold transition
  split_ifs <;> norm_num

theorem transition_total (v : State) (a : Action) :
    ∑ w, transition v a w = 1 := by
  cases v <;> cases a <;>
    norm_num [sum_states, transition]

theorem splitForest_valid (withDirect : Bool) (target : State)
    (h : target = goal ∨ target = trap) :
    (splitForest target).Valid (context false withDirect) := by
  constructor
  · intro v
    cases v
    · rcases h with rfl | rfl <;>
        norm_num [context, splitForest, transition]
    · simp [context, splitForest]
    · simp [context, splitForest]
  · intro v
    cases v
    · refine ⟨1, ?_⟩
      rcases h with rfl | rfl <;> simp [context, splitForest]
    · exact ⟨0, by simp [context]⟩
    · exact ⟨0, by simp [context]⟩

theorem splitForest_good (withDirect : Bool) :
    (splitForest goal).Drains (context false withDirect) start true :=
  ⟨1, by simp [context, splitForest]⟩

theorem splitForest_bad (withDirect : Bool) :
    (splitForest trap).Drains (context false withDirect) start false :=
  ⟨1, by simp [context, splitForest]⟩

theorem zero_row_forced (withDirect : Bool) :
    ForcesRow (context false withDirect) start (splitForest goal) (splitForest trap)
      (fun _ => 0) := by
  refine ⟨splitForest_valid withDirect trap (Or.inr rfl), splitForest_bad withDirect, ?_⟩
  intro a
  have heq : (splitForest trap).count (context false withDirect) a =
      (splitForest goal).count (context false withDirect) a := rfl
  simp [heq]

/-- The same zero row still rejects the same good branch after enabling direct. -/
theorem split_branch_rejected (withDirect : Bool) :
    ¬ ∃ r, Feasible (context false withDirect) start (splitForest goal) r := by
  rintro ⟨r, hr⟩
  have h := forced_row (zero_row_forced withDirect) hr
  norm_num at h

/-- With only the split action, the zero conflict covers every good branch. -/
theorem split_support_rejected :
    ¬ ∃ G r, Feasible (context false false) start G r := by
  rintro ⟨G, r, h⟩
  have hs := h.1.1 start
  have hstart : (context false false).root start = none := by decide
  rw [if_pos hstart] at hs
  obtain ⟨a, ha, he, _⟩ := hs
  have hae : a = split := by simpa [context] using he
  have hg := h.2.2.2 (splitForest trap) (splitForest_valid false trap (Or.inr rfl))
    (splitForest_bad false)
  rw [Selection.cost_eq_sum (splitForest_valid false trap (Or.inr rfl)),
    Selection.cost_eq_sum h.1] at hg
  rw [hae] at ha
  simp [sum_states, context, splitForest, ha] at hg
  norm_num at hg

theorem directForest_valid : directForest.Valid (context false true) := by
  constructor
  · intro v
    cases v <;> (norm_num [context, directForest, transition]; try simp)
  · intro v
    cases v
    · exact ⟨1, by simp [context, directForest]⟩
    · exact ⟨0, by simp [context]⟩
    · exact ⟨0, by simp [context]⟩

def directRanks (a : Action) : ℕ := if a = split then 1 else 0

theorem direct_branch_feasible :
    Feasible (context false true) start directForest (fun a => directRanks a) := by
  have hG := directForest_valid
  refine ⟨hG, ⟨1, by simp [context, directForest]⟩,
    fun a => Nat.cast_nonneg (directRanks a), ?_⟩
  intro B hB hbad
  have hs := hB.1 start
  have hstart : (context false true).root start = none := by decide
  rw [if_pos hstart] at hs
  obtain ⟨a, ha, he, hp⟩ := hs
  have ha' : a = split ∨ a = direct := by simpa [context] using he
  have hlabel : B.label start = some split := by
    rcases ha' with h | h
    · rwa [h] at ha
    · have hnext : B.next start = goal := by
        by_contra hn
        norm_num [context, transition, h,
          hn] at hp
      have hg : B.Drains (context false true) start true :=
        ⟨1, by simp [hnext, context]⟩
      exact (Selection.drains_exclusive hB hg hbad).elim
  rw [Selection.cost_eq_sum hB, Selection.cost_eq_sum hG]
  norm_num [sum_states, context, hlabel, directForest, directRanks]
  simp

theorem escapeForest_valid : escapeForest.Valid (context true false) := by
  constructor
  · intro v
    cases v <;> (norm_num [context, escapeForest, transition]; try simp)
  · intro v
    cases v
    · exact ⟨1, by simp [context, escapeForest]⟩
    · exact ⟨0, by simp [context]⟩
    · exact ⟨1, by simp [context, escapeForest]⟩

/-- The trap is no longer a bad root after enabling escape. -/
theorem escape_no_bad (F : Selection State Action) :
    ¬ F.Drains (context true false) start false := by
  rintro ⟨n, hn⟩
  by_cases hg : (F.next^[n]) start = goal <;> simp [context, hg] at hn

theorem escape_branch_feasible : Feasible (context true false) start escapeForest (fun _ => 0) :=
  ⟨escapeForest_valid, ⟨1, by simp [context, escapeForest]⟩,
    fun _ => le_rfl, fun F _ hbad => (escape_no_bad F hbad).elim⟩

theorem old_bad_guard_fails :
    ¬ ForcesRow (context true false) start escapeForest (splitForest trap) (fun _ => 0) :=
  fun h => escape_no_bad _ h.2.1

end ThreeAction

end GuardedReachability
