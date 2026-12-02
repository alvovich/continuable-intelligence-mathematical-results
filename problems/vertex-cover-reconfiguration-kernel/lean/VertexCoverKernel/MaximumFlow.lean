import ResidualFlow.ResidualCutCost

/-! # Retaining the actual saturated flow found by unit augmentation -/

namespace VertexCoverKernel

open Finset ResidualFlow

variable {A V : Type*} [LinearOrder A] [LinearOrder V] [DecidableEq V] [Fintype V]
variable (tail head : A → V)

structure FlowSearchResult (A : Type*) where
  selected : Finset A
  added : ℕ
  calls : ℕ

/-- Stop at the first failed augmentation, retaining the last flow and query count. -/
def searchMaximumFlow (S : Finset A) (p q : V) : ℕ → Finset A → FlowSearchResult A :=
  Nat.rec (fun U => ⟨U, 0, 0⟩) fun _ rec U =>
    match augmentOnce tail head S U p q with
    | none => ⟨U, 0, 1⟩
    | some W =>
      let answer := rec W
      ⟨answer.selected, answer.added + 1, answer.calls + 1⟩

theorem searchMaximumFlow_succ (S : Finset A) (p q : V) (fuel : ℕ) (U : Finset A) :
    searchMaximumFlow tail head S p q (fuel + 1) U =
      match augmentOnce tail head S U p q with
      | none => ⟨U, 0, 1⟩
      | some W =>
        let answer := searchMaximumFlow tail head S p q fuel W
        ⟨answer.selected, answer.added + 1, answer.calls + 1⟩ := rfl

theorem searchMaximumFlow_spec {S U : Finset A} {p q : V} {initial : ℕ}
    (hU : UnitFlow tail head S U p q initial) (fuel : ℕ) :
    let r := searchMaximumFlow tail head S p q fuel U
    UnitFlow tail head S r.selected p q (initial + r.added) ∧
      r.added ≤ fuel ∧ r.calls ≤ fuel ∧
      (r.added < fuel → ¬ ∃ n, Walk
        (fun x y => residualEdge tail head S r.selected x y = true) n p q) := by
  induction fuel generalizing U initial with
  | zero =>
    change UnitFlow tail head S U p q (initial + 0) ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ (0 < 0 → _)
    exact ⟨by simpa using hU, le_rfl, le_rfl, fun h => False.elim (lt_irrefl _ h)⟩
  | succ fuel ih =>
    dsimp only
    rw [searchMaximumFlow_succ]
    cases h : augmentOnce tail head S U p q with
    | none =>
      simp only [Nat.add_zero]
      refine ⟨hU, by omega, by omega, fun _ hasPath => ?_⟩
      obtain ⟨W, hW, _⟩ := augmentOnce_complete tail head hU hasPath
      rw [h] at hW
      cases hW
    | some W =>
      have hFlow := augmentOnce_sound tail head hU h
      have hI := ih hFlow
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hI
      let z := searchMaximumFlow tail head S p q fuel W
      change UnitFlow tail head S z.selected p q ((initial + 1) + z.added) at h₁
      change UnitFlow tail head S z.selected p q (initial + (z.added + 1)) ∧
        z.added + 1 ≤ fuel + 1 ∧ z.calls + 1 ≤ fuel + 1 ∧
        (z.added + 1 < fuel + 1 → _) 
      rw [show initial + (z.added + 1) = (initial + 1) + z.added by omega]
      exact ⟨h₁, Nat.succ_le_succ h₂, Nat.succ_le_succ h₃,
        fun hlt => h₄ (Nat.lt_of_succ_lt_succ hlt)⟩

/-- The finite arc count bounds the searches needed to reach an actual residual maximum. -/
def maximumFlow (S : Finset A) (p q : V) : FlowSearchResult A :=
  searchMaximumFlow tail head S p q (S.card + 1) ∅

theorem maximumFlow_spec (S : Finset A) {p q : V} (hpq : p ≠ q) :
    let r := maximumFlow tail head S p q
    UnitFlow tail head S r.selected p q r.added ∧ r.calls ≤ S.card + 1 ∧
      ¬ ∃ n, Walk (fun x y => residualEdge tail head S r.selected x y = true) n p q := by
  let r := maximumFlow tail head S p q
  have ⟨hf, _, hCalls, hStop⟩ := searchMaximumFlow_spec tail head
    (unitFlow_empty tail head S p q) (S.card + 1)
  change UnitFlow tail head S r.selected p q (0 + r.added) at hf
  have flow : UnitFlow tail head S r.selected p q r.added := by simpa only [Nat.zero_add] using hf
  have hbound := unitFlow_le_cut tail head flow (X := {q})
    (by simpa only [mem_singleton] using hpq) (mem_singleton_self q)
  have hlt : r.added < S.card + 1 :=
    Nat.lt_succ_of_le (hbound.trans (card_le_card (filter_subset _ _)))
  exact ⟨flow, hCalls, hStop hlt⟩

end VertexCoverKernel
