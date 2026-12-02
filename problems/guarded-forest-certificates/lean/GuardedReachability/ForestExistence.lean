import GuardedReachability.Forests
import Mathlib.Logic.Relation

/-! # Existence of an action-labelled forest

If every state has a positive path to a root, choose at each nonroot a successor that
decreases the distance to the root set, together with a positive label for that edge.
The result is a valid action-labelled forest.
-/

namespace GuardedReachability

variable {V A : Type*}

/-- An edge of the positive support graph: some enabled label has positive weight. -/
def PositiveEdge (C : Context V A) (v w : V) : Prop :=
  ∃ a, C.enabled a ∧ 0 < C.transition v a w

/-- A positive path of exactly `n` edges from `v` to a root. -/
def ReachesRootIn (C : Context V A) : ℕ → V → Prop
  | 0, v => C.root v ≠ none
  | n + 1, v => ∃ w, PositiveEdge C v w ∧ ReachesRootIn C n w

theorem exists_reachesRootIn {C : Context V A} {v w : V} (hw : C.root w ≠ none)
    (h : Relation.ReflTransGen (PositiveEdge C) v w) : ∃ n, ReachesRootIn C n v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hw⟩
  | head hvu _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hvu, hn⟩

section Distance

variable (C : Context V A)
  (hpath : ∀ v, ∃ w, C.root w ≠ none ∧ Relation.ReflTransGen (PositiveEdge C) v w)

/-- The distance to the root set in the positive support graph. -/
noncomputable def rootDistance (v : V) : ℕ := by
  classical
  exact Nat.find (exists_reachesRootIn (hpath v).choose_spec.1 (hpath v).choose_spec.2)

theorem rootDistance_spec (v : V) : ReachesRootIn C (rootDistance C hpath v) v := by
  classical
  unfold rootDistance
  exact Nat.find_spec (exists_reachesRootIn (hpath v).choose_spec.1 (hpath v).choose_spec.2)

theorem rootDistance_le {v : V} {n : ℕ} (h : ReachesRootIn C n v) :
    rootDistance C hpath v ≤ n := by
  classical
  unfold rootDistance
  exact Nat.find_min' _ h

/-- At a nonroot some positive edge decreases the distance to the root set. -/
theorem exists_descent {v : V} (hv : C.root v = none) :
    ∃ p : V × A, C.enabled p.2 ∧ 0 < C.transition v p.2 p.1 ∧
      rootDistance C hpath p.1 < rootDistance C hpath v := by
  have hs := rootDistance_spec C hpath v
  cases hd : rootDistance C hpath v with
  | zero =>
    rw [hd] at hs
    exact absurd hv hs
  | succ n =>
    rw [hd] at hs
    obtain ⟨w, ⟨a, ha, hp⟩, hw⟩ := hs
    exact ⟨(w, a), ha, hp, Nat.lt_succ_of_le (rootDistance_le C hpath hw)⟩

/-- The forest that follows a distance-decreasing positive edge at every nonroot. -/
noncomputable def descentForest : Selection V A where
  next v := if hv : C.root v = none then (exists_descent C hpath hv).choose.1 else v
  label v := if hv : C.root v = none then some (exists_descent C hpath hv).choose.2 else none

theorem descentForest_next_lt {v : V} (hv : C.root v = none) :
    rootDistance C hpath ((descentForest C hpath).next v) < rootDistance C hpath v := by
  simp only [descentForest, dif_pos hv]
  exact (exists_descent C hpath hv).choose_spec.2.2

theorem descentForest_valid : (descentForest C hpath).Valid C := by
  constructor
  · intro v
    by_cases hv : C.root v = none
    · rw [if_pos hv]
      refine ⟨(exists_descent C hpath hv).choose.2, ?_, (exists_descent C hpath hv).choose_spec.1,
        ?_⟩
      · simp only [descentForest, dif_pos hv]
      · simp only [descentForest, dif_pos hv]
        exact (exists_descent C hpath hv).choose_spec.2.1
    · rw [if_neg hv]
      exact ⟨by simp only [descentForest, dif_neg hv], by simp only [descentForest, dif_neg hv]⟩
  · intro v
    induction hd : rootDistance C hpath v using Nat.strong_induction_on generalizing v with
    | _ m ih =>
      by_cases hv : C.root v = none
      · obtain ⟨n, hn⟩ := ih _ (hd ▸ descentForest_next_lt C hpath hv) _ rfl
        exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
      · exact ⟨0, hv⟩

/-- An action-labelled forest exists: choosing at each nonroot a successor that decreases
the distance to the root set, with a positive label for that edge, gives a valid forest. -/
theorem exists_valid_forest :
    ∃ F : Selection V A, F.Valid C ∧
      ∀ v, C.root v = none → rootDistance C hpath (F.next v) < rootDistance C hpath v :=
  ⟨descentForest C hpath, descentForest_valid C hpath, fun _ hv => descentForest_next_lt C hpath hv⟩

end Distance

end GuardedReachability
