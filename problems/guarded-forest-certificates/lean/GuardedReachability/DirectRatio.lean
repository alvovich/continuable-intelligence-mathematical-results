import GuardedReachability.GuardExample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The failure ratio of the three-state example with the direct action

With `d` (the direct action) enabled, the valid forests are the two split forests and the
direct forest, and the only bad forest sends the start to the trap with the split action.
For the ranks `r_d = 0`, `r_a = 1` formula (1) gives `q_r(ε) = ε / (2 (1 + ε))`.
-/

namespace GuardedReachability

namespace ThreeAction

open State Action

theorem prod_states (f : State → ℝ) : (∏ v, f v) = f start * (f goal * f trap) := by
  change (∏ v ∈ ({start, goal, trap} : Finset State), f v) = _
  rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
  · simp
  · simp

theorem selection_ext {F G : Selection State Action}
    (hn : ∀ v, F.next v = G.next v) (hl : ∀ v, F.label v = G.label v) : F = G := by
  cases F
  cases G
  simp only [Selection.mk.injEq]
  exact ⟨funext hn, funext hl⟩

/-- With the direct action enabled, the valid forests are exactly the two split forests and
the direct forest. -/
theorem direct_valid_iff (F : Selection State Action) :
    F.Valid (context false true) ↔
      F = splitForest goal ∨ F = splitForest trap ∨ F = directForest := by
  constructor
  · intro hF
    have hgoal := hF.1 goal
    have htrap := hF.1 trap
    have hstart := hF.1 start
    rw [if_neg (show (context false true).root goal ≠ none by decide)] at hgoal
    rw [if_neg (show (context false true).root trap ≠ none by decide)] at htrap
    rw [if_pos (show (context false true).root start = none by decide)] at hstart
    obtain ⟨a, ha, hen, hp⟩ := hstart
    have hen' : a = split ∨ a = direct := by simpa [context] using hen
    have hrest (G : Selection State Action) (hGs : G.next start = F.next start)
        (hGl : G.label start = some a) (hGg : G.next goal = goal ∧ G.label goal = none)
        (hGt : G.next trap = trap ∧ G.label trap = none) : F = G := by
      apply selection_ext
      · intro v
        cases v
        · exact hGs.symm
        · rw [hgoal.1, hGg.1]
        · rw [htrap.1, hGt.1]
      · intro v
        cases v
        · rw [ha, hGl]
        · rw [hgoal.2, hGg.2]
        · rw [htrap.2, hGt.2]
    rcases hen' with rfl | rfl
    · cases hn : F.next start with
      | start => simp [hn, context, transition] at hp
      | goal =>
        left
        exact hrest _ (by simp [splitForest, hn]) (by simp [splitForest])
          (by simp [splitForest]) (by simp [splitForest])
      | trap =>
        right; left
        exact hrest _ (by simp [splitForest, hn]) (by simp [splitForest])
          (by simp [splitForest]) (by simp [splitForest])
    · cases hn : F.next start with
      | start => simp [hn, context, transition] at hp
      | goal =>
        right; right
        exact hrest _ (by simp [directForest, hn]) (by simp [directForest])
          (by simp [directForest]) (by simp [directForest])
      | trap => simp [hn, context, transition] at hp
  · rintro (rfl | rfl | rfl)
    · exact splitForest_valid true goal (Or.inl rfl)
    · exact splitForest_valid true trap (Or.inr rfl)
    · exact directForest_valid

theorem directForest_good : directForest.Drains (context false true) start true :=
  ⟨1, by simp [context, directForest]⟩

/-- The only bad forest sends the start to the trap with the split action. -/
theorem direct_bad_iff (F : Selection State Action) :
    F.Valid (context false true) ∧ F.Drains (context false true) start false ↔
      F = splitForest trap := by
  constructor
  · rintro ⟨hF, hbad⟩
    rcases (direct_valid_iff F).1 hF with rfl | rfl | rfl
    · exact (Selection.drains_exclusive hF (splitForest_good true) hbad).elim
    · rfl
    · exact (Selection.drains_exclusive hF directForest_good hbad).elim
  · rintro rfl
    exact ⟨splitForest_valid true trap (Or.inr rfl), splitForest_bad true⟩

theorem splitForest_coefficient (target : State) (h : target = goal ∨ target = trap) :
    (splitForest target).coefficient (context false true) = 1 / 2 := by
  rw [Selection.coefficient, prod_states]
  rcases h with rfl | rfl <;> simp [context, splitForest, transition]

theorem directForest_coefficient : directForest.coefficient (context false true) = 1 := by
  rw [Selection.coefficient, prod_states]
  simp [context, directForest, transition]

theorem splitForest_exponent (target : State) (h : target = goal ∨ target = trap) :
    (splitForest target).exponent (context false true) directRanks = 1 := by
  have hv := splitForest_valid true target h
  have hc := Selection.exponent_cast (context false true) (splitForest target) directRanks
  rw [Selection.cost_eq_sum hv, sum_states] at hc
  have hr : ((splitForest target).exponent (context false true) directRanks : ℝ) = 1 := by
    rw [hc]
    simp [context, splitForest, directRanks]
  exact_mod_cast hr

theorem directForest_exponent :
    directForest.exponent (context false true) directRanks = 0 := by
  have hc := Selection.exponent_cast (context false true) directForest directRanks
  rw [Selection.cost_eq_sum directForest_valid, sum_states] at hc
  have hr : (directForest.exponent (context false true) directRanks : ℝ) = 0 := by
    rw [hc]
    simp [context, directForest, directRanks]
  exact_mod_cast hr

/-- With `d` enabled and `r_d = 0`, `r_a = 1`, formula (1) gives `q_r(ε) = ε / (2 (1 + ε))`. -/
theorem direct_failureRatio (ε : ℝ) :
    failureRatio (context false true) start directRanks ε = ε / (2 * (1 + ε)) := by
  classical
  have hsg : splitForest goal ≠ splitForest trap := fun h => by
    simpa [splitForest] using congrArg (fun F : Selection State Action => F.next start) h
  have hsd : splitForest goal ≠ directForest := fun h => by
    simpa [splitForest, directForest] using
      congrArg (fun F : Selection State Action => F.label start) h
  have htd : splitForest trap ≠ directForest := fun h => by
    simpa [splitForest, directForest] using
      congrArg (fun F : Selection State Action => F.label start) h
  have hall : forests (context false true) =
      {splitForest goal, splitForest trap, directForest} := by
    ext F
    rw [mem_forests, direct_valid_iff]
    simp
  have hbad : badForests (context false true) start = {splitForest trap} := by
    ext F
    rw [mem_badForests, direct_bad_iff]
    simp
  unfold failureRatio rankSum
  rw [hall, hbad, Finset.sum_singleton, Finset.sum_insert (by simp [hsg, hsd]),
    Finset.sum_insert (by simp [htd]), Finset.sum_singleton,
    splitForest_coefficient goal (Or.inl rfl), splitForest_coefficient trap (Or.inr rfl),
    directForest_coefficient]
  simp only [splitForest_exponent goal (Or.inl rfl), splitForest_exponent trap (Or.inr rfl),
    directForest_exponent]
  rcases eq_or_ne (1 + ε) 0 with h | h
  · have hε : ε = -1 := by linarith
    subst hε
    norm_num
  · have hd1 : 1 / 2 * ε ^ 1 + (1 / 2 * ε ^ 1 + 1 * ε ^ 0) ≠ 0 := by
      intro h'
      apply h
      simp only [pow_one, pow_zero] at h'
      linarith
    have hd2 : 2 * (1 + ε) ≠ 0 := mul_ne_zero two_ne_zero h
    rw [div_eq_div_iff hd1 hd2]
    ring

end ThreeAction

end GuardedReachability
