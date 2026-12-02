import TokenSlidingDistances.Shortest.MixedGreedy
import TokenSlidingDistances.Shortest.RunGuard
open scoped List

namespace TokenSlidingDistances

/-- A run of upward-moving slots may end only where the next slot is stationary or descending. -/
def IsUpRun {k : ℕ} (run : Finset (Fin k)) (u v : Fin k → ℕ) : Prop :=
  (∀ i ∈ run, u i < v i) ∧
  ∀ i ∈ run, ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ run →
      v ⟨i.val + 1, h⟩ ≤ u ⟨i.val + 1, h⟩

theorem pendingUp_agrees {k : ℕ} {run : Finset (Fin k)}
    {v x y : Fin k → ℕ} {c : ℕ} (h : ∀ i ∈ run, x i = y i) :
    pendingUp run v x c = pendingUp run v y c := by
  ext i
  by_cases hi : i ∈ run
  · simp only [mem_pendingUp, h i hi]
  · simp [mem_pendingUp, hi]

theorem mixed_step_up_word {k : ℕ} {run : Finset (Fin k)} {u v x : Fin k → ℕ}
    (hRun : IsUpRun run u v) (hv : Monotone v) (hx : Monotone x)
    (hbox : endpointBox u v x) (c : ℕ) (ev : Bool × Fin k) :
    descendingWord (pendingUp run v (mixedUpdate u v x ev) c) =
      if ev.1 then serveOne (descendingWord (pendingUp run v x c)) ev.2
      else descendingWord (pendingUp run v x c) := by
  obtain ⟨dir, i⟩ := ev
  have hs := (mixed_level_step hx hbox (dir,i)).1
  cases dir
  · have he : ∀ j ∈ run, mixedUpdate u v x (false,i) j = x j := by
      intro j hj
      by_cases heq : j = i
      · subst j
        have h : ¬v i < u i := not_lt_of_ge (hRun.1 i hj).le
        simp only [mixedUpdate, Bool.false_eq_true, if_false, if_neg h]
      · exact hs.unchanged j heq
    exact congrArg descendingWord (pendingUp_agrees he)
  · by_cases hi : i ∈ run
    · have h := hRun.1 i hi
      have hcap : x i ≤ v i := (max_eq_right h.le) ▸ (hbox i).2
      have hb := up_boundary_of_endpoint_box hv (fun j => (hbox j).1) hRun.2 hi (c := c)
      change descendingWord (pendingUp run v
        (if u i < v i then greedyUp x i (v i) else x) c) = _
      rw [if_pos h]
      exact descending_pending_update hx hv hcap hb
    · have hsame : pendingUp run v (mixedUpdate u v x (true,i)) c = pendingUp run v x c :=
        pendingUp_agrees fun j hj => hs.unchanged j (fun he => hi (by simpa only [he] using hj))
      rw [hsame]
      change _ = serveOne _ i
      apply Eq.symm
      apply serveOne_no_change
      intro h
      exact hi (mem_pendingUp.mp (descendingWord_head_iff.mp h).1).1

/-- The events of the opposite direction and events on other runs do not change the level test. -/
theorem mixed_trace_up_word {k : ℕ} {run : Finset (Fin k)} {u v x : Fin k → ℕ}
    (hRun : IsUpRun run u v) (hv : Monotone v) (hx : Monotone x)
    (hbox : endpointBox u v x) (c : ℕ) (trace : List (Bool × Fin k)) :
    descendingWord (pendingUp run v (trace.foldl (mixedUpdate u v) x) c) =
      (upIndices trace).foldl serveOne (descendingWord (pendingUp run v x c)) := by
  induction trace generalizing x with
  | nil => rfl
  | cons ev rest ih =>
    have hs := mixed_level_step hx hbox ev
    rw [List.foldl_cons, ih hs.1.ordered hs.2, mixed_step_up_word hRun hv hx hbox c ev]
    obtain ⟨dir,i⟩ := ev
    cases dir <;> rfl

theorem mixed_trace_up_attains_iff {k : ℕ} {run : Finset (Fin k)} {u v x : Fin k → ℕ}
    (hRun : IsUpRun run u v) (hv : Monotone v) (hx : Monotone x)
    (hbox : endpointBox u v x) (c : ℕ) (trace : List (Bool × Fin k)) :
    (∀ i ∈ run, c ≤ v i → c ≤ (trace.foldl (mixedUpdate u v) x) i) ↔
      descendingWord (pendingUp run v x c) <+ upIndices trace := by
  rw [← threshold_service_iff, ← mixed_trace_up_word hRun hv hx hbox]
  constructor
  · intro h
    have he : pendingUp run v (trace.foldl (mixedUpdate u v) x) c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      obtain ⟨hr, hlt, hv'⟩ := mem_pendingUp.mp hi
      exact (not_lt_of_ge (h i hr hv')) hlt
    rw [he]
    exact Finset.sort_empty _
  · intro h i hi hvc
    by_contra hn
    have hp : i ∈ pendingUp run v (trace.foldl (mixedUpdate u v) x) c :=
      mem_pendingUp.mpr ⟨hi, lt_of_not_ge hn, hvc⟩
    have hm : i ∈ descendingWord (pendingUp run v (trace.foldl (mixedUpdate u v) x) c) :=
      (Finset.mem_sort (fun a b : Fin k => b ≤ a)).2 hp
    rw [h] at hm
    exact List.not_mem_nil hm

end TokenSlidingDistances
