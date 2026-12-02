import TokenSlidingDistances.Shortest.Pending
import Mathlib.Data.Finset.Sort

open scoped List

namespace TokenSlidingDistances

/-- The pending threshold indices in their required service order. -/
def descendingWord {k : ℕ} (s : Finset (Fin k)) : List (Fin k) :=
  s.sort (· ≥ ·)

theorem descendingWord_cons_of_max {k : ℕ} {s : Finset (Fin k)} {i : Fin k}
    (hi : i ∈ s) (hm : ∀ j ∈ s, j ≤ i) :
    descendingWord s = i :: descendingWord (s.erase i) := by
  calc
    _ = descendingWord (insert i (s.erase i)) := congrArg _ (Finset.insert_erase hi).symm
    _ = _ := Finset.sort_insert _ (fun j hj => hm j (Finset.mem_of_mem_erase hj))
      (Finset.notMem_erase _ _)

theorem descendingWord_head_iff {k : ℕ} {s : Finset (Fin k)} {i : Fin k} :
    (descendingWord s).head? = some i ↔ i ∈ s ∧ ∀ j ∈ s, j ≤ i := by
  constructor
  · intro h
    cases hword : descendingWord s with
    | nil => simp [hword] at h
    | cons j tail =>
      have hji : j = i := by simpa [hword] using h
      subst j
      have hp := Finset.pairwise_sort s (· ≥ ·)
      change (descendingWord s).Pairwise (· ≥ ·) at hp
      rw [hword, List.pairwise_cons] at hp
      refine ⟨(Finset.mem_sort (fun a b : Fin k => b ≤ a)).1 ?_, ?_⟩
      · change i ∈ descendingWord s
        rw [hword]
        exact List.mem_cons_self
      · intro j hj
        have hj' : j ∈ descendingWord s := (Finset.mem_sort (fun a b : Fin k => b ≤ a)).2 hj
        rw [hword, List.mem_cons] at hj'
        obtain rfl | htail := hj'
        · exact le_rfl
        · exact hp.1 j htail
  · rintro ⟨hi, hm⟩
    rw [descendingWord_cons_of_max hi hm]
    rfl

theorem descending_pending_update {k : ℕ} {run : Finset (Fin k)}
    {v x : Fin k → ℕ} {c : ℕ} {i : Fin k} (hx : Monotone x) (hv : Monotone v)
    (hcap : x i ≤ v i)
    (hboundary : ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ run →
      c ≤ v i → c ≤ x ⟨i.val + 1, h⟩) :
    descendingWord (pendingUp run v (greedyUp x i (v i)) c) =
      serveOne (descendingWord (pendingUp run v x c)) i := by
  classical
  rw [pending_up_update hx hv hcap hboundary]
  split
  · rename_i hm
    rw [descendingWord_cons_of_max hm.1 hm.2, serveOne_match]
  · rename_i hm
    rw [serveOne_no_change _ _ (fun he => hm (descendingWord_head_iff.1 he))]

/-- A local upward event outside the run has no effect on the local threshold state. -/
def updateUpRun {k : ℕ} (run : Finset (Fin k)) (v x : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  if i ∈ run then greedyUp x i (v i) else x

/-- The projected upward trace with the local monotonicity and boundary hypotheses. -/
inductive GuardedUpTrace {k : ℕ} (run : Finset (Fin k)) (v : Fin k → ℕ) (c : ℕ) :
    List (Fin k) → (Fin k → ℕ) → (Fin k → ℕ) → Prop
  | nil (x) : GuardedUpTrace run v c [] x x
  | cons {i : Fin k} {trace : List (Fin k)} {x z : Fin k → ℕ}
      (hx : Monotone x)
      (hcap : i ∈ run → x i ≤ v i)
      (hboundary : i ∈ run → ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ run →
        c ≤ v i → c ≤ x ⟨i.val + 1, h⟩)
      (rest : GuardedUpTrace run v c trace (updateUpRun run v x i) z) :
      GuardedUpTrace run v c (i :: trace) x z

theorem pending_word_of_guarded_up_trace {k : ℕ} {run : Finset (Fin k)} {v : Fin k → ℕ}
    {c : ℕ} {trace : List (Fin k)} {x z : Fin k → ℕ}
    (hv : Monotone v) (htrace : GuardedUpTrace run v c trace x z) :
    descendingWord (pendingUp run v z c) =
      trace.foldl serveOne (descendingWord (pendingUp run v x c)) := by
  induction htrace with
  | nil => rfl
  | @cons i trace x z hx hcap hboundary rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hi : i ∈ run
    · rw [updateUpRun, if_pos hi, descending_pending_update hx hv (hcap hi) (hboundary hi)]
    · rw [updateUpRun, if_neg hi]
      exact congrArg (trace.foldl serveOne)
        (serveOne_no_change _ _ (fun he => hi (mem_pendingUp.mp
          (descendingWord_head_iff.1 he).1).1)).symm

/-- Exact directional threshold-word bridge for the projected ordered run. -/
theorem guarded_up_trace_attains_level_iff {k : ℕ}
    {run : Finset (Fin k)} {v : Fin k → ℕ} {c : ℕ}
    {trace : List (Fin k)} {x z : Fin k → ℕ}
    (hv : Monotone v) (htrace : GuardedUpTrace run v c trace x z) :
    (∀ j ∈ run, c ≤ v j → c ≤ z j) ↔ (descendingWord (pendingUp run v x c)) <+ trace := by
  rw [← threshold_service_iff, ← pending_word_of_guarded_up_trace hv htrace]
  constructor
  · intro h
    have hp : pendingUp run v z c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro j hj
      obtain ⟨hr, hz, hvj⟩ := mem_pendingUp.mp hj
      exact (not_lt_of_ge (h j hr hvj)) hz
    simp [descendingWord, hp]
  · intro h j hj hvj
    by_contra hn
    have hp : j ∈ pendingUp run v z c := mem_pendingUp.mpr ⟨hj, lt_of_not_ge hn, hvj⟩
    have hword : j ∈ descendingWord (pendingUp run v z c) :=
      (Finset.mem_sort (fun a b : Fin k => b ≤ a)).2 hp
    rw [h] at hword
    exact List.not_mem_nil hword

end TokenSlidingDistances
