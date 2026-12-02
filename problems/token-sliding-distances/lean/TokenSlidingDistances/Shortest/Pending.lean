import TokenSlidingDistances.Shortest.Threshold
namespace TokenSlidingDistances

/-- The unfulfilled slots of a single increasing run at a fixed threshold. -/
def pendingUp {k : ℕ} (run : Finset (Fin k)) (v x : Fin k → ℕ) (c : ℕ) : Finset (Fin k) :=
  run.filter fun i => x i < c ∧ c ≤ v i

theorem mem_pendingUp {k : ℕ} {run : Finset (Fin k)} {v x : Fin k → ℕ} {c : ℕ}
    {i : Fin k} :
    i ∈ pendingUp run v x c ↔ i ∈ run ∧ x i < c ∧ c ≤ v i := Finset.mem_filter

/-- At a pending slot the next update attains the level exactly when no greater slot is pending.
The boundary hypothesis is the guarantee provided by the adjacent sign run. -/
theorem greedy_up_level_iff_max_pending {k : ℕ} {run : Finset (Fin k)}
    {v x : Fin k → ℕ} {c : ℕ} {i : Fin k}
    (hi : i ∈ pendingUp run v x c) (hx : Monotone x) (hv : Monotone v)
    (hboundary : ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ run →
      c ≤ v i → c ≤ x ⟨i.val + 1, h⟩) :
    c ≤ greedyUp x i (v i) i ↔ ∀ j ∈ pendingUp run v x c, j ≤ i := by
  have hiV := (mem_pendingUp.mp hi).2.2
  rw [greedy_up_level, and_iff_right hiV]
  constructor
  · intro hs j hj
    by_contra hn
    have hij : i < j := lt_of_not_ge hn
    have hnext : i.val + 1 < k := (Nat.succ_le_of_lt hij).trans_lt j.isLt
    have hle : (⟨i.val + 1, hnext⟩ : Fin k) ≤ j := Nat.succ_le_of_lt hij
    exact (not_lt_of_ge ((hs hnext).trans (hx hle))) (mem_pendingUp.mp hj).2.1
  · intro hmax hnext
    let j : Fin k := ⟨i.val + 1, hnext⟩
    by_cases hj : j ∈ run
    · by_contra hn
      have hlt : i < j := Nat.lt_succ_self _
      exact (not_le_of_gt hlt)
        (hmax j (mem_pendingUp.mpr ⟨hj, lt_of_not_ge hn, hiV.trans (hv hlt.le)⟩))
    · exact hboundary hnext hj hiV

theorem pending_up_update {k : ℕ} {run : Finset (Fin k)}
    {v x : Fin k → ℕ} {c : ℕ} {i : Fin k} (hx : Monotone x) (hv : Monotone v)
    (hcap : x i ≤ v i)
    (hboundary : ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ run →
      c ≤ v i → c ≤ x ⟨i.val + 1, h⟩) :
    pendingUp run v (greedyUp x i (v i)) c =
      if i ∈ pendingUp run v x c ∧ (∀ j ∈ pendingUp run v x c, j ≤ i)
      then (pendingUp run v x c).erase i else pendingUp run v x c := by
  classical
  have hmono : x i ≤ greedyUp x i (v i) i := by
    apply (greedy_up_level x i (v i) (x i)).2
    exact ⟨hcap, fun h => hx (show i ≤ (⟨i.val + 1, h⟩ : Fin k) from Nat.le_succ _)⟩
  ext j
  by_cases hj : j = i
  · subst j
    by_cases hi : i ∈ pendingUp run v x c
    · obtain ⟨hri, _, hvi⟩ := mem_pendingUp.mp hi
      rw [mem_pendingUp]
      by_cases hm : ∀ j ∈ pendingUp run v x c, j ≤ i
      · have hu := (greedy_up_level_iff_max_pending hi hx hv hboundary).2 hm
        rw [if_pos ⟨hi, hm⟩]
        simp [not_lt_of_ge hu]
      · have hlt := lt_of_not_ge (fun hu => hm
          ((greedy_up_level_iff_max_pending hi hx hv hboundary).1 hu))
        rw [if_neg (fun h => hm h.2)]
        simp [hi, hlt, hri, hvi]
    · rw [mem_pendingUp] at hi ⊢
      have hnot : ¬(i ∈ run ∧ greedyUp x i (v i) i < c ∧ c ≤ v i) := by
        rintro ⟨hri, hlt, hvi⟩
        exact hi ⟨hri, hmono.trans_lt hlt, hvi⟩
      simp [hnot, mem_pendingUp, hi]
  · have he : j ∈ pendingUp run v (greedyUp x i (v i)) c ↔ j ∈ pendingUp run v x c := by
      simp only [mem_pendingUp, greedy_up_frozen _ _ _ _ hj]
    rw [he]
    split <;> simp [hj]

end TokenSlidingDistances
