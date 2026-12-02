import TokenSlidingDistances.Shortest.RunWord
namespace TokenSlidingDistances

/-- At the right boundary of an increasing run, the opposite-sign endpoint box supplies
the threshold comparison needed by the projected greedy rule. -/
theorem up_boundary_of_endpoint_box {k : ℕ} {run : Finset (Fin k)}
    {u v x : Fin k → ℕ} (hv : Monotone v) (hbox : ∀ j, min (u j) (v j) ≤ x j)
    (hexit : ∀ i ∈ run, ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ run →
      v ⟨i.val + 1, h⟩ ≤ u ⟨i.val + 1, h⟩) {i : Fin k} (hi : i ∈ run)
    {c : ℕ} (hn : i.val + 1 < k) (hnot : (⟨i.val + 1, hn⟩ : Fin k) ∉ run)
    (hc : c ≤ v i) : c ≤ x ⟨i.val + 1, hn⟩ := by
  let j : Fin k := ⟨i.val + 1, hn⟩
  have hle : i ≤ j := Nat.le_succ _
  have hex := hexit i hi hn hnot
  change v j ≤ u j at hex
  have hb := hbox j
  change min (u j) (v j) ≤ x j at hb
  rw [min_eq_right hex] at hb
  exact (hc.trans (hv hle)).trans hb

end TokenSlidingDistances
