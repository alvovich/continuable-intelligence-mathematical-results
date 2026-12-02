import TokenSlidingDistances.Shortest.RegionPartition
import TokenSlidingDistances.Shortest.Hull
namespace TokenSlidingDistances

/-- Solve the split-line interval service problem on the smallest necessary hull.
The result is exact among every valid service walk, including walks that leave the hull. -/
theorem interval_service_shortest {k s t : ℕ} (hs : s ≤ k) (ht : t ≤ k)
    (up down : Finset (ℕ × ℕ))
    (hUp : ∀ d ∈ up, 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k)
    (hDown : ∀ d ∈ down, 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k)
    (hOpp : OppositeDisjoint up down) :
    ∃ word : List (Bool × ℕ),
      Walk (LoggedEdge SplitEdge) word.length (s, []) (t, word) ∧
      (∀ e ∈ word, 0 < e.2 ∧ e.2 ≤ k) ∧
      servesUpBlock up word ∧ servesDownBlock down word ∧
      ∀ {n other}, Walk (LoggedEdge SplitEdge) n (s, []) (t, other) →
        servesUpBlock up other → servesDownBlock down other → word.length ≤ n := by
  let points := hullPoints s t up down
  let hn : points.Nonempty := hullPoints_nonempty s t up down
  let a := points.min' hn
  let b := points.max' hn
  have hSa : s ∈ points := by simp [points, hullPoints]
  have hTa : t ∈ points := by simp [points, hullPoints]
  have hsm : a ≤ s := Finset.min'_le points s hSa
  have hsb : s ≤ b := Finset.le_max' points s hSa
  have htm : a ≤ t := Finset.min'_le points t hTa
  have htb : t ≤ b := Finset.le_max' points t hTa
  have hBoth (d : ℕ × ℕ) (hd : d ∈ up ∪ down) :
      0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k :=
    (Finset.mem_union.mp hd).elim (hUp d) (hDown d)
  have hRange (d : ℕ × ℕ) (hd : d ∈ up ∪ down) :
      a < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ b := by
    have hlo : d.1 - 1 ∈ points := by
      unfold points hullPoints
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
    have hhi : d.2 ∈ points := by
      unfold points hullPoints
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)))
    have hb := hBoth d hd
    have hlow : a ≤ d.1 - 1 := Finset.min'_le points _ hlo
    exact ⟨by omega, hb.2.1, Finset.le_max' points _ hhi⟩
  have hbk : b ≤ k := by
    apply Finset.max'_le
    intro x hx
    change x ∈ hullPoints s t up down at hx
    simp only [hullPoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact hs
    · exact ht
    · have hb := hBoth d (Finset.mem_union.mpr hd)
      omega
    · exact (hBoth d (Finset.mem_union.mpr hd)).2.2
  obtain ⟨opt⟩ := optimal_regions_exist (b - a) a b s t rfl hsm hsb htm htb
    up down (fun d hd => hRange d (Finset.mem_union_left _ hd))
    (fun d hd => hRange d (Finset.mem_union_right _ hd)) hOpp
  refine ⟨opt.word, opt.walk, ?_, opt.serve_up, opt.serve_down, ?_⟩
  · intro e he
    obtain ⟨hlo, hhi⟩ := opt.tag_range e he
    exact ⟨Nat.zero_lt_of_lt hlo, hhi.trans hbk⟩
  · intro n other hwalk hU hD
    have hPos : ∀ d ∈ up ∪ down, 0 < d.1 := fun d hd => (hBoth d hd).1
    have hav := hull_point_visited hwalk hU hD hPos (Finset.min'_mem points hn)
    have hbv := hull_point_visited hwalk hU hD hPos (Finset.max'_mem points hn)
    exact opt.minimal hwalk (fun i ha hi => two_visits_force_hull_hits hav hbv i ha hi) hU hD

end TokenSlidingDistances
