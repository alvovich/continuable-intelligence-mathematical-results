import TokenSlidingDistances.Shortest.RegionLeaves
import TokenSlidingDistances.Shortest.Partition
namespace TokenSlidingDistances

private theorem empty_demands_of_zero {a : ℕ} {ds : Finset (ℕ × ℕ)}
    (h : demandsInBlock a a ds) : ds = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  have hr := h d hd
  omega

private theorem single_demands_value {a : ℕ} {ds : Finset (ℕ × ℕ)}
    (h : demandsInBlock a (a + 1) ds) :
    ds = ∅ ∨ ds = {(a + 1, a + 1)} := by
  by_cases he : (a + 1, a + 1) ∈ ds
  · apply Or.inr
    ext d
    constructor
    · intro hd
      have hr := h d hd
      apply Finset.mem_singleton.mpr
      exact Prod.ext (by omega) (by omega)
    · intro hd
      have hd' := Finset.mem_singleton.mp hd
      rwa [hd']
  · apply Or.inl
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hr := h d hd
    have hh : d = (a + 1, a + 1) := Prod.ext (by omega) (by omega)
    exact he (hh ▸ hd)

private theorem singleton_region_exists {a s t : ℕ} {up down : Finset (ℕ × ℕ)}
    (hsa : a ≤ s) (hsb : s ≤ a + 1) (hta : a ≤ t) (htb : t ≤ a + 1)
    (hu : demandsInBlock a (a + 1) up) (hd : demandsInBlock a (a + 1) down)
    (hop : OppositeDisjoint up down) : Nonempty (OptimalRegion a (a + 1) s t up down) := by
  let p := decide (s = a + 1)
  let q := decide (t = a + 1)
  have hp : a + p.toNat = s := by
    by_cases h : s = a + 1
    · simp [p, h]
    · have hs : s = a := by omega
      simp [p, hs]
  have hq : a + q.toNat = t := by
    by_cases h : t = a + 1
    · simp [q, h]
    · have h' : t = a := by omega
      simp [q, h']
  obtain hU | hU := single_demands_value hu
  · obtain hD | hD := single_demands_value hd
    · rw [hU, hD, ← hp, ← hq]
      exact ⟨singleton_optimal_region a p q none⟩
    · rw [hU, hD, ← hp, ← hq]
      exact ⟨singleton_optimal_region a p q (some false)⟩
  · obtain hD | hD := single_demands_value hd
    · rw [hU, hD, ← hp, ← hq]
      exact ⟨singleton_optimal_region a p q (some true)⟩
    · have h := hop (a + 1, a + 1) (hU ▸ Finset.mem_singleton_self _)
        (a + 1, a + 1) (hD ▸ Finset.mem_singleton_self _)
      omega

private def leftDemands (m : ℕ) (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  s.filter fun d => d.2 ≤ m

private def rightDemands (m : ℕ) (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  s.filter fun d => ¬d.2 ≤ m

private theorem demand_pieces (m : ℕ) (s : Finset (ℕ × ℕ)) :
    leftDemands m s ∪ rightDemands m s = s :=
  Finset.filter_union_filter_not_eq _ _

private theorem left_demand_range {a m b : ℕ} {s : Finset (ℕ × ℕ)}
    (h : demandsInBlock a b s) : demandsInBlock a m (leftDemands m s) := by
  intro d hd
  obtain ⟨hm, hside⟩ := Finset.mem_filter.mp hd
  exact ⟨(h d hm).1, (h d hm).2.1, hside⟩

private theorem right_demand_range {a m b : ℕ} {s : Finset (ℕ × ℕ)}
    (h : demandsInBlock a b s) (hcut : DemandCut m s) :
    demandsInBlock m b (rightDemands m s) := by
  intro d hd
  obtain ⟨hm, hside⟩ := Finset.mem_filter.mp hd
  exact ⟨(hcut d hm).resolve_left hside, (h d hm).2⟩

private theorem oppositeDisjoint_of_subset {u d u' d' : Finset (ℕ × ℕ)}
    (h : OppositeDisjoint u d) (hu : u' ⊆ u) (hd : d' ⊆ d) :
    OppositeDisjoint u' d' := fun e he f hf => h e (hu he) f (hd hf)

/-- Every finite compatible family of directional interval requirements admits a
certified optimum of the exact block construction. Every compared route visits the block. -/
theorem optimal_regions_exist (measure a b s t : ℕ) (hmeasure : measure = b - a)
    (hsa : a ≤ s) (hsb : s ≤ b) (hta : a ≤ t) (htb : t ≤ b)
    (up down : Finset (ℕ × ℕ))
    (hu : demandsInBlock a b up) (hd : demandsInBlock a b down)
    (hop : OppositeDisjoint up down) :
    Nonempty (OptimalRegion a b s t up down) := by
  classical
  induction measure using Nat.strong_induction_on generalizing a b s t up down with
  | h measure ih =>
    by_cases hb : a = b
    · subst b
      have hs : s = a := by omega
      have ht : t = a := by omega
      subst s
      subst t
      rw [empty_demands_of_zero hu, empty_demands_of_zero hd]
      refine ⟨⟨[], Walk.nil _, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro e he
        exact (List.not_mem_nil he).elim
      · intro i hi ha
        omega
      · intro d he
        exact (Finset.notMem_empty _ he).elim
      · intro d he
        exact (Finset.notMem_empty _ he).elim
      · intro n _ _ _ _ _
        exact Nat.zero_le n
    · by_cases hm : a + 1 = b
      · subst b
        exact singleton_region_exists hsa hsb hta htb hu hd hop
      · by_cases hcut : ∃ m, a < m ∧ m < b ∧ DemandCut m up ∧ DemandCut m down
        · obtain ⟨m, ham, hmb, hUcut, hDcut⟩ := hcut
          have hUleft := left_demand_range (m := m) hu
          have hDleft := left_demand_range (m := m) hd
          have hUright := right_demand_range hu hUcut
          have hDright := right_demand_range hd hDcut
          have hopL := oppositeDisjoint_of_subset hop
            (Finset.filter_subset (fun d : ℕ × ℕ => d.2 ≤ m) up)
            (Finset.filter_subset (fun d : ℕ × ℕ => d.2 ≤ m) down)
          have hopR := oppositeDisjoint_of_subset hop
            (Finset.filter_subset (fun d : ℕ × ℕ => ¬d.2 ≤ m) up)
            (Finset.filter_subset (fun d : ℕ × ℕ => ¬d.2 ≤ m) down)
          obtain ⟨L⟩ := ih (m - a) (by omega) a m (min s m) (min t m)
            rfl (le_min hsa ham.le) (min_le_right _ _) (le_min hta ham.le) (min_le_right _ _)
            (leftDemands m up) (leftDemands m down) hUleft hDleft hopL
          obtain ⟨R⟩ := ih (b - m) (by omega) m b (max s m) (max t m)
            rfl (le_max_right _ _) (max_le hsb hmb.le) (le_max_right _ _) (max_le htb hmb.le)
            (rightDemands m up) (rightDemands m down) hUright hDright hopR
          have hfull := glue_optimal_regions ham hmb hsa hsb hta htb
            hUleft hDleft hUright hDright L R
          simpa only [demand_pieces] using hfull
        · have hwidth : a + 1 < b := by omega
          obtain ⟨he, hc⟩ | ⟨he, hc⟩ :=
            unsplittable_block_homogeneous hwidth hu hd hop hcut
          · subst down
            exact ⟨up_optimal_region up hsa hsb hta htb hu hc⟩
          · subst up
            exact ⟨down_optimal_region down hsa hsb hta htb hd hc⟩

end TokenSlidingDistances
