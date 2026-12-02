import TokenSlidingDistances.Shortest.OptimalCuts
import Mathlib.Order.Interval.Finset.Nat

open scoped List

namespace TokenSlidingDistances

/-- An interval is written with its lower and upper edge indices. -/
def upDemand (left right : ℕ) : List ℕ :=
  if left = right then [left] else [right] ++ descendingEdges left (right - left - 1) ++ [left]

def servesUpBlock (demands : Finset (ℕ × ℕ)) (events : List (Bool × ℕ)) : Prop :=
  ∀ d ∈ demands, upDemand d.1 d.2 <+ upEdges events

private theorem intermediate_mem_demands {left right i : ℕ} (hi : left < i) (hr : i < right) :
    i ∈ descendingEdges left (right - left - 1) :=
  mem_descendingEdges.mpr ⟨hi, by omega⟩

private theorem inside_demand_sublist {left right i : ℕ} (hi : left < i) (hr : i < right) :
    [right, i, left] <+ upDemand left right := by
  rw [upDemand, if_neg (by omega)]
  exact ((List.Sublist.refl [right]).append
    (List.singleton_sublist.mpr (intermediate_mem_demands hi hr))).append
      (List.Sublist.refl [left])

private theorem ends_demand_sublist {left right : ℕ} (h : left < right) :
    [right, left] <+ upDemand left right := by
  rw [upDemand, if_neg h.ne]
  exact ((List.Sublist.refl [right]).append (List.nil_sublist _)).append
    (List.Sublist.refl [left])

/-- The exact extra down-crossing conditions for an upward block. -/
def marksBounce (demands : Finset (ℕ × ℕ)) (sigma tau i : ℕ) : Bool :=
  decide (∃ d ∈ demands, d.1 < i ∧ i < d.2 ∨
    d.1 < d.2 ∧ i = d.2 ∧ i ≤ sigma ∨ d.1 < d.2 ∧ i = d.1 ∧ tau < i)

theorem required_down_count {demands : Finset (ℕ × ℕ)} {sigma tau n i : ℕ}
    {other : List (Bool × ℕ)}
    (hw : Walk (LoggedEdge SplitEdge) n (sigma, []) (tau, other))
    (hserve : servesUpBlock demands other)
    (hcovered : ∃ d ∈ demands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2) :
    1 + (if marksBounce demands sigma tau i then 1 else 0) ≤
      (cutDirections i other).count false := by
  by_cases hb : marksBounce demands sigma tau i
  · rw [if_pos hb]
    unfold marksBounce at hb
    obtain ⟨d, hd, hcase⟩ := of_decide_eq_true hb
    rcases hcase with ⟨hlo, hhi⟩ | ⟨hlt, hdi, hs⟩ | ⟨hlt, hdi, ht⟩
    · exact two_down_from_ordered_up_triple hw hhi.le hlo.le
        ((inside_demand_sublist hlo hhi).trans (hserve d hd))
    · subst i
      exact two_down_from_start_right hw hs hlt.le
        ((ends_demand_sublist hlt).trans (hserve d hd))
    · subst i
      exact two_down_from_finish_left hw ht hlt.le
        ((ends_demand_sublist hlt).trans (hserve d hd))
  · rw [if_neg hb, Nat.add_zero]
    obtain ⟨d, hd, hne, hlo, hhi⟩ := hcovered
    by_cases hl : i = d.1
    · subst i
      exact one_down_from_ordered_up_pair hw hne.le le_rfl
        ((ends_demand_sublist hne).trans (hserve d hd))
    · by_cases hr : i = d.2
      · subst i
        exact one_down_from_ordered_up_pair hw le_rfl hne.le
          ((ends_demand_sublist hne).trans (hserve d hd))
      · have htwo := two_down_from_ordered_up_triple hw hhi hlo
          ((inside_demand_sublist (lt_of_le_of_ne hlo (fun he => hl he.symm))
            (lt_of_le_of_ne hhi hr)).trans
            (hserve d hd))
        exact Nat.le_trans (by decide) htwo

private theorem ascend_edges_range {a n : ℕ} {e : Bool × ℕ} (he : e ∈ ascend a n) :
    a < e.2 ∧ e.2 ≤ a + n := by
  induction n with
  | zero => simp [ascend] at he
  | succ n ih =>
    rw [ascend, List.mem_append, List.mem_singleton] at he
    rcases he with h | rfl
    · have h' := ih h
      exact ⟨h'.1, by omega⟩
    · exact ⟨by omega, by omega⟩

private theorem descend_edges_range {a n : ℕ} {bounce : ℕ → Bool} {e : Bool × ℕ}
    (he : e ∈ descend a bounce n) : a < e.2 ∧ e.2 ≤ a + n := by
  induction n with
  | zero => simp [descend] at he
  | succ n ih =>
    rw [descend, List.mem_append] at he
    rcases he with h | h
    · have hval : e.2 = a + n + 1 := by
        unfold downPiece at h
        split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> rfl
        · simpa using congrArg Prod.snd (List.mem_singleton.mp h)
      rw [hval]
      exact ⟨by omega, by omega⟩
    · have h' := ih h
      exact ⟨h'.1, by omega⟩

theorem upBlock_edges_range {a b sigma tau : ℕ} {bounce : ℕ → Bool}
    (hsa : a ≤ sigma) (hsb : sigma ≤ b) (hta : a ≤ tau) (htb : tau ≤ b)
    {e : Bool × ℕ} (he : e ∈ upBlock a b sigma tau bounce) :
    a < e.2 ∧ e.2 ≤ b := by
  simp only [upBlock, List.mem_append] at he
  rcases he with (h | h) | h
  · have hp := ascend_edges_range h
    exact ⟨by omega, by omega⟩
  · have hp := descend_edges_range h
    exact ⟨hp.1, by omega⟩
  · have hp := ascend_edges_range h
    exact ⟨hp.1, by omega⟩

/-- The canonical upward path serves every interval under the exact specified bounce rule. -/
theorem upBlock_all_demands {a b sigma tau : ℕ} (demands : Finset (ℕ × ℕ))
    (hrange : ∀ d ∈ demands, a < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ b)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2) :
    servesUpBlock demands (upBlock a b sigma tau (marksBounce demands sigma tau)) := by
  intro d hd
  obtain ⟨ha, hab, hb⟩ := hrange d hd
  by_cases he : d.1 = d.2
  · rw [upDemand, if_pos he]
    apply List.singleton_sublist.mpr
    rw [upBlock, upEdges_append, upEdges_append, descend_upEdges]
    by_cases hs : sigma < d.1
    · have hm : d.1 ∈ upEdges (ascend sigma (b - sigma)) :=
        mem_ascend_up.mpr ⟨hs, by omega⟩
      simp [hm]
    · by_cases ht : d.1 ≤ tau
      · have hm : d.1 ∈ upEdges (ascend a (tau - a)) := mem_ascend_up.mpr ⟨ha, by omega⟩
        simp [hm]
      · obtain ⟨d', hd', hlt, hlo, hhi⟩ := hcover d.1 ha (he ▸ hb)
        have hbounce : marksBounce demands sigma tau d.1 := by
          apply decide_eq_true
          refine ⟨d', hd', ?_⟩
          by_cases h1 : d.1 = d'.1
          · exact Or.inr (Or.inr ⟨hlt, h1, lt_of_not_ge ht⟩)
          · by_cases h2 : d.1 = d'.2
            · exact Or.inr (Or.inl ⟨hlt, h2, le_of_not_gt hs⟩)
            · exact Or.inl ⟨lt_of_le_of_ne hlo (fun he => h1 he.symm), lt_of_le_of_ne hhi h2⟩
        have hmem : d.1 ∈ (descendingEdges a (b - a)).filter (marksBounce demands sigma tau) :=
          List.mem_filter.mpr ⟨mem_descendingEdges.mpr ⟨ha, by omega⟩, hbounce⟩
        simp [hmem]
  · rw [upDemand, if_neg he]
    have hlt := lt_of_le_of_ne hab he
    refine upBlock_covers_interval _ ha hlt hb ?_ ?_ ?_
    · by_cases hs : sigma < d.2
      · exact Or.inl hs
      · exact Or.inr (decide_eq_true ⟨d, hd, Or.inr (Or.inl ⟨hlt, rfl, le_of_not_gt hs⟩)⟩)
    · by_cases ht : d.1 ≤ tau
      · exact Or.inl ht
      · exact Or.inr (decide_eq_true ⟨d, hd, Or.inr (Or.inr ⟨hlt, rfl, lt_of_not_ge ht⟩)⟩)
    · intro i hleft hright
      exact decide_eq_true ⟨d, hd, Or.inl ⟨hleft, hright⟩⟩

/-- Local exact optimality includes alternative walks that temporarily leave the block. -/
theorem upBlock_cost_optimal {a b sigma tau : ℕ} (demands : Finset (ℕ × ℕ))
    (hsa : a ≤ sigma) (hsb : sigma ≤ b) (hta : a ≤ tau) (htb : tau ≤ b)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2)
    {cost : ℕ} {other : List (Bool × ℕ)}
    (hw : Walk (LoggedEdge SplitEdge) cost (sigma, []) (tau, other))
    (hserve : servesUpBlock demands other) :
    (upBlock a b sigma tau (marksBounce demands sigma tau)).length ≤ cost := by
  refine cost_le_of_cut_down_counts (upBlock_walk _ _ _ _ _ (hsa.trans hsb) hsb hta)
    hw (Finset.Ioc a b) ?_ ?_
  · intro e he
    exact Finset.mem_Ioc.mpr (upBlock_edges_range hsa hsb hta htb he)
  · intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
    rw [upBlock_down_count _ (hsa.trans hsb) hlo hhi]
    exact required_down_count hw hserve (hcover i hlo hhi)

end TokenSlidingDistances
