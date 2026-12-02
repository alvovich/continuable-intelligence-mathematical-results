import TokenSlidingDistances.Shortest.BinaryGlue
import TokenSlidingDistances.Shortest.ProjectionService
open scoped List

namespace TokenSlidingDistances

def hitsBlock (a b : ℕ) (trace : List (Bool × ℕ)) : Prop :=
  ∀ i, a < i → i ≤ b → ∃ sign, (sign, i) ∈ trace

def demandsInBlock (a b : ℕ) (demands : Finset (ℕ × ℕ)) : Prop :=
  ∀ d ∈ demands, a < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ b

/-- Locally exact split path and its admissible contract for later gluing. -/
structure OptimalRegion (a b s t : ℕ) (up down : Finset (ℕ × ℕ)) where
  word : List (Bool × ℕ)
  walk : Walk (LoggedEdge SplitEdge) word.length (s, []) (t, word)
  tag_range : ∀ e ∈ word, a < e.2 ∧ e.2 ≤ b
  hits : hitsBlock a b word
  serve_up : servesUpBlock up word
  serve_down : servesDownBlock down word
  minimal : ∀ {cost other}, Walk (LoggedEdge SplitEdge) cost (s, []) (t, other) →
    hitsBlock a b other → servesUpBlock up other → servesDownBlock down other →
    word.length ≤ cost

private theorem disjoint_filter_cost {α : Type*} (l r : α → Bool) (word : List α)
    (hd : ∀ e, l e → ¬r e) : (word.filter l).length + (word.filter r).length ≤ word.length := by
  induction word with
  | nil => simp
  | cons ev rest ih =>
    by_cases hl : l ev
    · rw [List.filter_cons_of_pos hl, List.filter_cons_of_neg (hd ev hl)]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hl]
      by_cases hr : r ev
      · rw [List.filter_cons_of_pos hr]
        simp only [List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hr, List.length_cons]
        omega

theorem hits_clip_block {a b : ℕ} {other : List (Bool × ℕ)} (h : hitsBlock a b other) :
    hitsBlock a b (other.filter (inBlock a b)) := by
  intro i hl hh
  obtain ⟨sign, htag⟩ := h i hl hh
  exact ⟨sign, List.mem_filter.mpr ⟨htag, decide_eq_true ⟨hl, hh⟩⟩⟩

private theorem serves_up_clip {a b : ℕ} {ds : Finset (ℕ × ℕ)}
    {other : List (Bool × ℕ)} (hds : demandsInBlock a b ds)
    (hserve : servesUpBlock ds other) : servesUpBlock ds (other.filter (inBlock a b)) := by
  intro d hd
  obtain ⟨ha, hab, hb⟩ := hds d hd
  exact projected_up_demand ha hab hb (hserve d hd)

private theorem serves_down_clip {a b : ℕ} {ds : Finset (ℕ × ℕ)}
    {other : List (Bool × ℕ)} (hds : demandsInBlock a b ds)
    (hserve : servesDownBlock ds other) : servesDownBlock ds (other.filter (inBlock a b)) := by
  intro d hd
  obtain ⟨ha, hab, hb⟩ := hds d hd
  exact projected_down_demand ha hab hb (hserve d hd)

/-- Binary composition preserves both optimality and every directional interval requirement. -/
theorem glue_optimal_regions {a m b s t : ℕ} (ham : a < m) (hmb : m < b)
    (hsa : a ≤ s) (hsb : s ≤ b) (hta : a ≤ t) (htb : t ≤ b)
    {uL dL uR dR : Finset (ℕ × ℕ)}
    (huL : demandsInBlock a m uL) (hdL : demandsInBlock a m dL)
    (huR : demandsInBlock m b uR) (hdR : demandsInBlock m b dR)
    (left : OptimalRegion a m (min s m) (min t m) uL dL)
    (right : OptimalRegion m b (max s m) (max t m) uR dR) :
    Nonempty (OptimalRegion a b s t (uL ∪ uR) (dL ∪ dR)) := by
  have hvL := visit_upper_from_edge left.walk (left.hits m ham le_rfl)
  have hvR := visit_lower_from_edge right.walk (right.hits (m + 1) (by omega) (by omega))
  obtain ⟨word, hw, hlen, hWL, hWR⟩ := glue_two_blocks left.walk right.walk hvL hvR
    (fun e he => (left.tag_range e he).2) (fun e he => (right.tag_range e he).1)
  have hsubL : left.word <+ word := hWL ▸ List.filter_sublist
  have hsubR : right.word <+ word := hWR ▸ List.filter_sublist
  refine ⟨⟨word, hw, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    by_cases h : leftOfCut m e
    · have eL : e ∈ left.word := hWL ▸ List.mem_filter.mpr ⟨he, h⟩
      obtain ⟨ha, hm⟩ := left.tag_range e eL
      exact ⟨ha, hm.trans hmb.le⟩
    · have h' : rightOfCut m e := by
        rw [rightOfCut, Bool.eq_false_of_not_eq_true h]
        rfl
      have eR : e ∈ right.word := hWR ▸ List.mem_filter.mpr ⟨he, h'⟩
      obtain ⟨hm, hb⟩ := right.tag_range e eR
      exact ⟨ham.trans hm, hb⟩
  · intro i ha hb
    by_cases hm : i ≤ m
    · obtain ⟨ev, he⟩ := left.hits i ha hm
      exact ⟨ev, hsubL.subset he⟩
    · obtain ⟨ev, he⟩ := right.hits i (lt_of_not_ge hm) hb
      exact ⟨ev, hsubR.subset he⟩
  · intro d hd
    obtain hl | hr := Finset.mem_union.mp hd
    · exact (left.serve_up d hl).trans (hsubL.filterMap _)
    · exact (right.serve_up d hr).trans (hsubR.filterMap _)
  · intro d hd
    obtain hl | hr := Finset.mem_union.mp hd
    · exact (left.serve_down d hl).trans (hsubL.filterMap _)
    · exact (right.serve_down d hr).trans (hsubR.filterMap _)
  · intro cost other ho hHit hUp hDown
    have hWalkL := clip_logged_split ham.le ho
    have hWalkR := clip_logged_split hmb.le ho
    have hcL : ∀ q, a ≤ q → clipSplit a m q = min q m := by
      intro q hq
      simp [clipSplit, hq]
    have hcR : ∀ q, q ≤ b → clipSplit m b q = max q m := by
      intro q hq
      rw [clipSplit, min_eq_left (max_le hmb.le hq), max_comm]
    rw [hcL s hsa, hcL t hta] at hWalkL
    rw [hcR s hsb, hcR t htb] at hWalkR
    have hl := left.minimal hWalkL
      (hits_clip_block (fun i hi hm => hHit i hi (hm.trans hmb.le)))
      (serves_up_clip huL (fun d hd => hUp d (Finset.mem_union_left _ hd)))
      (serves_down_clip hdL (fun d hd => hDown d (Finset.mem_union_left _ hd)))
    have hr := right.minimal hWalkR
      (hits_clip_block (fun i hm hi => hHit i (ham.trans hm) hi))
      (serves_up_clip huR (fun d hd => hUp d (Finset.mem_union_right _ hd)))
      (serves_down_clip hdR (fun d hd => hDown d (Finset.mem_union_right _ hd)))
    have hFilters := disjoint_filter_cost (inBlock a m) (inBlock m b) other fun ev h1 h2 =>
      (not_le_of_gt (of_decide_eq_true h2).1) (of_decide_eq_true h1).2
    rw [hlen, (logged_cut_projection (i := 0) ho).1]
    exact (Nat.add_le_add hl hr).trans hFilters

end TokenSlidingDistances
