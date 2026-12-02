import TokenSlidingDistances.Shortest.Regions
import TokenSlidingDistances.Shortest.SingletonBlock
open scoped List

namespace TokenSlidingDistances

theorem descend_hits {a n i : ℕ} (bounce : ℕ → Bool) (ha : a < i) (hi : i ≤ a + n) :
    (false, i) ∈ descend a bounce n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [descend, List.mem_append]
    by_cases he : i = a + n + 1
    · subst i
      apply Or.inl
      unfold downPiece
      split <;> exact List.mem_cons_self
    · exact Or.inr (ih (by omega))

theorem upBlock_hits {a b sigma tau : ℕ} (bounce : ℕ → Bool) (hab : a ≤ b) :
    hitsBlock a b (upBlock a b sigma tau bounce) := by
  intro i ha hb
  refine ⟨false, ?_⟩
  simp only [upBlock, List.mem_append]
  exact Or.inl (Or.inr (descend_hits bounce ha (by rwa [Nat.add_sub_of_le hab])))

private theorem timeReverse_tag_mem {word : List (Bool × ℕ)} {ev : Bool × ℕ}
    (h : ev ∈ timeReverseEvents word) : ∃ e ∈ word, ev = reverseSplitTag e := by
  unfold timeReverseEvents at h
  obtain ⟨e, he, heq⟩ := List.mem_map.mp h
  exact ⟨e, List.mem_reverse.mp he, heq.symm⟩

def up_optimal_region {a b s t : ℕ} (demand : Finset (ℕ × ℕ))
    (hsa : a ≤ s) (hsb : s ≤ b) (hta : a ≤ t) (htb : t ≤ b)
    (hrange : demandsInBlock a b demand)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demand, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2) :
    OptimalRegion a b s t demand ∅ := by
  let bounce := marksBounce demand s t
  have hab : a ≤ b := hsa.trans hsb
  refine ⟨upBlock a b s t bounce, upBlock_walk a b s t bounce hab hsb hta,
    fun _ he => upBlock_edges_range hsa hsb hta htb he, upBlock_hits bounce hab,
    upBlock_all_demands demand hrange hcover, ?_, ?_⟩
  · intro d hd
    exact (Finset.notMem_empty d hd).elim
  · intro cost other hw _ hs _
    exact upBlock_cost_optimal demand hsa hsb hta htb hcover hw hs

def down_optimal_region {a b s t : ℕ} (demand : Finset (ℕ × ℕ))
    (hsa : a ≤ s) (hsb : s ≤ b) (hta : a ≤ t) (htb : t ≤ b)
    (hrange : demandsInBlock a b demand)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demand, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2) :
    OptimalRegion a b s t ∅ demand := by
  have hab : a ≤ b := hsa.trans hsb
  refine ⟨downBlock a b s t demand, downBlock_walk demand hab hsa htb, ?_, ?_, ?_,
    downBlock_all_demands demand hrange hcover, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := timeReverse_tag_mem he
    change a < q.2 ∧ q.2 ≤ b
    exact upBlock_edges_range hta htb hsa hsb hq
  · intro i hi hb
    obtain ⟨sign, he⟩ := upBlock_hits (sigma := t) (tau := s) (marksBounce demand t s) hab i hi hb
    have hmem : (!sign, i) ∈ downBlock a b s t demand := by
      apply List.mem_map.mpr
      exact ⟨(sign, i), List.mem_reverse.mpr he, rfl⟩
    exact ⟨!sign, hmem⟩
  · intro d hd
    exact (Finset.notMem_empty d hd).elim
  · intro cost other hw _ _ hs
    exact downBlock_cost_optimal demand hsa hsb hta htb hcover hw hs

theorem singleton_tags {a : ℕ} {p t : Bool} {need : Option Bool}
    {e : Bool × ℕ} (he : e ∈ singletonWord a p t need) : e.2 = a + 1 := by
  unfold singletonWord at he
  split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl | rfl := he <;> rfl
  · split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      obtain rfl | rfl | rfl := he <;> rfl
    · have hh := List.mem_singleton.mp he
      exact congrArg Prod.snd hh

theorem singleton_word_event_needed (a : ℕ) (p t : Bool) (need : Option Bool)
    {d : Bool} (hd : need = some d) : (d, a + 1) ∈ singletonWord a p t need := by
  unfold singletonWord
  split
  · cases p <;> cases d <;> simp
  · split
    · rename_i he
      have hp : d = p := Option.some.inj (hd.symm.trans he)
      subst d
      simp
    · rename_i hpt hc
      have hn : d ≠ p := fun he => hc (he ▸ hd)
      have he : d = t := by cases p <;> cases t <;> cases d <;> simp_all
      subst d
      exact List.mem_cons_self

theorem singleton_word_hits (a : ℕ) (p t : Bool) (need : Option Bool) :
    hitsBlock a (a + 1) (singletonWord a p t need) := by
  intro i hi hj
  have he : i = a + 1 := by omega
  subst i
  unfold singletonWord
  split
  · exact ⟨!p, List.mem_cons_self⟩
  · split <;> exact ⟨t, List.mem_cons_self⟩

private theorem projection_has_cut_tag {word : List (Bool × ℕ)} {i : ℕ} {d : Bool}
    (h : (d, i) ∈ word) : d ∈ cutDirections i word := by
  apply List.mem_filterMap.mpr
  exact ⟨(d, i), h, by simp⟩

private theorem up_edge_iff_tag {word : List (Bool × ℕ)} {i : ℕ} :
    i ∈ upEdges word ↔ (true, i) ∈ word := by
  constructor
  · intro h
    obtain ⟨⟨d, j⟩, hm, hs⟩ := List.mem_filterMap.mp h
    cases d
    · simp at hs
    · have he : j = i := Option.some.inj hs
      rwa [he] at hm
  · intro h
    exact List.mem_filterMap.mpr ⟨(true, i), h, rfl⟩

private theorem down_edge_iff_tag {word : List (Bool × ℕ)} {i : ℕ} :
    i ∈ downEdges word ↔ (false, i) ∈ word := by
  constructor
  · intro h
    obtain ⟨⟨d, j⟩, hm, hs⟩ := List.mem_filterMap.mp h
    cases d
    · have he : j = i := Option.some.inj hs
      rwa [he] at hm
    · simp at hs
  · intro h
    exact List.mem_filterMap.mpr ⟨(false, i), h, rfl⟩

/-- Exact one-cut optimum for at most one requested direction. -/
def singleton_optimal_region (a : ℕ) (p t : Bool) (need : Option Bool) :
    OptimalRegion a (a + 1) (a + p.toNat) (a + t.toNat)
      (if need = some true then {(a + 1, a + 1)} else ∅)
      (if need = some false then {(a + 1, a + 1)} else ∅) := by
  refine ⟨singletonWord a p t need, singleton_word_walk a p t need, ?_,
    singleton_word_hits a p t need, ?_, ?_, ?_⟩
  · intro e he
    rw [singleton_tags he]
    exact ⟨Nat.lt_succ_self _, le_rfl⟩
  · intro d hd
    split at hd
    · rename_i he
      have htag := singleton_word_event_needed a p t need he
      obtain rfl := Finset.mem_singleton.mp hd
      rw [upDemand, if_pos rfl]
      exact List.singleton_sublist.mpr (up_edge_iff_tag.mpr htag)
    · exact (Finset.notMem_empty _ hd).elim
  · intro d hd
    split at hd
    · rename_i he
      have htag := singleton_word_event_needed a p t need he
      obtain rfl := Finset.mem_singleton.mp hd
      rw [upDemand, if_pos rfl]
      exact List.singleton_sublist.mpr (down_edge_iff_tag.mpr htag)
    · exact (Finset.notMem_empty _ hd).elim
  · intro cost other hw hh hu hd
    have hcost := (logged_cut_projection (i := a + 1) hw).1
    have hword := (logged_cut_projection (i := a + 1) hw).2
    have hP : decide (a + 1 ≤ a + p.toNat) = p := by cases p <;> simp
    have hT : decide (a + 1 ≤ a + t.toNat) = t := by cases t <;> simp
    rw [hP, hT] at hword
    have hhit : 0 < (cutDirections (a + 1) other).length := by
      obtain ⟨d, he⟩ := hh (a + 1) (Nat.lt_succ_self _) le_rfl
      exact List.length_pos_of_mem (projection_has_cut_tag he)
    have hn : ∀ d, need = some d → d ∈ cutDirections (a + 1) other := by
      intro d he
      cases d
      · rw [he, if_pos rfl] at hd
        have hs := hd (a + 1, a + 1) (Finset.mem_singleton_self _)
        rw [upDemand, if_pos rfl] at hs
        exact projection_has_cut_tag (down_edge_iff_tag.mp (List.singleton_sublist.mp hs))
      · rw [he, if_pos rfl] at hu
        have hs := hu (a + 1, a + 1) (Finset.mem_singleton_self _)
        rw [upDemand, if_pos rfl] at hs
        exact projection_has_cut_tag (up_edge_iff_tag.mp (List.singleton_sublist.mp hs))
    rw [hcost]
    exact (singleton_word_optimal hword hhit hn).trans (List.length_filterMap_le _ _)

end TokenSlidingDistances
