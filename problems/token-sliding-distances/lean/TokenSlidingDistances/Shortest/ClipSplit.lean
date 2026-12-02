import TokenSlidingDistances.Shortest.Projection
namespace TokenSlidingDistances

/-- Clamp a split to the closed vertex interval underlying a block. -/
def clipSplit (a b s : ℕ) : ℕ := min (max a s) b

def inBlock (a b : ℕ) (e : Bool × ℕ) : Bool := decide (a < e.2 ∧ e.2 ≤ b)

private theorem clip_here {a b s : ℕ} (hlo : a ≤ s) (hhi : s ≤ b) :
    clipSplit a b s = s := by simp [clipSplit, hlo, hhi]

private theorem clip_below {a b s : ℕ} (hab : a ≤ b) (hs : s ≤ a) :
    clipSplit a b s = a := by simp [clipSplit, hab, hs]

private theorem clip_above {a b s : ℕ} (hs : b ≤ s) :
    clipSplit a b s = b := by simp [clipSplit, hs.trans (le_max_right a s)]

theorem inBlock_edge_clips {a b x y n : ℕ} {e : Bool × ℕ}
    (h : SplitEdge e n x y) (hkeep : inBlock a b e) :
    SplitEdge e n (clipSplit a b x) (clipSplit a b y) := by
  have ⟨ha, hb⟩ := of_decide_eq_true hkeep
  obtain ⟨dir, i⟩ := e
  cases dir
  · have ⟨hx, hi⟩ := h.2
    rw [clip_here (by omega : a ≤ x) (by omega : x ≤ b),
      clip_here (by omega : a ≤ y) (by omega : y ≤ b)]
    exact h
  · have ⟨hx, hi⟩ := h.2
    rw [clip_here (by omega : a ≤ x) (by omega : x ≤ b),
      clip_here (by omega : a ≤ y) (by omega : y ≤ b)]
    exact h

theorem offBlock_edge_clips_equal {a b x y n : ℕ}
    {e : Bool × ℕ} (hab : a ≤ b) (h : SplitEdge e n x y) (hkeep : ¬inBlock a b e) :
    clipSplit a b x = clipSplit a b y := by
  have hn := fun g : a < e.2 ∧ e.2 ≤ b => hkeep (decide_eq_true g)
  have he : e.2 ≤ a ∨ b < e.2 := by
    by_cases ha : e.2 ≤ a
    · exact Or.inl ha
    · exact Or.inr (lt_of_not_ge (fun hh => hn ⟨lt_of_not_ge ha, hh⟩))
  obtain ⟨dir, i⟩ := e
  cases dir
  · have ⟨hx, hi⟩ := h.2
    rcases he with he | he
    · rw [clip_below hab (by omega : x ≤ a), clip_below hab (by omega : y ≤ a)]
    · rw [clip_above (by omega : b ≤ x), clip_above (by omega : b ≤ y)]
  · have ⟨hx, hi⟩ := h.2
    rcases he with he | he
    · rw [clip_below hab (by omega : x ≤ a), clip_below hab (by omega : y ≤ a)]
    · rw [clip_above (by omega : b ≤ x), clip_above (by omega : b ≤ y)]

private theorem clip_logged_split_aux {a b n : ℕ} {x y : ℕ × List (Bool × ℕ)}
    (hab : a ≤ b) (h : Walk (LoggedEdge SplitEdge) n x y) :
    ∃ extra, y.2 = x.2 ++ extra ∧
      Walk (LoggedEdge SplitEdge) (extra.filter (inBlock a b)).length
        (clipSplit a b x.1, []) (clipSplit a b y.1, extra.filter (inBlock a b)) := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm, Walk.nil _⟩
  | @cons c d x y z hxy rest ih =>
    obtain ⟨e, hstep, htags⟩ := hxy
    obtain ⟨extra, he, hwalk⟩ := ih
    refine ⟨e :: extra, ?_, ?_⟩
    · rw [he, htags, List.append_assoc]
      rfl
    · by_cases hkeep : inBlock a b e
      · have hh : Walk (LoggedEdge SplitEdge) c (clipSplit a b x.1, [])
            (clipSplit a b y.1, [e]) := by
          simpa only [Nat.add_zero] using Walk.cons ⟨e, inBlock_edge_clips hstep hkeep, rfl⟩
            (Walk.nil (clipSplit a b y.1, [e]))
        rw [hstep.1] at hh
        rw [List.filter_cons_of_pos hkeep, List.length_cons, Nat.add_comm]
        exact logged_walk_append hh hwalk
      · rw [List.filter_cons_of_neg hkeep, offBlock_edge_clips_equal hab hstep hkeep]
        exact hwalk

/-- The projected word is a legal walk of precisely its retained elementary length. -/
theorem clip_logged_split {a b n s t : ℕ} {trace : List (Bool × ℕ)}
    (hab : a ≤ b) (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, trace)) :
    Walk (LoggedEdge SplitEdge) (trace.filter (inBlock a b)).length
      (clipSplit a b s, []) (clipSplit a b t, trace.filter (inBlock a b)) := by
  obtain ⟨extra, he, hclip⟩ := clip_logged_split_aux hab h
  have heq : trace = extra := by simpa only [List.nil_append] using he
  rwa [heq]

end TokenSlidingDistances
