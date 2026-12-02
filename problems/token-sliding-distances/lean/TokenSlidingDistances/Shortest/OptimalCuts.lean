import TokenSlidingDistances.Shortest.CutDemandCounts
namespace TokenSlidingDistances

open scoped BigOperators

theorem cut_projection_length_sum_le (cuts : Finset ℕ) (events : List (Bool × ℕ)) :
    ∑ i ∈ cuts, (cutDirections i events).length ≤ events.length := by
  induction events with
  | nil => simp [cutDirections]
  | cons e rest ih =>
    have htip : (∑ i ∈ cuts, if e.2 = i then 1 else 0 : ℕ) ≤ 1 := by
      by_cases he : e.2 ∈ cuts <;> simp [he]
    have hlen (i : ℕ) : (cutDirections i (e :: rest)).length =
        (cutDirections i rest).length + (if e.2 = i then 1 else 0) := by
      by_cases he : e.2 = i <;> simp [cutDirections, he]
    rw [Finset.sum_congr rfl (fun i _ => hlen i), Finset.sum_add_distrib, List.length_cons]
    omega

/-- At identical split endpoints a walk with fewer downward crossings at every cut
has no larger cost, if all its traversals are covered by the stated cuts. -/
theorem cost_le_of_cut_down_counts {s t n m : ℕ} {w other : List (Bool × ℕ)}
    (hw : Walk (LoggedEdge SplitEdge) n (s, []) (t, w))
    (ho : Walk (LoggedEdge SplitEdge) m (s, []) (t, other))
    (cuts : Finset ℕ) (hcover : ∀ e ∈ w, e.2 ∈ cuts)
    (hcompare : ∀ i ∈ cuts, (cutDirections i w).count false ≤
      (cutDirections i other).count false) :
    n ≤ m := by
  have hn := (logged_cut_projection (i := 0) hw).1
  have hm := (logged_cut_projection (i := 0) ho).1
  rw [hn, hm, ← cut_projection_length_sum cuts w hcover]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (cut_projection_length_sum_le cuts other)
  have hx := (logged_cut_projection (i := i) hw).2
  have hy := (logged_cut_projection (i := i) ho).2
  rw [edgeWord_length hx, edgeWord_length hy]
  have hbalx := edgeWord_balance hx
  have hbaly := edgeWord_balance hy
  have hcount := hcompare i hi
  omega

theorem ascend_no_down (a n i : ℕ) :
    (cutDirections i (ascend a n)).count false = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ascend, cutDirections_append, List.count_append, ih, Nat.zero_add]
    by_cases he : a + n + 1 = i <;> simp [cutDirections, he]

private theorem downPiece_down_count (j i : ℕ) (bounce : Bool) :
    (cutDirections i (downPiece j bounce)).count false =
      if j = i then 1 + (if bounce then 1 else 0) else 0 := by
  cases bounce <;> by_cases hji : j = i <;> simp [downPiece, cutDirections, hji]

theorem descend_down_count (a n i : ℕ) (bounce : ℕ → Bool) :
    (cutDirections i (descend a bounce n)).count false =
      if a < i ∧ i ≤ a + n then 1 + (if bounce i then 1 else 0) else 0 := by
  induction n with
  | zero =>
    have h : ¬(a < i ∧ i ≤ a + 0) := by omega
    rw [if_neg h]
    rfl
  | succ n ih =>
    rw [descend, cutDirections_append, List.count_append, downPiece_down_count, ih]
    by_cases he : a + n + 1 = i
    · have hnew : a < i ∧ i ≤ a + (n + 1) := by omega
      have hold : ¬(a < i ∧ i ≤ a + n) := by omega
      rw [if_pos he, if_pos hnew, if_neg hold, he, Nat.add_zero]
    · have hi : (a < i ∧ i ≤ a + (n + 1)) ↔ a < i ∧ i ≤ a + n := by omega
      rw [if_neg he, Nat.zero_add, if_congr hi rfl rfl]

theorem upBlock_down_count {a b sigma tau i : ℕ} (bounce : ℕ → Bool)
    (hb : a ≤ b) (ha : a < i) (hi : i ≤ b) :
    (cutDirections i (upBlock a b sigma tau bounce)).count false =
      1 + (if bounce i then 1 else 0) := by
  rw [upBlock, cutDirections_append, cutDirections_append, List.count_append,
    List.count_append, ascend_no_down, ascend_no_down, Nat.zero_add, Nat.add_zero,
    descend_down_count, Nat.add_sub_of_le hb, if_pos ⟨ha, hi⟩]

end TokenSlidingDistances
