import TokenSlidingDistances.Shortest.SplitBlock
namespace TokenSlidingDistances

open scoped BigOperators

/-- Filter a tagged line walk to the directions crossing the designated cut. -/
def cutDirections (i : ℕ) (events : List (Bool × ℕ)) : List Bool :=
  events.filterMap fun e => if e.2 = i then some e.1 else none

private theorem cutDirections_cons (i : ℕ) (e : Bool × ℕ) (rest : List (Bool × ℕ)) :
    cutDirections i (e :: rest) =
      if e.2 = i then e.1 :: cutDirections i rest else cutDirections i rest := by
  by_cases h : e.2 = i <;> simp [cutDirections, h]

private theorem cut_project_step {a b : ℕ} {tag : Bool × ℕ} {w finalSplit i : ℕ}
    {tail : List (Bool × ℕ)} (hstep : SplitEdge tag w a b)
    (htail : EdgeWord (decide (i ≤ b)) (cutDirections i tail) (decide (i ≤ finalSplit))) :
    EdgeWord (decide (i ≤ a)) (cutDirections i (tag :: tail)) (decide (i ≤ finalSplit)) := by
  obtain ⟨dir,j⟩ := tag
  rw [cutDirections_cons]
  cases dir
  · obtain ⟨hab, hj⟩ := hstep.2
    by_cases hi : j = i
    · have ha : i ≤ a := by omega
      have hb : ¬i ≤ b := by omega
      rw [if_pos hi, decide_eq_true ha]
      rw [decide_eq_false hb] at htail
      exact EdgeWord.down htail
    · have he : decide (i ≤ a) = decide (i ≤ b) := by
        by_cases ha : i ≤ a
        · have hb : i ≤ b := by omega
          simp [ha, hb]
        · have hb : ¬i ≤ b := by omega
          simp [ha, hb]
      rw [if_neg hi, he]
      exact htail
  · obtain ⟨hab, hj⟩ := hstep.2
    by_cases hi : j = i
    · have ha : ¬i ≤ a := by omega
      have hb : i ≤ b := by omega
      rw [if_pos hi, decide_eq_false ha]
      rw [decide_eq_true hb] at htail
      exact EdgeWord.up htail
    · have he : decide (i ≤ a) = decide (i ≤ b) := by
        by_cases ha : i ≤ a
        · have hb : i ≤ b := by omega
          simp [ha, hb]
        · have hb : ¬i ≤ b := by omega
          simp [ha, hb]
      rw [if_neg hi, he]
      exact htail

theorem logged_cut_projection_aux {n i : ℕ} {x y : ℕ × List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n x y) :
    ∃ events, y.2 = x.2 ++ events ∧ n = events.length ∧
      EdgeWord (decide (i ≤ x.1)) (cutDirections i events) (decide (i ≤ y.1)) := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm, rfl, EdgeWord.nil _⟩
  | cons he _ ih =>
    obtain ⟨tag, hstep, hlog⟩ := he
    obtain ⟨events,hacc,hn,htail⟩ := ih
    refine ⟨tag :: events, ?_, ?_, cut_project_step hstep htail⟩
    · rw [hacc, hlog, List.append_assoc]
      rfl
    · rw [hstep.1, hn, List.length_cons, Nat.add_comm]

/-- An exact-cost line walk projects to an alternating word at each cut. -/
theorem logged_cut_projection {a b n i : ℕ} {events : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (a, []) (b, events)) :
    n = events.length ∧ EdgeWord (decide (i ≤ a)) (cutDirections i events) (decide (i ≤ b)) := by
  obtain ⟨trace,he,hlen,hcut⟩ := logged_cut_projection_aux (i := i) h
  have htrace : events = trace := by simpa only [List.nil_append] using he
  rw [htrace]
  exact ⟨hlen,hcut⟩

/-- The lengths of the disjoint cut projections add to the number of elementary moves. -/
theorem cut_projection_length_sum (cuts : Finset ℕ) (events : List (Bool × ℕ))
    (h : ∀ e ∈ events, e.2 ∈ cuts) :
    ∑ i ∈ cuts, (cutDirections i events).length = events.length := by
  induction events with
  | nil => simp [cutDirections]
  | cons tag rest ih =>
    have htail := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have htag := h tag List.mem_cons_self
    have hcoeff : (∑ i ∈ cuts, if tag.2 = i then 1 else 0 : ℕ) = 1 := by simp [htag]
    have he (i : ℕ) :
        (cutDirections i (tag :: rest)).length =
          (cutDirections i rest).length + (if tag.2 = i then 1 else 0) := by
      rw [cutDirections_cons]
      split <;> simp
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_add_distrib, htail, hcoeff,
      List.length_cons]

end TokenSlidingDistances
