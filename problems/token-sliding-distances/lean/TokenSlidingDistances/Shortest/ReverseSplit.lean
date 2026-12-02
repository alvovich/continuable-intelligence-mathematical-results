import TokenSlidingDistances.Shortest.DemandCover
open scoped List

namespace TokenSlidingDistances

def reverseSplitTag (e : Bool × ℕ) : Bool × ℕ := (!e.1, e.2)

def timeReverseEvents (trace : List (Bool × ℕ)) : List (Bool × ℕ) :=
  trace.reverse.map reverseSplitTag

theorem timeReverseEvents_length (trace : List (Bool × ℕ)) :
    (timeReverseEvents trace).length = trace.length := by simp [timeReverseEvents]

theorem split_edge_time_reverse {cost a b : ℕ} {e : Bool × ℕ}
    (h : SplitEdge e cost a b) : SplitEdge (reverseSplitTag e) cost b a := by
  obtain ⟨dir, index⟩ := e
  cases dir <;> exact h

private theorem logged_reverse_split_aux {n : ℕ} {a b : ℕ × List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n a b) :
    ∃ extra, b.2 = a.2 ++ extra ∧
      Walk (LoggedEdge SplitEdge) n (b.1, []) (a.1, timeReverseEvents extra) := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm, Walk.nil _⟩
  | @cons p q x y z he rest ih =>
    obtain ⟨extra, htags, hrev⟩ := ih
    obtain ⟨e, htag, hstep⟩ := he
    have hh : Walk (LoggedEdge SplitEdge) p (y.1, []) (x.1, [reverseSplitTag e]) := by
      simpa only [Nat.add_zero] using Walk.cons ⟨reverseSplitTag e,
        split_edge_time_reverse htag, rfl⟩ (Walk.nil (x.1, [reverseSplitTag e]))
    refine ⟨e :: extra, ?_, ?_⟩
    · rw [htags, hstep, List.append_assoc]
      rfl
    · simpa only [timeReverseEvents, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, Nat.add_comm] using logged_walk_append hrev hh

/-- Time reversal flips directions and preserves the length and all edge indices. -/
theorem logged_reverse_split {n a b : ℕ} {trace : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (a, []) (b, trace)) :
    Walk (LoggedEdge SplitEdge) n (b, []) (a, timeReverseEvents trace) := by
  obtain ⟨extra, htrace, hrev⟩ := logged_reverse_split_aux h
  have hEq : trace = extra := by simpa only [List.nil_append] using htrace
  rwa [hEq]

def downEdges (trace : List (Bool × ℕ)) : List ℕ :=
  trace.filterMap fun e => if e.1 then none else some e.2

theorem upEdges_timeReverse (trace : List (Bool × ℕ)) :
    upEdges (timeReverseEvents trace) = (downEdges trace).reverse := by
  induction trace with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨dir, i⟩ := e
    have hup : upEdges [(true, i)] = [i] := rfl
    have hdown : upEdges [(false, i)] = [] := rfl
    cases dir
    · simpa only [timeReverseEvents, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, upEdges_append, reverseSplitTag, Bool.not_false, downEdges,
        List.filterMap_cons, Bool.false_eq_true, if_false, hup] using
        congrArg (fun xs => xs ++ [i]) ih
    · simpa only [timeReverseEvents, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, upEdges_append, reverseSplitTag, Bool.not_true, downEdges,
        List.filterMap_cons, if_true, hdown, List.append_nil] using ih

end TokenSlidingDistances
