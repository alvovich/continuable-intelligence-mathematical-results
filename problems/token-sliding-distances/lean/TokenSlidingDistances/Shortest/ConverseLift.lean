import TokenSlidingDistances.Shortest.Converse
import TokenSlidingDistances.Shortest.Lift
namespace TokenSlidingDistances

def shiftedOfOrdered {n k : ℕ} (split : ℕ) (hs : split ≤ k)
    (ranks : Fin k → Fin n) (hr : StrictMono ranks) : ShiftedState n k :=
  ⟨split,hs,fun i => (ranks i).val-i.val,ordered_rank_sub_monotone hr,
    fun i => by
      rw [Nat.sub_add_cancel (index_le_ordered_rank hr i)]
      exact (ranks i).isLt⟩

theorem realize_shiftedOfOrdered {n k : ℕ} (split : ℕ) (hs : split ≤ k)
    (ranks : Fin k → Fin n) (hr : StrictMono ranks) :
    realizeShifted (shiftedOfOrdered split hs ranks hr) = orderedState split ranks := by
  have hv : shiftedRanks (shiftedOfOrdered split hs ranks hr).values
      (shiftedOfOrdered split hs ranks hr).bounded = ranks := by
    funext i
    apply Fin.ext
    exact Nat.sub_add_cancel (index_le_ordered_rank hr i)
  unfold realizeShifted
  rw [hv]
  rfl

theorem realizeShifted_injective {n k : ℕ} :
    Function.Injective (realizeShifted (n:=n) (k:=k)) := by
  intro x y heq
  obtain ⟨hs,hr⟩ := orderedState_unique x.split_le y.split_le
    (shiftedRanks_strictMono x.ordered x.bounded) (shiftedRanks_strictMono y.ordered y.bounded) heq
  have hv : x.values = y.values := by
    funext i
    have hh := congrArg (fun r : Fin k → Fin n => (r i).val) hr
    exact Nat.add_right_cancel hh
  cases x
  cases y
  simp_all

/-- Every elementary slide reconstructs exactly one directed crossing of the ordered state. -/
theorem recover_shifted_crossing {n k cost : ℕ} {x : ShiftedState n k}
    {J : Finset (Vertex n)}
    (h : Slide (halfGraph n) cost (realizeShifted x) J) :
    ∃ y : ShiftedState n k, ∃ event : Bool × Fin k,
      realizeShifted y = J ∧ ShiftedCrossing event cost x y := by
  let old := shiftedRanks x.values x.bounded
  obtain ⟨hc,i,z,hz,hunch,hm⟩ :=
    orderedState_slide_converse x.split_le (shiftedRanks_strictMono x.ordered x.bounded) h
  have getvalue (j : Fin k) : (old j).val - j.val = x.values j := by
    change x.values j + j.val - j.val = _
    omega
  have freeze (j : Fin k) (hj : j ≠ i) : (z j).val - j.val = x.values j := by
    rw [hunch j hj]
    exact getvalue j
  rcases hm with ⟨hs, hdir,hJ⟩ | ⟨hs,hdir,hJ⟩
  · have hle : x.split + 1 ≤ k := by rw [hs]; exact i.isLt
    refine ⟨shiftedOfOrdered (x.split+1) hle z hz, (true,i),
      (realize_shiftedOfOrdered _ _ _ _).trans hJ.symm, hc,
      ⟨ordered_rank_sub_monotone hz, freeze, ?_⟩,
      hs, congrArg (·+1) hs⟩
    change x.values i ≤ (z i).val-i.val
    rw [← getvalue i]
    exact Nat.sub_le_sub_right hdir _
  · have hle : i.val ≤ k := i.isLt.le
    refine ⟨shiftedOfOrdered i.val hle z hz, (false,i),
      (realize_shiftedOfOrdered _ _ _ _).trans hJ.symm, hc,
      ⟨ordered_rank_sub_monotone hz, freeze, ?_⟩,
      rfl, hs⟩
    change (z i).val-i.val ≤ x.values i
    rw [← getvalue i]
    exact Nat.sub_le_sub_right hdir _

theorem recover_logged_halfgraph_walk_aux {n k cost : ℕ} {I J : Finset (Vertex n)}
    (h : Walk (Slide (halfGraph n)) cost I J) :
    ∀ (x : ShiftedState n k) (priorEvents : List (Bool × Fin k)), realizeShifted x = I →
      ∃ y : ShiftedState n k, ∃ trace : List (Bool × Fin k),
        realizeShifted y = J ∧
        Walk (LoggedEdge ShiftedCrossing) cost (x,priorEvents) (y,trace) := by
  induction h with
  | nil a =>
    intro x priorEvents hx
    exact ⟨x,priorEvents,hx,Walk.nil _⟩
  | cons first _ ih =>
    intro x priorEvents hx
    rw [← hx] at first
    obtain ⟨y,ev,hy,hcross⟩ := recover_shifted_crossing first
    obtain ⟨z,trace,hz,htail⟩ := ih y (priorEvents ++ [ev]) hy
    exact ⟨z,trace,hz,Walk.cons ⟨ev,hcross,rfl⟩ htail⟩

theorem recover_logged_halfgraph_walk {n k cost : ℕ} {x y : ShiftedState n k}
    (h : Walk (Slide (halfGraph n)) cost (realizeShifted x) (realizeShifted y)) :
    ∃ trace, Walk (LoggedEdge ShiftedCrossing) cost (x,[]) (y,trace) := by
  obtain ⟨y',trace,hy',hwalk⟩ := recover_logged_halfgraph_walk_aux h x [] rfl
  have he := realizeShifted_injective hy'
  exact ⟨trace,he ▸ hwalk⟩

theorem exists_realizeShifted {n k : ℕ} {I : Finset (Vertex n)}
    (hI : Independent (halfGraph n) I) (hc : I.card = k) :
    ∃ x : ShiftedState n k, realizeShifted x = I := by
  obtain ⟨s,hs,ranks,hr,h⟩ := exists_orderedState hI hc
  exact ⟨shiftedOfOrdered s hs ranks hr,(realize_shiftedOfOrdered _ _ _ _).trans h⟩

theorem exact_cost_logged_halfgraph_walk_iff {n k cost : ℕ} {x y : ShiftedState n k} :
    Walk (Slide (halfGraph n)) cost (realizeShifted x) (realizeShifted y) ↔
      ∃ trace, Walk (LoggedEdge ShiftedCrossing) cost (x,[]) (y,trace) :=
  ⟨recover_logged_halfgraph_walk,fun ⟨_,h⟩ => realize_logged_halfgraph_walk h⟩

end TokenSlidingDistances
