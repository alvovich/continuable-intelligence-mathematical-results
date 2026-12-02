import TokenSlidingDistances.Shortest.GeometryLift
import TokenSlidingDistances.Shortest.DemandCover
import TokenSlidingDistances.Shortest.LoggedSplit
namespace TokenSlidingDistances

/-- Use one-based arithmetic edge indices for the line scheduling construction. -/
def naturalTag {k : ℕ} (e : Bool × Fin k) : Bool × ℕ := (e.1, e.2.val + 1)

theorem geometry_nat_edge {k n s t : ℕ} {e : Bool × Fin k}
    (h : GeometryEdge e n s t) : SplitEdge (naturalTag e) n s t := by
  refine ⟨h.1, ?_⟩
  obtain ⟨dir, i⟩ := e
  cases dir
  · obtain ⟨ht, hs⟩ := h.2
    exact ⟨by omega, hs⟩
  · obtain ⟨hs, ht⟩ := h.2
    exact ⟨by omega, ht⟩

theorem geometry_to_natural_walk {k s t n : ℕ} {trace : List (Bool × Fin k)}
    (h : Walk (LoggedEdge GeometryEdge) n (s, []) (t, trace)) :
    Walk (LoggedEdge SplitEdge) n (s, []) (t, trace.map naturalTag) := by
  refine h.map (fun a => (a.1, a.2.map naturalTag)) ?_
  intro w a b he
  obtain ⟨e, hg, hl⟩ := he
  exact ⟨naturalTag e, geometry_nat_edge hg, by simp [hl]⟩

theorem upEdges_naturalTag (k : ℕ) (trace : List (Bool × Fin k)) :
    upEdges (trace.map naturalTag) = (upIndices trace).map (fun i => i.val + 1) := by
  induction trace with
  | nil => rfl
  | cons ev rest ih =>
    obtain ⟨dir, i⟩ := ev
    cases dir
    · exact ih
    · exact congrArg ((i.val + 1) :: ·) ih

def finiteTag {k : ℕ} (hk : 0 < k) (e : Bool × ℕ) : Bool × Fin k :=
  (e.1, ⟨min (e.2 - 1) (k - 1), by omega⟩)

theorem finiteTag_nat {k : ℕ} (hk : 0 < k) {e : Bool × ℕ}
    (hlo : 0 < e.2) (hhi : e.2 ≤ k) : naturalTag (finiteTag hk e) = e := by
  obtain ⟨dir, i⟩ := e
  change (dir, min (i - 1) (k - 1) + 1) = (dir, i)
  congr
  omega

theorem nat_edge_geometry {n k s t : ℕ} (hk : 0 < k) {e : Bool × ℕ}
    (h : SplitEdge e n s t) (hl : 0 < e.2) (hh : e.2 ≤ k) :
    GeometryEdge (finiteTag hk e) n s t := by
  obtain ⟨dir, i⟩ := e
  refine ⟨h.1, ?_⟩
  have he : min (i - 1) (k - 1) + 1 = i := by omega
  cases dir
  · obtain ⟨ht, hs⟩ := h.2
    change t = min (i - 1) (k - 1) ∧ s = min (i - 1) (k - 1) + 1
    exact ⟨by omega, hs.trans he.symm⟩
  · obtain ⟨hs, ht⟩ := h.2
    change s = min (i - 1) (k - 1) ∧ t = min (i - 1) (k - 1) + 1
    exact ⟨by omega, ht.trans he.symm⟩

private theorem natural_to_geometry_aux {k : ℕ} (hk : 0 < k)
    {a b : ℕ × List (Bool × ℕ)} {n : ℕ}
    (h : Walk (LoggedEdge SplitEdge) n a b)
    (hbound : ∀ e ∈ b.2, 0 < e.2 ∧ e.2 ≤ k) :
    Walk (LoggedEdge GeometryEdge) n (a.1, a.2.map (finiteTag hk))
      (b.1, b.2.map (finiteTag hk)) := by
  induction h with
  | nil => exact Walk.nil _
  | @cons p q x y z he rest ih =>
    obtain ⟨e, htag, hlog⟩ := he
    obtain ⟨more, htail⟩ := logged_walk_postfix rest
    have hem : e ∈ z.2 := by
      rw [htail, hlog]
      simp
    obtain ⟨hl, hh⟩ := hbound e hem
    exact Walk.cons ⟨finiteTag hk e, nat_edge_geometry hk htag hl hh, by simp [hlog]⟩ (ih hbound)

/-- A bounded arithmetic-index word lifts to the finite token-label geometry at the same cost. -/
theorem natural_to_geometry_walk {k s t n : ℕ} (hk : 0 < k) {trace : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, trace))
    (hbound : ∀ e ∈ trace, 0 < e.2 ∧ e.2 ≤ k) :
    Walk (LoggedEdge GeometryEdge) n (s, []) (t, trace.map (finiteTag hk)) :=
  natural_to_geometry_aux hk h hbound

end TokenSlidingDistances
