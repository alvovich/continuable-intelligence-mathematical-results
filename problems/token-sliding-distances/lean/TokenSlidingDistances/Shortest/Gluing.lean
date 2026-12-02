import TokenSlidingDistances.Shortest.EdgeCounts
namespace TokenSlidingDistances

universe u v

/-- Add an append-only trace to the existing exact-cost walk relation. -/
def LoggedEdge {σ : Type u} {Tag : Type v} (step : Tag → ℕ → σ → σ → Prop)
    (w : ℕ) (a b : σ × List Tag) : Prop :=
  ∃ tag, step tag w a.1 b.1 ∧ b.2 = a.2 ++ [tag]

/-- Prefixing a log preserves the same walk and costs. -/
theorem logged_walk_prepend {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop}
    {x y : σ} {before after : List Tag} {n : ℕ}
    (h : Walk (LoggedEdge step) n (x, before) (y, after)) (prior : List Tag) :
    Walk (LoggedEdge step) n (x, prior ++ before) (y, prior ++ after) := by
  refine h.map (fun a => (a.1, prior ++ a.2)) ?_
  intro cost a b he
  obtain ⟨tag, ht, hlog⟩ := he
  exact ⟨tag, ht, by dsimp; rw [hlog, List.append_assoc]⟩

/-- Two logged pieces compose without modifying the order of either piece. -/
theorem logged_walk_append {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {x y z : σ}
    {left right : List Tag} {n m : ℕ}
    (hleft : Walk (LoggedEdge step) n (x, []) (y, left))
    (hright : Walk (LoggedEdge step) m (y, []) (z, right)) :
    Walk (LoggedEdge step) (n + m) (x, []) (z, left ++ right) :=
  hleft.append (by simpa only [List.append_nil] using logged_walk_prepend hright left)

/-- Splice a closed excursion at a visit and keep the exact sum of costs.
A projection that excludes all its tags recovers the original projected word. -/
theorem splice_closed_walk {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {x y z : σ}
    {left extra right : List Tag} {n d m : ℕ} {keep : Tag → Bool}
    (hleft : Walk (LoggedEdge step) n (x, []) (y, left))
    (hclosed : Walk (LoggedEdge step) d (y, []) (y, extra))
    (hright : Walk (LoggedEdge step) m (y, []) (z, right))
    (hproj : extra.filter keep = []) :
    Walk (LoggedEdge step) (n + d + m) (x, []) (z, (left ++ extra) ++ right) ∧
      ((left ++ extra) ++ right).filter keep = (left ++ right).filter keep := by
  refine ⟨logged_walk_append (logged_walk_append hleft hclosed) hright, ?_⟩
  rw [List.filter_append, List.filter_append, List.filter_append, hproj, List.append_nil]

/-- When the central pieces contain no tags in an excursion's block, its projection is exact. -/
theorem splice_projection_of_excursion {Tag : Type v} {left extra right : List Tag}
    {keep : Tag → Bool} (hl : left.filter keep = []) (hr : right.filter keep = []) :
    ((left ++ extra) ++ right).filter keep = extra.filter keep := by
  rw [List.filter_append, List.filter_append, hl, hr, List.nil_append, List.append_nil]

end TokenSlidingDistances
