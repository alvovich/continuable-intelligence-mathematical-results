import DoubleTreeMinors.Tar
import Mathlib.Order.Extension.Linear

/-! # Ordered vertex intervals with an exact overlap bound -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*} [Fintype V]

/-- Endpoint intervals of a graph with distinct closing positions. -/
structure WidthIntervals (G : SimpleGraph V) (k : ℕ) (I : Type*) [LinearOrder I] where
  first : V → I
  last : V → I
  valid : ∀ v, first v ≤ last v
  unique_last : Function.Injective last
  edge : ∀ {u v}, G.Adj u v → ∃ i, (first u ≤ i ∧ i ≤ last u) ∧ (first v ≤ i ∧ i ≤ last v)
  width : ∀ i, (univ.filter fun v => first v ≤ i ∧ i ≤ last v).card ≤ k + 1

namespace WidthIntervals

variable {G : SimpleGraph V} {k : ℕ} {I : Type*} [LinearOrder I]

/-- The interval bag at one position. -/
def bag (D : WidthIntervals G k I) (i : I) : Finset V :=
  univ.filter fun v => D.first v ≤ i ∧ i ≤ D.last v

@[simp] theorem mem_bag (D : WidthIntervals G k I) (i : I) (v : V) :
    v ∈ D.bag i ↔ D.first v ≤ i ∧ i ≤ D.last v := by
  simp [bag]

/-- A bounded path decomposition gives intervals by splitting each right-end tie. -/
theorem exists_widthIntervals {G : SimpleGraph V} {k : ℕ} (width : HasPathwidthAtMost G k) :
    ∃ l, Nonempty (WidthIntervals G k (Fin l ×ₗ ℕ)) := by
  classical
  obtain ⟨l, D, hD⟩ := width
  let occurs (v : V) : Finset (Fin l) := univ.filter fun i => v ∈ D.bag i
  have nonempty (v : V) : (occurs v).Nonempty := by
    obtain ⟨i, hi⟩ := D.covers v
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let left (v : V) := (occurs v).min' (nonempty v)
  let right (v : V) := (occurs v).max' (nonempty v)
  have left_mem (v : V) : v ∈ D.bag (left v) :=
    (mem_filter.mp (show left v ∈ univ.filter (fun i => v ∈ D.bag i) from
      min'_mem _ _)).2
  have right_mem (v : V) : v ∈ D.bag (right v) :=
    (mem_filter.mp (show right v ∈ univ.filter (fun i => v ∈ D.bag i) from
      max'_mem _ _)).2
  have lower (v : V) (i : Fin l) (h : v ∈ D.bag i) : left v ≤ i :=
    min'_le (occurs v) i (mem_filter.mpr ⟨mem_univ _, h⟩)
  have upper (v : V) (i : Fin l) (h : v ∈ D.bag i) : i ≤ right v :=
    le_max' (occurs v) i (mem_filter.mpr ⟨mem_univ _, h⟩)
  let rank := Fintype.equivFin V
  let first (v : V) : Fin l ×ₗ ℕ := toLex (left v, 0)
  let last (v : V) : Fin l ×ₗ ℕ := toLex (right v, (rank v).val + 1)
  have lower_lex {a : Fin l} {b : ℕ} {v : V} (h : left v ≤ a) :
      first v ≤ toLex (a, b) := by
    rcases lt_or_eq_of_le h with hlt | he
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨he, Nat.zero_le _⟩)
  have upper_lex {a : Fin l} {v : V} (h : a ≤ right v) :
      toLex (a, 0) ≤ last v := by
    rcases lt_or_eq_of_le h with hlt | he
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨he, Nat.zero_le _⟩)
  have first_projection {a b : Fin l ×ₗ ℕ} (h : a ≤ b) : (ofLex a).1 ≤ (ofLex b).1 := by
    rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  refine ⟨l, ⟨{
    first := first
    last := last
    valid := fun v => upper_lex (lower v _ (right_mem v))
    unique_last := ?_
    edge := ?_
    width := ?_
  }⟩⟩
  · intro u v eq
    have he : (rank u).val + 1 = (rank v).val + 1 := congrArg (fun p => (ofLex p).2) eq
    exact rank.injective (Fin.ext (by omega))
  · intro u v edge
    obtain ⟨i, hu, hv⟩ := D.edge edge
    exact ⟨toLex (i, 0), ⟨lower_lex (lower u i hu), upper_lex (upper u i hu)⟩,
      ⟨lower_lex (lower v i hv), upper_lex (upper v i hv)⟩⟩
  · intro i
    have sub : (univ.filter fun v => first v ≤ i ∧ i ≤ last v) ⊆ D.bag (ofLex i).1 := by
      intro v hv
      obtain ⟨lo, hi⟩ := (mem_filter.mp hv).2
      exact D.interval (first_projection lo) (first_projection hi) (left_mem v) (right_mem v)
    exact (card_le_card sub).trans (hD _)

end WidthIntervals

end DoubleTreeMinors
