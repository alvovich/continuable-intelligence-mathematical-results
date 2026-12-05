import BCMPK11.K8.Sanity

/-!
# The forward direction and the shift of a residual by one edge

Here "the note" is the accompanying note on the residual index (same authors).

* `forward`: a strategy with at most `k` memory states has residual index at most `k` at every
  position (the `⇒` direction of the residual-index theorem).
* `endFrom_cons`, `isPathFrom_cons`: reading a continuation that starts with the edge `e`.
* `shift e r`: the residual `r` read after the edge `e`; `residual_append_singleton`: the residual
  after `h ++ [e]` is `shift e` of the residual after `h` when `e` leaves the end of `h`. So the
  residual after one more edge is a function of the residual before it and of the edge.
-/

set_option autoImplicit false

namespace BCMPK8

open BCMP

section Shift

variable {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player}

/-- Proposition 7 of the note, the forward direction of the residual-index theorem. -/
theorem forward (G : Game D Q Λ) (pl : Player) (k : ℕ) (hw : WinsWithMemoryBound G pl k) :
    ∃ σ : Strategy G.arena pl, G.IsWinning σ ∧ ∀ v : Pos D Q, residualIndex σ v ≤ k := by
  obtain ⟨M, _, hc, S, hS⟩ := hw
  exact ⟨S.toStrategy, hS, fun v =>
    (residualIndex_toStrategy_le S v).trans (by exact_mod_cast hc)⟩

theorem endFrom_cons (x : Pos D Q) (e : A.Edge) (g : List A.Edge) :
    endFrom A x (e :: g) = endFrom A e.target g := by
  unfold endFrom
  rw [List.getLast?_cons]
  cases g.getLast? <;> rfl

theorem isPathFrom_cons (x : Pos D Q) (e : A.Edge) (g : List A.Edge) :
    IsPathFrom A x (e :: g) ↔ e.src = x ∧ IsPathFrom A e.target g := by
  constructor
  · intro hp
    refine ⟨hp 0 (Nat.succ_pos _), fun i hi => ?_⟩
    have := hp (i + 1) (Nat.succ_lt_succ hi)
    simpa [List.take_succ_cons, endFrom_cons] using this
  · rintro ⟨he, hp⟩ i hi
    cases i with
    | zero => exact he
    | succ i =>
      have := hp i (Nat.lt_of_succ_lt_succ hi)
      simpa [List.take_succ_cons, endFrom_cons] using this

/-- The shift of a residual by an edge `e`: the residual on continuations from `e.target`. -/
noncomputable def shift (e : A.Edge) (r : List A.Edge → Option A.Edge) :
    List A.Edge → Option A.Edge := by
  classical
  exact fun g => if IsPathFrom A e.target g then r (e :: g) else none

/-- Lemma 8 of the note: the residual after `h ++ [e]` is the shift of the residual after `h`. -/
theorem residual_append_singleton (σ : Strategy A pl) (h : List A.Edge) (e : A.Edge)
    (he : e.src = A.endPos h) :
    residual σ (h ++ [e]) = shift e (residual σ h) := by
  have hend : A.endPos (h ++ [e]) = e.target := by
    rw [endPos_append]; rfl
  funext g
  simp only [shift]
  by_cases hg : IsPathFrom A e.target g
  · rw [if_pos hg]
    simp only [residual]
    by_cases ho : A.owner (endFrom A e.target g) = pl
    · have c1 : IsPathFrom A (A.endPos (h ++ [e])) g ∧
          A.owner (endFrom A (A.endPos (h ++ [e])) g) = pl := by rw [hend]; exact ⟨hg, ho⟩
      have c2 : IsPathFrom A (A.endPos h) (e :: g) ∧
          A.owner (endFrom A (A.endPos h) (e :: g)) = pl := by
        rw [isPathFrom_cons, endFrom_cons]; exact ⟨⟨he, hg⟩, ho⟩
      rw [dif_pos c1, dif_pos c2]
      exact congrArg some (move_congr σ (by simp) _ _)
    · have c1 : ¬ (IsPathFrom A (A.endPos (h ++ [e])) g ∧
          A.owner (endFrom A (A.endPos (h ++ [e])) g) = pl) := by rw [hend]; exact fun c => ho c.2
      have c2 : ¬ (IsPathFrom A (A.endPos h) (e :: g) ∧
          A.owner (endFrom A (A.endPos h) (e :: g)) = pl) := by
        rw [endFrom_cons]; exact fun c => ho c.2
      rw [dif_neg c1, dif_neg c2]
  · rw [if_neg hg]
    simp only [residual]
    have c1 : ¬ (IsPathFrom A (A.endPos (h ++ [e])) g ∧
        A.owner (endFrom A (A.endPos (h ++ [e])) g) = pl) := by rw [hend]; exact fun c => hg c.1
    rw [dif_neg c1]

end Shift

end BCMPK8
