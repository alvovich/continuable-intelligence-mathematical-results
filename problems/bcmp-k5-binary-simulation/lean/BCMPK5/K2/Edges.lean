import BCMPK5.K2.Statement
import BCMPK5.K2.Basic

/-!
# The edges of `G_s` and steps of plays consistent with a strategy with memory
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

section General

variable {D Q Λ M : Type} {A : Arena D Q Λ} {pl : Player}

theorem choose_congr (S : MemStrategy A pl M) (m : M) {v v' : Pos D Q} (h : v = v')
    (hv : A.owner v = pl) (hv' : A.owner v' = pl) : S.choose m v hv = S.choose m v' hv' := by
  subst h
  rfl

/-- At a step of a play consistent with a strategy with memory that starts in a position of the
strategy's owner, the play takes the edge chosen with the memory read so far. -/
theorem consistent_step (S : MemStrategy A pl M) {π : ℕ → A.Edge} (hπ : A.IsPlay π)
    (hc : S.toStrategy.Consistent π) (n : ℕ) (ho : A.owner (π n).src = pl) :
    π n = S.choose (S.memory (A.hist π n)) (π n).src ho := by
  have ho' : A.owner (A.endPos (A.hist π n)) = pl := by rw [← src_eq_endPos hπ n]; exact ho
  exact (hc n ho').trans (choose_congr S _ (src_eq_endPos hπ n).symm ho' ho)

end General

variable {s : ℕ} {hs : 0 < s}

theorem edge_hat (e : (Gs s hs).arena.Edge) (h : e.src.2 = .hat) :
    ∃ i : Fin s, e.label = 0 ∧ e.dir.val = 2 * i.val ∧ e.tgt = .p i := by
  obtain ⟨⟨w, st⟩, l, d, t, hl⟩ := e
  dsimp only at h
  subst h
  exact hl

theorem edge_p (e : (Gs s hs).arena.Edge) {i : Fin s} (h : e.src.2 = .p i) :
    e.tgt = .q i ∧ ((e.label = 1 ∧ e.dir.val = 2 * i.val + 1) ∨ (e.label = 2 ∧ e.dir.val = 0)) := by
  obtain ⟨⟨w, st⟩, l, d, t, hl⟩ := e
  dsimp only at h
  subst h
  exact hl

theorem edge_q (e : (Gs s hs).arena.Edge) {i : Fin s} (h : e.src.2 = .q i) :
    e.label = 0 ∧ e.dir.val < 2 * (i.val + 1) ∧ (e.tgt = .q i ∨ e.tgt = .hat) := by
  obtain ⟨⟨w, st⟩, l, d, t, hl⟩ := e
  dsimp only at h
  subst h
  exact hl

/-- An edge with a nonzero label is an answer of Eve at some `p_i`. -/
theorem edge_label_ne_zero (e : (Gs s hs).arena.Edge) (h : e.label ≠ 0) :
    ∃ i : Fin s, e.src.2 = .p i := by
  rcases hst : e.src.2 with _ | i | i
  · exact absurd (edge_hat e hst).choose_spec.1 h
  · exact absurd (edge_q e hst).1 h
  · exact ⟨i, rfl⟩

/-- Only the edges from `q̂` enter a state `p_i`. -/
theorem edge_tgt_p (e : (Gs s hs).arena.Edge) {i : Fin s} (h : e.tgt = .p i) :
    e.src.2 = .hat ∧ e.dir.val = 2 * i.val := by
  rcases hst : e.src.2 with _ | j | j
  · obtain ⟨j, -, hd, ht⟩ := edge_hat e hst
    rw [h] at ht
    cases ht
    exact ⟨rfl, hd⟩
  · rcases (edge_q e hst).2.2 with ht | ht <;> rw [h] at ht <;> cases ht
  · have := (edge_p e hst).1
    rw [h] at this
    cases this

theorem owner_p (w : List (Fin (2 * s))) (i : Fin s) :
    (Gs s hs).arena.owner (w, .p i) = .eve := rfl

/-- The branch of a play of `G_s` is the sequence of its directions (the initial node is `ε`). -/
theorem branch_eq (π : ℕ → (Gs s hs).arena.Edge) :
    (Gs s hs).arena.branch π = fun n => (π n).dir := by
  funext n
  simp [Arena.branch, Gs]

theorem src_succ {π : ℕ → (Gs s hs).arena.Edge} (hπ : (Gs s hs).arena.IsPlay π) (n : ℕ) :
    (π (n + 1)).src.2 = (π n).tgt := by
  rw [hπ.2 n]
  rfl

end BCMPK2
