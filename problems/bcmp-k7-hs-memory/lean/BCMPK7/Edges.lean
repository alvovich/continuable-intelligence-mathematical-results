import BCMPK7.Statement
import BCMPK7.K2.Loop

/-!
# The edges of `H_s`

The shape of every edge of `H_s` by the state of its source, the answers of Eve at a node whose
last letter is a request letter `c_{2j-1}`, and named Adam edges (fillers, switches and requests).
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP BCMPK2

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

/-- The direction `c_{2j-1}` of a request of level `j` (index `2 * j.val`). -/
def dReq (j : Fin s) : Fin (2 * s) := ⟨2 * j.val, by have := j.isLt; omega⟩

/-- The direction `c_1`. -/
def dZero (hs : 0 < s) : Fin (2 * s) := ⟨0, Nat.mul_pos Nat.two_pos hs⟩

/-- The last letter of a node ending in a request letter of level `j`. -/
theorem getLast_req (w : List (Fin (2 * s))) (j : Fin s) :
    (w ++ [dReq j]).getLast?.map Fin.val = some (2 * j.val) := by
  simp [dReq]

theorem edge_q (e : (Hs s hs).arena.Edge) {i : Fin s} (h : e.src.2 = .q i) :
    e.label = 0 ∧ ((e.dir.val < 2 * (i.val + 1) ∧
      (e.tgt = .q i ∨ ∃ i' : Fin s, i' < i ∧ e.tgt = .q i')) ∨
        ∃ j : Fin s, e.dir.val = 2 * j.val ∧ e.tgt = .p) := by
  obtain ⟨⟨w, st⟩, l, d, t, hl⟩ := e
  dsimp only at h
  subst h
  exact hl

theorem edge_p (e : (Hs s hs).arena.Edge) (h : e.src.2 = .p) :
    (∃ j : Fin s, e.src.1.getLast?.map Fin.val = some (2 * j.val) ∧ e.tgt = .q j ∧
        ((e.label = 1 ∧ e.dir.val = 2 * j.val + 1) ∨ (e.label = 2 ∧ e.dir.val = 0))) ∨
      ((∀ j : Fin s, e.src.1.getLast?.map Fin.val ≠ some (2 * j.val)) ∧ e.label = 0 ∧
        e.dir.val = 0 ∧ ∃ j : Fin s, j.val = 0 ∧ e.tgt = .q j) := by
  obtain ⟨⟨w, st⟩, l, d, t, hl⟩ := e
  dsimp only at h
  subst h
  exact hl

/-- At a node whose last letter is `c_{2j-1}`, the edges of `p` are the two answers of level `j`. -/
theorem edge_p_level (e : (Hs s hs).arena.Edge) (h : e.src.2 = .p) {j : Fin s}
    (hj : e.src.1.getLast?.map Fin.val = some (2 * j.val)) :
    e.tgt = .q j ∧ ((e.label = 1 ∧ e.dir.val = 2 * j.val + 1) ∨ (e.label = 2 ∧ e.dir.val = 0)) := by
  rcases edge_p e h with ⟨j', hj', ht, hl⟩ | ⟨hno, -⟩
  · have hjj : j' = j := by
      rw [hj] at hj'
      simp only [Option.some.injEq] at hj'
      exact Fin.ext (by omega)
    subst hjj
    exact ⟨ht, hl⟩
  · exact absurd hj (hno j)

/-- An edge with a nonzero label is an answer of Eve at a node ending in a request letter. -/
theorem edge_label_ne_zero (e : (Hs s hs).arena.Edge) (h : e.label ≠ 0) :
    e.src.2 = .p ∧ ∃ j : Fin s, e.src.1.getLast?.map Fin.val = some (2 * j.val) := by
  rcases hst : e.src.2 with _ | i
  · rcases edge_p e hst with ⟨j, hj, -⟩ | ⟨-, hl, -⟩
    · exact ⟨rfl, j, hj⟩
    · exact absurd hl h
  · exact absurd (edge_q e hst).1 h

theorem owner_p (w : List (Fin (2 * s))) : (Hs s hs).arena.owner (w, .p) = .eve := rfl

/-- The branch of a play of `H_s` is the sequence of its directions (the initial node is `ε`). -/
theorem branch_eq (π : ℕ → (Hs s hs).arena.Edge) :
    (Hs s hs).arena.branch π = fun n => (π n).dir := by
  funext n
  simp [Arena.branch, Hs]

theorem src_succ {π : ℕ → (Hs s hs).arena.Edge} (hπ : (Hs s hs).arena.IsPlay π) (n : ℕ) :
    (π (n + 1)).src.2 = (π n).tgt := by
  rw [hπ.2 n]
  rfl

theorem src_succ_node {π : ℕ → (Hs s hs).arena.Edge} (hπ : (Hs s hs).arena.IsPlay π) (n : ℕ) :
    (π (n + 1)).src.1 = (π n).src.1 ++ [(π n).dir] := by
  rw [hπ.2 n]
  rfl

/-- Adam's move from `(u, q_k)` in a direction of `{c_1, …, c_{2k}}` to `q_i`, `i ≤ k` (a filler
when `i = k`, a switch otherwise). -/
def qEdge (u : List (Fin (2 * s))) (k i : Fin s) (hik : i ≤ k) (d : Fin (2 * s))
    (hd : d.val < 2 * (k.val + 1)) : (Hs s hs).arena.Edge :=
  ⟨(u, .q k), 0, d, .q i, ⟨rfl, Or.inl ⟨hd, (eq_or_lt_of_le hik).elim
    (fun h => Or.inl (by rw [h])) (fun h => Or.inr ⟨i, h, rfl⟩)⟩⟩⟩

/-- Adam's request of level `j` from `(u, q_i)`. -/
def reqEdge (u : List (Fin (2 * s))) (i j : Fin s) : (Hs s hs).arena.Edge :=
  ⟨(u, .q i), 0, dReq j, .p, ⟨rfl, Or.inr ⟨j, rfl, rfl⟩⟩⟩

end BCMPK7
