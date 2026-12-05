import BCMPK7.Statement

/-!
# Sanity of `BCMPK7.Statement`

* `H_s` has `s + 1` states.
* `s = 0`: there is no direction, so no arena; the quantifier `0 < s` excludes only this case.
* An empty memory set never wins, so the bound `Fintype.card M ≤ s` contains the trivial case
  `M = ∅` and is met by `M = Unit` at `s = 1`.
* Every edge at a state `q_i` has priority 1. The state `p` is entered only from a state `q_i`, by
  a request `c_{2j−1}`; at a node whose last letter is `c_{2j−1}` the edges of `p` are exactly the
  two edges of `p_j` in `G_s`; from every `q_i` the level-`s` request is available. All for every
  `s`.
* `H_1` is the two-state game of the case `s = 1`: at `q_1`, label 0 and either any direction with
  target `q_1` or the direction `c_1` with target `p`; at a node ending in `c_1`, the two answers of
  Eve; `W3` is "`c_2` infinitely often".
* Regression guards at the fixed size `s = 2` (four directions `c_1, …, c_4`).
* The telescope of `Statement` has a model.
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP

/-- `HState s` is `{p} ⊕ {q_i}`. -/
def hStateEquiv (s : ℕ) : HState s ≃ Unit ⊕ Fin s where
  toFun
    | .p => .inl ()
    | .q i => .inr i
  invFun
    | .inl () => .p
    | .inr i => .q i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ <;> rfl

/-- `H_s` has `s + 1` states. -/
theorem card_hState (s : ℕ) : Fintype.card (HState s) = s + 1 := by
  rw [Fintype.card_congr (hStateEquiv s)]
  simp
  omega

/-- For `s = 0` the tree has no direction, so no arena exists on it (every position needs an
outgoing edge, p. 9): `H_0` is not a game. -/
theorem no_arena_zero (Q Λ : Type) : IsEmpty (Arena (Fin (2 * 0)) Q Λ) :=
  ⟨fun A => by
    obtain ⟨_, d, _, _⟩ := A.total A.init
    exact absurd d.isLt (by omega)⟩

/-- A memory set with no element carries no strategy (it has no initial memory state). -/
theorem not_winsWithMemory_empty {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) :
    ¬ WinsWithMemory G pl Empty :=
  fun ⟨S, _⟩ => S.init.elim

/-- Every edge at a state `q_i` has label 0 (priority 1). -/
theorem hEdge_q_label {s : ℕ} {w : Node (Fin (2 * s))} {i : Fin s} {l : Fin 3}
    {d : Fin (2 * s)} {t : HState s} (h : HEdge s (w, .q i) l d t) : l = 0 :=
  h.1

/-- Every edge of `H_s` into `p` is a request: it starts at a state `q_i`, has label 0, and its
direction is some `c_{2j−1}`. -/
theorem hEdge_into_p {s : ℕ} {w : Node (Fin (2 * s))} {x : HState s} {l : Fin 3}
    {d : Fin (2 * s)} (h : HEdge s (w, x) l d .p) :
    (∃ i : Fin s, x = .q i) ∧ l = 0 ∧ ∃ j : Fin s, d.val = 2 * j.val := by
  cases x with
  | p =>
    simp only [HEdge] at h
    rcases h with ⟨j, -, ht, -⟩ | ⟨-, -, -, j, -, ht⟩ <;> cases ht
  | q i =>
    simp only [HEdge] at h
    obtain ⟨hl, ⟨-, ht | ⟨i', -, ht⟩⟩ | ⟨j, hd, -⟩⟩ := h
    · cases ht
    · cases ht
    · exact ⟨⟨i, rfl⟩, hl, j, hd⟩

/-- At a node whose last letter is `c_{2j−1}`, the edges of `p` in `H_s` are exactly the edges of
`p_j` in `G_s` (p. 29): target `q_j`, and either label 1 (priority 2) with direction `c_{2j}` or
label 2 (priority 3) with direction `c_1`. -/
theorem hEdge_p_request {s : ℕ} {w : Node (Fin (2 * s))} {j : Fin s}
    (h : w.getLast?.map Fin.val = some (2 * j.val)) (l : Fin 3) (d : Fin (2 * s))
    (t : HState s) :
    HEdge s (w, .p) l d t ↔
      t = .q j ∧ ((l = 1 ∧ d.val = 2 * j.val + 1) ∨ (l = 2 ∧ d.val = 0)) := by
  simp only [HEdge]
  constructor
  · rintro (⟨k, hk, ht, hl⟩ | ⟨hn, -⟩)
    · have hkj : k = j := by
        rw [hk] at h
        exact Fin.ext (by have := Option.some_inj.mp h; omega)
      subst hkj
      exact ⟨ht, hl⟩
    · exact absurd h (hn j)
  · rintro ⟨ht, hl⟩
    exact Or.inl ⟨j, h, ht, hl⟩

/-- From every state `q_i` at every node, the request of level `s` (direction `c_{2s−1}`, target
`p`) is an edge of `H_s`. -/
theorem hEdge_request_top {s : ℕ} (hs : 0 < s) (w : Node (Fin (2 * s))) (i : Fin s) :
    HEdge s (w, .q i) 0 ⟨2 * (s - 1), by omega⟩ .p :=
  ⟨rfl, Or.inr ⟨⟨s - 1, by omega⟩, rfl, rfl⟩⟩

/-- `H_s` has `W1` full and `W2` empty, and starts at `(ε, q_s)`. -/
theorem hs_W (s : ℕ) (hs : 0 < s) :
    (Hs s hs).W 0 = Set.univ ∧ (Hs s hs).W 1 = ∅ ∧
      (Hs s hs).arena.init = ([], .q ⟨s - 1, by omega⟩) :=
  ⟨rfl, rfl, rfl⟩

/-- The case `s = 1`, at `q_1`: label 0 (priority 1), and either any direction with target `q_1`
(filler) or the direction `c_1` with target `p` (request); there is no switch. -/
theorem hEdge_one_q (w : Node (Fin (2 * 1))) (l : Fin 3) (d : Fin (2 * 1)) (t : HState 1) :
    HEdge 1 (w, .q 0) l d t ↔ l = 0 ∧ (t = .q 0 ∨ (d.val = 0 ∧ t = .p)) := by
  simp only [HEdge]
  constructor
  · rintro ⟨hl, ⟨-, ht | ⟨i', hi', -⟩⟩ | ⟨j, hd, ht⟩⟩
    · exact ⟨hl, Or.inl ht⟩
    · exact absurd hi' (by simp)
    · have := j.isLt
      exact ⟨hl, Or.inr ⟨by omega, ht⟩⟩
  · rintro ⟨hl, ht | ⟨hd, ht⟩⟩
    · have := d.isLt
      exact ⟨hl, Or.inl ⟨by simp; omega, Or.inl ht⟩⟩
    · exact ⟨hl, Or.inr ⟨0, by simp [hd], ht⟩⟩

/-- The case `s = 1`: `W3` is the set of branches in which `c_2` occurs infinitely often. -/
theorem gsW3_one : GsW3 1 = {b | InfOften b (⟨1, by omega⟩ : Fin (2 * 1))} := by
  ext b
  constructor
  · rintro ⟨j, ⟨hj, -⟩, he⟩
    have hj1 : j = ⟨1, by omega⟩ := by
      have := j.isLt
      have hne : j.val ≠ 0 := fun h0 => by rw [h0] at he; exact Nat.not_even_one he
      exact Fin.ext (show j.val = 1 by omega)
    subst hj1
    exact hj
  · intro hb
    refine ⟨⟨1, by omega⟩, ⟨hb, fun c _ => ?_⟩, ⟨1, rfl⟩⟩
    have := c.isLt
    exact Fin.le_def.mpr (by simp; omega)

/-- Regression guard, `s = 2`: from `(ε, q_2)` Adam may fill with `c_4`, switch to `q_1` with
`c_3`, or request level 1 by `c_1` or level 2 by `c_3`. -/
example : HEdge 2 ([], .q 1) 0 ⟨3, by omega⟩ (.q 1) ∧
    HEdge 2 ([], .q 1) 0 ⟨2, by omega⟩ (.q 0) ∧
    HEdge 2 ([], .q 1) 0 ⟨0, by omega⟩ .p ∧
    HEdge 2 ([], .q 1) 0 ⟨2, by omega⟩ .p :=
  ⟨⟨rfl, Or.inl ⟨by decide, Or.inl rfl⟩⟩,
    ⟨rfl, Or.inl ⟨by decide, Or.inr ⟨0, by decide, rfl⟩⟩⟩,
    ⟨rfl, Or.inr ⟨0, rfl, rfl⟩⟩,
    ⟨rfl, Or.inr ⟨1, rfl, rfl⟩⟩⟩

/-- Regression guard, `s = 2`: at `q_1` the filler bound is `c_2`, so `c_3` is no filler, and there
is no switch upward to `q_2`. -/
example : ¬ HEdge 2 ([], .q 0) 0 ⟨2, by omega⟩ (.q 0) ∧
    ¬ HEdge 2 ([], .q 0) 0 ⟨0, by omega⟩ (.q 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, ⟨hd, -⟩ | ⟨j, -, ht⟩⟩
    · exact absurd hd (by decide)
    · cases ht
  · rintro ⟨-, ⟨-, ht | ⟨i', hi', ht⟩⟩ | ⟨j, -, ht⟩⟩
    · cases ht
    · cases ht
      exact absurd hi' (by decide)
    · cases ht

/-- Regression guard, `s = 2`: at `(c_3, p)` Eve answers with priority 2 by `c_4` or with
priority 3 by `c_1`, entering `q_2`. -/
example : HEdge 2 ([⟨2, by omega⟩], .p) 1 ⟨3, by omega⟩ (.q 1) ∧
    HEdge 2 ([⟨2, by omega⟩], .p) 2 ⟨0, by omega⟩ (.q 1) :=
  ⟨(hEdge_p_request (j := 1) rfl _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
    (hEdge_p_request (j := 1) rfl _ _ _).mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Regression guard, `s = 2`: at `(c_2, p)`, a position not reachable from `(ε, q_2)`, only the
edge kept for totality exists. -/
example : HEdge 2 ([⟨1, by omega⟩], .p) 0 ⟨0, by omega⟩ (.q 0) := by
  refine Or.inr ⟨fun j hj => ?_, rfl, rfl, 0, rfl, rfl⟩
  change some 1 = some (2 * j.val) at hj
  have := Option.some_inj.mp hj
  omega

/-- Satisfiability of the telescope of `Statement`: `s = 1` meets `0 < s`, and `M = Unit` meets
`Fintype.card M ≤ s`, in both parts. -/
theorem statement_witness :
    (∃ s : ℕ, ∃ _ : 0 < s, (∃ _ : Fin 3, True) ∧
      ∃ M : Type, ∃ _ : Fintype M, ∃ _ : Fintype.card M ≤ s, True) ∧
    ∃ s : ℕ, ∃ _ : 0 < s, True :=
  ⟨⟨1, Nat.one_pos, ⟨0, trivial⟩, Unit, inferInstance, le_rfl, trivial⟩, 1, Nat.one_pos, trivial⟩

end BCMPK7
