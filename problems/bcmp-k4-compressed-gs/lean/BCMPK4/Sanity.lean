import BCMPK4.Statement

/-!
# Sanity of `BCMPK4.Statement`

* `G♭_s` has `s + 2` states.
* `s = 0`: there is no direction, so no arena; the quantifier `0 < s` excludes only this case.
* An empty memory set never wins, so the bound `Fintype.card M ≤ s` contains the trivial case
  `M = ∅` and is met by `M = Unit` at `s = 1`.
* The state `p` is entered only from `q̂`, by a direction `c_{2i−1}`; at a node whose last letter is
  `c_{2i−1}` the edges of `p` are exactly those of `p_i` in `G_s`. Both for every `s`.
* Regression guards at the fixed size `s = 1` (two directions `c_1, c_2`).
* The telescope of `Statement` has a model.
-/

set_option autoImplicit false

namespace BCMPK4

open BCMP

/-- `FlatState s` is `{q̂} ⊕ {p} ⊕ {q_i}`. -/
def flatStateEquiv (s : ℕ) : FlatState s ≃ Unit ⊕ Unit ⊕ Fin s where
  toFun
    | .hat => .inl ()
    | .p => .inr (.inl ())
    | .q i => .inr (.inr i)
  invFun
    | .inl () => .hat
    | .inr (.inl ()) => .p
    | .inr (.inr i) => .q i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- `G♭_s` has `s + 2` states. -/
theorem card_flatState (s : ℕ) : Fintype.card (FlatState s) = s + 2 := by
  rw [Fintype.card_congr (flatStateEquiv s)]
  simp
  omega

/-- For `s = 0` the tree has no direction, so no arena exists on it (every position needs an
outgoing edge, p. 9): `G♭_0` and `G_0` are not games. -/
theorem no_arena_zero (Q Λ : Type) : IsEmpty (Arena (Fin (2 * 0)) Q Λ) :=
  ⟨fun A => by
    obtain ⟨_, d, _, _⟩ := A.total A.init
    exact absurd d.isLt (by omega)⟩

/-- A memory set with no element carries no strategy (it has no initial memory state). -/
theorem not_winsWithMemory_empty {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) :
    ¬ WinsWithMemory G pl Empty :=
  fun ⟨S, _⟩ => S.init.elim

/-- Every edge of `G♭_s` into `p` starts at `q̂` and its target node ends with a letter
`c_{2i−1}`. -/
theorem flatEdge_into_p {s : ℕ} {w : Node (Fin (2 * s))} {x : FlatState s} {l : Fin 3}
    {d : Fin (2 * s)} (h : FlatEdge s (w, x) l d .p) :
    x = .hat ∧ ∃ i : Fin s, (w ++ [d]).getLast?.map Fin.val = some (2 * i.val) := by
  cases x with
  | hat =>
    simp only [FlatEdge] at h
    obtain ⟨i, -, hd, -⟩ := h
    exact ⟨rfl, i, by simp [hd]⟩
  | p =>
    simp only [FlatEdge] at h
    rcases h with ⟨i, -, ht, -⟩ | ⟨-, -, -, ht⟩ <;> cases ht
  | q i =>
    simp only [FlatEdge] at h
    rcases h with ⟨-, -, ht | ht⟩ <;> cases ht

/-- At a node whose last letter is `c_{2i−1}`, the edges of `p` in `G♭_s` are exactly the edges of
`p_i` in `G_s` (p. 29): target `q_i`, and either label 1 (priority 2) with direction `c_{2i}` or
label 2 (priority 3) with direction `c_1`. -/
theorem flatEdge_p_request {s : ℕ} {w : Node (Fin (2 * s))} {i : Fin s}
    (h : w.getLast?.map Fin.val = some (2 * i.val)) (l : Fin 3) (d : Fin (2 * s))
    (t : FlatState s) :
    FlatEdge s (w, .p) l d t ↔
      t = .q i ∧ ((l = 1 ∧ d.val = 2 * i.val + 1) ∨ (l = 2 ∧ d.val = 0)) := by
  simp only [FlatEdge]
  constructor
  · rintro (⟨j, hj, ht, hl⟩ | ⟨hn, -⟩)
    · have hji : j = i := by
        rw [hj] at h
        exact Fin.ext (by have := Option.some_inj.mp h; omega)
      subst hji
      exact ⟨ht, hl⟩
    · exact absurd h (hn i)
  · rintro ⟨ht, hl⟩
    exact Or.inl ⟨i, h, ht, hl⟩

/-- Regression guard, `s = 1`: from `(ε, q̂)` Adam requests level 1 by `c_1` and enters `p`. -/
example : FlatEdge 1 ([], .hat) 0 ⟨0, by omega⟩ .p := ⟨0, rfl, rfl, rfl⟩

/-- Regression guard, `s = 1`: at `(c_1, p)` Eve answers with priority 3 by `c_1` or with
priority 2 by `c_2`, entering `q_1`. -/
example : FlatEdge 1 ([⟨0, by omega⟩], .p) 2 ⟨0, by omega⟩ (.q 0) ∧
    FlatEdge 1 ([⟨0, by omega⟩], .p) 1 ⟨1, by omega⟩ (.q 0) :=
  ⟨(flatEdge_p_request (i := 0) rfl _ _ _).mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩,
    (flatEdge_p_request (i := 0) rfl _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Regression guard, `s = 1`: at `(c_1, p)` there is no edge back to `q̂`. -/
example : ¬ FlatEdge 1 ([⟨0, by omega⟩], .p) 0 ⟨0, by omega⟩ .hat := fun h => by
  have := ((flatEdge_p_request (i := 0) rfl _ _ _).mp h).1
  cases this

/-- Regression guard, `s = 1`: at `(c_2, p)`, a position not reachable from `(ε, q̂)`, only the
edge kept for totality exists. -/
example : FlatEdge 1 ([⟨1, by omega⟩], .p) 0 ⟨0, by omega⟩ .hat := by
  refine Or.inr ⟨fun i hi => ?_, rfl, rfl, rfl⟩
  change some 1 = some (2 * i.val) at hi
  have := Option.some_inj.mp hi
  omega

/-- `G♭_s` has `W1` full and `W2` empty, and starts at `(ε, q̂)`. -/
theorem gflat_W (s : ℕ) (hs : 0 < s) :
    (Gflat s hs).W 0 = Set.univ ∧ (Gflat s hs).W 1 = ∅ ∧ (Gflat s hs).arena.init = ([], .hat) :=
  ⟨rfl, rfl, rfl⟩

/-- Satisfiability of the telescope of `Statement`: `s = 1` meets `0 < s`, and `M = Unit` meets
`Fintype.card M ≤ s`, in both parts. -/
theorem statement_witness :
    (∃ s : ℕ, ∃ _ : 0 < s, (∃ _ : Fin 3, True) ∧
      ∃ M : Type, ∃ _ : Fintype M, ∃ _ : Fintype.card M ≤ s, True) ∧
    ∃ s : ℕ, ∃ _ : 0 < s, True :=
  ⟨⟨1, Nat.one_pos, ⟨0, trivial⟩, Unit, inferInstance, le_rfl, trivial⟩, 1, Nat.one_pos, trivial⟩

end BCMPK4
