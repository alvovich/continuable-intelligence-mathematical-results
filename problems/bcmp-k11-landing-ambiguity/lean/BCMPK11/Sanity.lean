import BCMPK11.Statement
import BCMPK11.K3.Plays

/-!
# Sanity of `BCMPK11.Statement`

* `lastLanding`: the empty list lands at the initial position (`lastLanding_nil`); the last landing
  is the initial position or the target of an edge of the list with label `2`
  (`lastLanding_cases`).
* Degenerate bound `c = 0`: the hypothesis of `LandingBound` is false for every strategy, since the
  empty history is a σ-history and lands at the initial position (`init_mem_landings`,
  `not_landing_hyp_zero`); a game has at least one state (`card_pos`), so the bound `|Q|` of
  `PublicBound` is at least `1`.
* A model of the hypotheses of `LandingBound` in which the bound is reached at `c = 2`: the chain
  game `twoGame` (one direction, one state, Adam owns every position), whose edges have label `0`,
  or label `2` from the root; Eve wins every play, at every position there are at most two
  landings (`twoGame_landings_le`), and at the position of depth one there are two
  (`twoGame_landings_two`).
* A model of the hypotheses of `PublicBound` with a nonempty set of nodes: the chain game `pubGame`
  (Eve owns every position) whose edge from the root has label `2` and every other edge label `0`;
  it is 3-public for `P = {[()]}` (`pubGame_threePublic`), and Eve wins it (`pubGame_wins`).
* `statement_witness`: the hypotheses of `Statement` hold in these models.
-/

set_option autoImplicit false

namespace BCMPK11

open BCMP

/-! ## Last landings -/

section Landing

variable {D Q : Type} {A : Arena D Q (Fin 3)}

theorem lastLanding_nil : lastLanding ([] : List A.Edge) = A.init := by
  simp [lastLanding]

/-- The last landing of `h` is the initial position or the target of an edge of `h` with
label `2`. -/
theorem lastLanding_cases (h : List A.Edge) :
    lastLanding h = A.init ∨ ∃ e ∈ h, e.label = 2 ∧ lastLanding h = e.target := by
  unfold lastLanding
  rcases hl : (h.filter fun e => decide (e.label = 2)).getLast? with _ | e
  · left; rw [hl]; rfl
  · right
    have hm := List.mem_of_getLast? hl
    rw [List.mem_filter] at hm
    exact ⟨e, hm.1, by simpa using hm.2, by rw [hl]; rfl⟩

/-- The empty list is a σ-history. -/
theorem isSigmaHistory_nil (σ : Strategy A .eve) : BCMPK3.IsSigmaHistory A σ [] :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- The initial position is a landing of every strategy at the initial position. -/
theorem init_mem_landings (σ : Strategy A .eve) : A.init ∈ landings σ A.init :=
  ⟨[], isSigmaHistory_nil σ, rfl, lastLanding_nil⟩

/-- Degenerate bound: at `c = 0` the hypothesis of `LandingBound` fails for every strategy. -/
theorem not_landing_hyp_zero (σ : Strategy A .eve) :
    ¬ ∀ u : Pos D Q, (landings σ u).encard ≤ (0 : ℕ) := by
  intro h
  have h0 := h A.init
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
  exact (Set.eq_empty_iff_forall_notMem.mp h0) _ (init_mem_landings σ)

end Landing

/-- A game has at least one state: the initial position carries one. -/
theorem card_pos {D Q : Type} [Fintype Q] {k : ℕ} (G : PrioritizedGame D Q k) :
    0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨G.arena.init.2⟩

/-! ## Winning conditions of the class without priority 2 -/

/-- `W_1 = 2^ω`, `W_2 = ∅`, `W_3 = 2^ω`. -/
def altW (D : Type) : Fin 3 → Set (Branch D) := fun i => if i = 1 then ∅ else Set.univ

theorem altW_zero (D : Type) : altW D 0 = Set.univ := by simp [altW]

theorem altW_one (D : Type) : altW D 1 = ∅ := by simp [altW]

/-- With `W = altW`, Eve wins every infinite path on which label `1` never occurs. -/
theorem eveWins_of_no_one {D Q : Type} (G : PrioritizedGame D Q 3) (hW : G.W = altW D)
    (π : ℕ → G.arena.Edge) (h1 : ∀ n, (π n).label ≠ 1) : G.eveWins π := by
  obtain ⟨i, hi, -⟩ := exists_unique_isMaxInfOften (fun n => (π n).label)
  refine ⟨i, hi, ?_⟩
  have hne : i ≠ 1 := by
    rintro rfl
    exact hi.1 (Set.finite_empty.subset fun n hn => h1 n hn)
  rw [hW]
  simp [altW, hne]

/-! ## A model of the hypotheses of `LandingBound` with two landings -/

/-- One direction, one state, Adam owns every position; an edge has label `0`, or label `2` when
it leaves the root. -/
def twoArena : Arena Unit Unit (Fin 3) where
  edge x l _ _ := l = 0 ∨ (l = 2 ∧ x.1 = [])
  owner _ := .adam
  init := ([], ())
  total _ := ⟨0, (), (), Or.inl rfl⟩

/-- The game of the class on `twoArena`. -/
def twoGame : PrioritizedGame Unit Unit 3 := ⟨twoArena, altW Unit⟩

/-- A strategy of Eve in `twoGame` (Eve owns no position; it is never consulted). -/
def twoSigma : Strategy twoGame.toGame.arena .eve where
  move h _ := ⟨twoArena.endPos h, 0, (), (), Or.inl rfl⟩
  move_src _ _ := rfl

theorem twoSigma_winning : twoGame.toGame.IsWinning twoSigma := fun π _ _ =>
  eveWins_of_no_one twoGame rfl π fun n h => by
    rcases (π n).legal with h' | ⟨h', -⟩ <;> rw [h'] at h <;> exact absurd h (by decide)

/-- At every position of `twoGame` there are at most two landings: the root and `([()], ())`. -/
theorem twoGame_landings_le (u : Pos Unit Unit) : (landings twoSigma u).encard ≤ (2 : ℕ) := by
  have hsub : landings twoSigma u ⊆ {(([] : List Unit), ()), ([()], ())} := by
    rintro y ⟨h, -, -, rfl⟩
    rcases lastLanding_cases h with h0 | ⟨e, -, he, h1⟩
    · left; exact h0
    · right
      rw [h1]
      rcases e.legal with h' | ⟨-, hs⟩
      · rw [h'] at he; exact absurd he (by decide)
      · change (e.src.1 ++ [e.dir], e.tgt) = _
        rw [hs]
        exact Prod.ext (by simp) (Subsingleton.elim _ _)
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_insert_le _ _).trans ?_
  rw [Set.encard_singleton]
  rfl

/-- The edge of label `l ∈ {0, 2}` from the root of `twoArena`. -/
def twoEdge (l : Fin 3) (hl : l = 0 ∨ l = 2) : twoGame.toGame.arena.Edge :=
  ⟨([], ()), l, (), (), hl.elim Or.inl fun h => Or.inr ⟨h, rfl⟩⟩

theorem twoEdge_hist (l : Fin 3) (hl : l = 0 ∨ l = 2) :
    BCMPK3.IsSigmaHistory twoGame.toGame.arena twoSigma [twoEdge l hl] := by
  refine ⟨fun i hi => ?_, fun i hi ho => ?_⟩
  · have hi0 : i = 0 := by simpa using hi
    subst hi0
    rfl
  · exact absurd ho (by simp [twoGame, twoArena, PrioritizedGame.toGame])

/-- At the position `([()], ())` of `twoGame` there are two landings. -/
theorem twoGame_landings_two :
    (2 : ℕ∞) ≤ (landings twoSigma (([()] : List Unit), ())).encard := by
  have h0 : (([] : List Unit), ()) ∈ landings twoSigma ([()], ()) :=
    ⟨[twoEdge 0 (Or.inl rfl)], twoEdge_hist _ _, rfl, by simp [lastLanding, twoEdge]; rfl⟩
  have h2 : (([()] : List Unit), ()) ∈ landings twoSigma ([()], ()) :=
    ⟨[twoEdge 2 (Or.inr rfl)], twoEdge_hist _ _, rfl, by simp [lastLanding, twoEdge]; rfl⟩
  have hsub : {(([] : List Unit), ()), (([()] : List Unit), ())} ⊆
      landings twoSigma (([()] : List Unit), ()) := by
    rintro y (rfl | rfl)
    · exact h0
    · exact h2
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
  rw [Set.encard_pair (by simp)]

/-! ## A model of the hypotheses of `PublicBound` with `P` nonempty -/

/-- One direction, one state, Eve owns every position; the edge from the root has label `2`, every
other edge label `0`. -/
def pubArena : Arena Unit Unit (Fin 3) where
  edge x l _ _ := l = if x.1 = [] then 2 else 0
  owner _ := .eve
  init := ([], ())
  total _ := ⟨_, (), (), rfl⟩

/-- The game of the class on `pubArena`. -/
def pubGame : PrioritizedGame Unit Unit 3 := ⟨pubArena, altW Unit⟩

/-- `pubGame` is 3-public for the set of nodes `{[()]}`. -/
theorem pubGame_threePublic : ThreePublic pubGame {[()]} := by
  rintro - - ⟨⟨w, q⟩, l, d, p, hl⟩ -
  change l = (if w = [] then 2 else 0) at hl
  simp only [Arena.Edge.target, Set.mem_singleton_iff]
  cases w with
  | nil => simp [hl]
  | cons a t => simp [hl]

/-- The memoryless strategy of Eve in `pubGame`. -/
def pubSigma : Strategy pubGame.toGame.arena .eve where
  move h _ := ⟨pubArena.endPos h, _, (), (), rfl⟩
  move_src _ _ := rfl

theorem pubSigma_winning : pubGame.toGame.IsWinning pubSigma := fun π _ _ =>
  eveWins_of_no_one pubGame rfl π fun n h => by
    have hl : (π n).label = if (π n).src.1 = [] then 2 else 0 := (π n).legal
    rw [hl] at h
    split_ifs at h <;> exact absurd h (by decide)

theorem pubGame_wins : pubGame.toGame.Wins .eve := ⟨pubSigma, pubSigma_winning⟩

/-! ## The witness -/

/-- The hypotheses of `Statement` are satisfiable: those of `LandingBound` in `twoGame` with
`c = 2`, those of `PublicBound` in `pubGame` with `P = {[()]}`. -/
theorem statement_witness :
    (∃ (D Q : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Fintype Q) (_ : DecidableEq Q)
        (G : PrioritizedGame D Q 3) (_ : G.W 0 = Set.univ) (_ : G.W 1 = ∅)
        (σ : Strategy G.toGame.arena .eve) (_ : G.toGame.IsWinning σ) (c : ℕ)
        (_ : ∀ u : Pos D Q, (landings σ u).encard ≤ c), True) ∧
      ∃ (D Q : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Fintype Q) (_ : DecidableEq Q)
        (G : PrioritizedGame D Q 3) (_ : G.W 0 = Set.univ) (_ : G.W 1 = ∅) (P : Set (List D))
        (_ : ThreePublic G P) (_ : G.toGame.Wins .eve), True :=
  ⟨⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, twoGame,
      altW_zero Unit, altW_one Unit, twoSigma, twoSigma_winning, 2, twoGame_landings_le, trivial⟩,
    ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, pubGame,
      altW_zero Unit, altW_one Unit, {[()]}, pubGame_threePublic, pubGame_wins, trivial⟩⟩

end BCMPK11
