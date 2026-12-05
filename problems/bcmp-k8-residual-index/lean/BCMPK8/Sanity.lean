import BCMPK8.Statement

/-!
# Sanity of `BCMPK8.Statement`

* The residual reads the move of `σ` at the end of the history:
  `residual σ h [] = some (σ.move h _)` at a position of `pl` (`residual_nil`).
* Residuals of a strategy with memory: after `h`, the residual of `S.toStrategy` is a function of
  the pair `(endPos h, memory h)` (`residual_toStrategy`); hence at every position the residual
  index of `S.toStrategy` is at most `|M|` (`residualIndex_toStrategy_le`). For a memoryless
  strategy the residual does not depend on the history (`residual_eq_of_subsingleton`).
* Residuals at one position are equal iff they agree on every path from it that ends at a position
  of `pl` (`residual_eq_iff`); a position reached by no σ-history has residual index `0`
  (`residualIndex_eq_zero`).
* `k = 0`: both sides of the theorem are false for every game (`statement_zero`), so the
  equivalence holds at `k = 0` (`statement_zero_iff`).
* For the shared game module: the maximal value seen infinitely often exists and is unique
  (`BCMP.exists_infOften`, `BCMP.exists_unique_isMaxInfOften`), and along a play edge `n` starts
  where the history of length `n` ends (`BCMP.Arena.IsPlay.src_eq_endPos`).
* A model of every hypothesis: the game on the chain `Unit^*` with one state, one label, every edge
  present, all positions owned by `pl`, and every play won by `pl`. Both sides hold at `k = 1`
  (`loop_one`), and a play consistent with the memoryless strategy exists (`loopPlay_isPlay`,
  `loopPlay_consistent`). No finiteness assumption is involved.
-/

set_option autoImplicit false

namespace BCMP

/-! ## Facts named in the game module -/

theorem exists_infOften {α : Type} [Finite α] (f : ℕ → α) : ∃ a, InfOften f a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  exact ⟨a, Set.infinite_coe_iff.mp ha⟩

/-- For a sequence in a finite linear order, the maximal value seen infinitely often exists and is
unique. For `f : ℕ → Fin k` this forces `k ≥ 1`. -/
theorem exists_unique_isMaxInfOften {α : Type} [Finite α] [LinearOrder α] (f : ℕ → α) :
    ∃! a, IsMaxInfOften f a := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨a, ha⟩ := exists_infOften f
  have hne : (Finset.univ.filter fun b => InfOften f b).Nonempty := ⟨a, by simpa using ha⟩
  refine ⟨(Finset.univ.filter fun b => InfOften f b).max' hne, ⟨?_, fun b hb => ?_⟩,
    fun c hc => ?_⟩
  · simpa using Finset.max'_mem _ hne
  · exact Finset.le_max' _ b (by simpa using hb)
  · refine le_antisymm (Finset.le_max' _ c (by simpa using hc.1)) (hc.2 _ ?_)
    simpa using Finset.max'_mem _ hne

section Plays

variable {D Q Λ : Type} (A : Arena D Q Λ)

theorem Arena.hist_succ (π : ℕ → A.Edge) (n : ℕ) : A.hist π (n + 1) = A.hist π n ++ [π n] := by
  simp [Arena.hist, List.range_succ]

theorem Arena.endPos_hist_succ (π : ℕ → A.Edge) (n : ℕ) :
    A.endPos (A.hist π (n + 1)) = (π n).target := by
  simp [Arena.endPos, Arena.hist_succ]

/-- Along a play, edge `n` starts where the history of length `n` ends. -/
theorem Arena.IsPlay.src_eq_endPos {A : Arena D Q Λ} {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src = A.endPos (A.hist π n)
  | 0 => by simpa [Arena.endPos, Arena.hist] using hπ.1
  | n + 1 => by rw [hπ.2 n, A.endPos_hist_succ]

end Plays

end BCMP

namespace BCMPK8

open BCMP

section General

variable {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player}

/-- The move of a strategy depends on the list only. -/
theorem move_congr (σ : Strategy A pl) {h h' : List A.Edge} (e : h = h')
    (ho : A.owner (A.endPos h) = pl) (ho' : A.owner (A.endPos h') = pl) :
    σ.move h ho = σ.move h' ho' := by
  subst e; rfl

/-- The empty list is a σ-history; it ends at the initial position. -/
theorem isSigmaHistory_nil (σ : Strategy A pl) : IsSigmaHistory A σ [] :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- At a position of `pl`, the residual on the empty continuation is the move of `σ`. -/
theorem residual_nil (σ : Strategy A pl) (h : List A.Edge) (ho : A.owner (A.endPos h) = pl) :
    residual σ h [] = some (σ.move h ho) := by
  have hc : IsPathFrom A (A.endPos h) [] ∧ A.owner (endFrom A (A.endPos h) []) = pl :=
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ho⟩
  simp only [residual]
  rw [dif_pos hc]
  exact congrArg some (move_congr σ (List.append_nil h) _ _)

/-- Two residuals at one position are equal iff they agree on every path from that position that
ends at a position of `pl`. -/
theorem residual_eq_iff (σ : Strategy A pl) {h h' : List A.Edge} (hv : A.endPos h = A.endPos h') :
    residual σ h = residual σ h' ↔
      ∀ (g : List A.Edge) (_ : IsPathFrom A (A.endPos h) g)
        (ho : A.owner (endFrom A (A.endPos h) g) = pl),
        σ.move (h ++ g) (by rw [endPos_append]; exact ho) =
          σ.move (h' ++ g) (by rw [endPos_append, ← hv]; exact ho) := by
  constructor
  · intro he g hp ho
    have hc : IsPathFrom A (A.endPos h) g ∧ A.owner (endFrom A (A.endPos h) g) = pl := ⟨hp, ho⟩
    have hc' : IsPathFrom A (A.endPos h') g ∧ A.owner (endFrom A (A.endPos h') g) = pl := by
      rw [← hv]; exact hc
    have := congrFun he g
    simp only [residual] at this
    rw [dif_pos hc, dif_pos hc'] at this
    exact Option.some.inj this
  · intro H
    funext g
    simp only [residual]
    by_cases hc : IsPathFrom A (A.endPos h) g ∧ A.owner (endFrom A (A.endPos h) g) = pl
    · have hc' : IsPathFrom A (A.endPos h') g ∧ A.owner (endFrom A (A.endPos h') g) = pl := by
        rw [← hv]; exact hc
      rw [dif_pos hc, dif_pos hc']
      exact congrArg some (H g hc.1 hc.2)
    · have hc' : ¬ (IsPathFrom A (A.endPos h') g ∧ A.owner (endFrom A (A.endPos h') g) = pl) := by
        rw [← hv]; exact hc
      rw [dif_neg hc, dif_neg hc']

/-- A position reached by no σ-history has residual index `0`. -/
theorem residualIndex_eq_zero (σ : Strategy A pl) {v : Pos D Q}
    (hv : ¬ ∃ h : List A.Edge, IsSigmaHistory A σ h ∧ A.endPos h = v) :
    residualIndex σ v = 0 := by
  unfold residualIndex
  rw [Set.encard_eq_zero]
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, hs, he, -⟩
  exact hv ⟨h, hs, he⟩

variable {M : Type}

/-- The choice of a strategy with memory depends on the memory state and the position only. -/
theorem choose_congr (S : MemStrategy A pl M) {m m' : M} {v v' : Pos D Q} (hm : m = m')
    (hv : v = v') (p : A.owner v = pl) (p' : A.owner v' = pl) :
    S.choose m v p = S.choose m' v' p' := by
  subst hm; subst hv; rfl

/-- The residual of a strategy with memory from the position `v` with memory state `m`. -/
noncomputable def memResidual (S : MemStrategy A pl M) (v : Pos D Q) (m : M) :
    List A.Edge → Option A.Edge := by
  classical
  exact fun g =>
    if hg : IsPathFrom A v g ∧ A.owner (endFrom A v g) = pl then
      some (S.choose (g.foldl S.update m) (endFrom A v g) hg.2)
    else none

/-- The residual of `S.toStrategy` after `h` is determined by `(endPos h, memory h)`. -/
theorem residual_toStrategy (S : MemStrategy A pl M) (h : List A.Edge) :
    residual S.toStrategy h = memResidual S (A.endPos h) (S.memory h) := by
  funext g
  simp only [residual, memResidual]
  split_ifs with hg
  · exact congrArg some (choose_congr S (List.foldl_append ..) (endPos_append A h g) _ _)
  · rfl

/-- The residuals of `S.toStrategy` at `v` lie in the range of `memResidual S v`. -/
theorem residuals_toStrategy_subset (S : MemStrategy A pl M) (v : Pos D Q) :
    residuals S.toStrategy v ⊆ Set.range (memResidual S v) := by
  rintro r ⟨h, -, hv, rfl⟩
  exact ⟨S.memory h, by rw [residual_toStrategy, hv]⟩

/-- The residual index of a strategy with memory `M` is at most `|M|` at every position. -/
theorem residualIndex_toStrategy_le [Fintype M] (S : MemStrategy A pl M) (v : Pos D Q) :
    residualIndex S.toStrategy v ≤ Fintype.card M := by
  calc residualIndex S.toStrategy v ≤ (Set.range (memResidual S v)).encard :=
        Set.encard_le_encard (residuals_toStrategy_subset S v)
    _ = (memResidual S v '' Set.univ).encard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set M).encard := Set.encard_image_le _ _
    _ = Fintype.card M := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

/-- A memoryless strategy (`M` with at most one element): two histories with the same end position
have the same residual. -/
theorem residual_eq_of_subsingleton [Subsingleton M] (S : MemStrategy A pl M)
    {h h' : List A.Edge} (hv : A.endPos h = A.endPos h') :
    residual S.toStrategy h = residual S.toStrategy h' := by
  rw [residual_toStrategy, residual_toStrategy, hv, Subsingleton.elim (S.memory h) (S.memory h')]

/-- The initial position has residual index at least `1`: the empty history is a σ-history. -/
theorem residualIndex_init_pos (σ : Strategy A pl) : 0 < residualIndex σ A.init := by
  unfold residualIndex
  rw [Set.encard_pos]
  exact ⟨residual σ [], [], isSigmaHistory_nil σ, rfl, rfl⟩

end General

/-! ## `k = 0` -/

section Zero

variable {D Q Λ : Type}

/-- No player wins with at most `0` memory states: a memory set contains `m0`. -/
theorem not_winsWithMemoryBound_zero (G : Game D Q Λ) (pl : Player) :
    ¬ WinsWithMemoryBound G pl 0 := by
  rintro ⟨M, _, hc, S, -⟩
  have : IsEmpty M := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hc)
  exact isEmptyElim S.init

/-- At `k = 0` both sides of the theorem are false, for every game and every player. -/
theorem statement_zero (G : Game D Q Λ) (pl : Player) :
    ¬ WinsWithMemoryBound G pl 0 ∧
      ¬ ∃ σ : Strategy G.arena pl, G.IsWinning σ ∧
          ∀ v : Pos D Q, residualIndex σ v ≤ ((0 : ℕ) : ℕ∞) := by
  refine ⟨not_winsWithMemoryBound_zero G pl, ?_⟩
  rintro ⟨σ, -, hσ⟩
  have h := lt_of_lt_of_le (residualIndex_init_pos σ) (hσ G.arena.init)
  simp at h

/-- The theorem holds at `k = 0`. -/
theorem statement_zero_iff (G : Game D Q Λ) (pl : Player) :
    WinsWithMemoryBound G pl 0 ↔
      ∃ σ : Strategy G.arena pl, G.IsWinning σ ∧
        ∀ v : Pos D Q, residualIndex σ v ≤ ((0 : ℕ) : ℕ∞) :=
  ⟨fun h => absurd h (statement_zero G pl).1, fun h => absurd h (statement_zero G pl).2⟩

end Zero

/-! ## A model: the chain game -/

section Loop

/-- The arena on the chain `Unit^*` with one state and one label: every edge is present and every
position is owned by `pl`. -/
def loopArena (pl : Player) : Arena Unit Unit Unit where
  edge _ _ _ _ := True
  owner _ := pl
  init := ([], ())
  total _ := ⟨(), (), (), trivial⟩

/-- The chain game in which `pl` wins every play. -/
def loopGame (pl : Player) : Game Unit Unit Unit := ⟨loopArena pl, fun _ => pl = .eve⟩

/-- The memoryless strategy of `pl` in the chain game. -/
def loopMem (pl : Player) : MemStrategy (loopGame pl).arena pl Unit where
  init := ()
  update _ _ := ()
  choose _ v _ := ⟨v, (), (), (), trivial⟩
  choose_src _ _ _ := rfl

theorem loopGame_wonBy (pl : Player) (π : ℕ → (loopGame pl).arena.Edge) :
    (loopGame pl).WonBy pl π := by
  cases pl
  · exact fun h => by cases h
  · exact rfl

theorem loopMem_winning (pl : Player) : (loopGame pl).IsWinning (loopMem pl).toStrategy :=
  fun π _ _ => loopGame_wonBy pl π

/-- Both sides of the theorem hold for the chain game at `k = 1`. -/
theorem loop_one (pl : Player) :
    WinsWithMemoryBound (loopGame pl) pl 1 ∧
      ∃ σ : Strategy (loopGame pl).arena pl, (loopGame pl).IsWinning σ ∧
        ∀ v : Pos Unit Unit, residualIndex σ v ≤ ((1 : ℕ) : ℕ∞) :=
  ⟨⟨Unit, inferInstance, le_of_eq Fintype.card_unit, loopMem pl, loopMem_winning pl⟩,
    ⟨_, loopMem_winning pl, fun v => (residualIndex_toStrategy_le (loopMem pl) v).trans
      (by simp)⟩⟩

/-- The play of the chain game: edge `n` leaves the node of length `n`. -/
def loopPlay (pl : Player) : ℕ → (loopGame pl).arena.Edge :=
  fun n => ⟨(List.replicate n (), ()), (), (), (), trivial⟩

theorem loopPlay_isPlay (pl : Player) : (loopGame pl).arena.IsPlay (loopPlay pl) := by
  refine ⟨rfl, fun n => ?_⟩
  change (List.replicate (n + 1) (), ()) = (List.replicate n () ++ [()], ())
  rw [List.replicate_succ']

theorem loop_endPos_hist (pl : Player) (n : ℕ) :
    (loopGame pl).arena.endPos ((loopGame pl).arena.hist (loopPlay pl) n) =
      (List.replicate n (), ()) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [Arena.hist, Arena.endPos, List.range_succ, loopPlay, Arena.Edge.target,
      List.replicate_succ']

theorem loopPlay_consistent (pl : Player) :
    (loopMem pl).toStrategy.Consistent (loopPlay pl) := by
  intro n ho
  change (⟨(List.replicate n (), ()), (), (), (), trivial⟩ : (loopGame pl).arena.Edge) =
    ⟨(loopGame pl).arena.endPos ((loopGame pl).arena.hist (loopPlay pl) n), (), (), (), trivial⟩
  rw [loop_endPos_hist]

/-- Satisfiability formula of `Statement` (its outer quantifiers): a game, a player and a bound
exist. The hypotheses inside the two sides have the model `loop_one`, `loopPlay_isPlay`,
`loopPlay_consistent`. -/
theorem statement_witness :
    ∃ (D Q Λ : Type) (_ : Game D Q Λ) (_ : Player) (_ : ℕ), True :=
  ⟨Unit, Unit, Unit, loopGame .eve, .eve, 1, trivial⟩

end Loop

end BCMPK8
