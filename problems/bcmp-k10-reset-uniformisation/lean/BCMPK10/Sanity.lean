import BCMPK10.Statement

/-!
# Sanity of `BCMPK10.Statement`

* `resetAt` changes only the update, and only at edges of top priority (`resetAt_update_top`,
  `resetAt_update_of_ne`).
* One priority (`k = 0`): every edge has the top priority, so after a nonempty history the memory
  of `resetAt S μ` is `μ` of the end position (`resetAt_memory_one`). This is the shape of
  Proposition 23 of arXiv:2611.10136v1 ("In every prioritized Borel game with one priority, the
  winner has a memoryless strategy", p. 16), cited from there and not claimed here.
* A model of every hypothesis, for each player: the chain game on `Unit^*` with one state and one
  priority, every edge present, every position owned by `pl`, and every play won by `pl`; the
  memoryless strategy wins it (`loopMem_winning`), and a play consistent with it exists
  (`loopPlay_isPlay`, `loopPlay_consistent`, and `loopPlay_consistent_reset` for `resetAt`).
  `statement_witness` is the satisfiability formula of `Statement`.
* The existential is not met by every map: in the game `twoGame` on `Bool^*` (one state, one
  priority, all positions owned by Eve, Eve wins iff the second direction is `true`) the strategy
  `twoMem` (memory `Bool`, always play the direction stored, store `true`) wins (`twoMem_winning`),
  and the map `μ = fun _ => false` makes `resetAt twoMem μ` lose (`resetAt_not_winning`).

* Facts named in the docstrings of the game module: for a sequence in a finite type some value
  occurs infinitely often, and in a finite linear order the maximal such value exists and is unique
  (`BCMP.exists_infOften`, `BCMP.exists_unique_isMaxInfOften`); along a play edge `n` starts where
  the history of length `n` ends (`BCMP.Arena.IsPlay.src_eq_endPos`).

The fixed instances are regression guards for the definitions, not evidence for the theorem.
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

namespace BCMPK10

open BCMP

section General

variable {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type}

theorem resetAt_update_top (S : MemStrategy A pl M) (μ : Pos D Q → M) (m : M) (e : A.Edge)
    (he : e.label = Fin.last k) : (resetAt S μ).update m e = μ e.target := by
  simp [resetAt, he]

theorem resetAt_update_of_ne (S : MemStrategy A pl M) (μ : Pos D Q → M) (m : M) (e : A.Edge)
    (he : e.label ≠ Fin.last k) : (resetAt S μ).update m e = S.update m e := by
  simp [resetAt, he]

theorem resetAt_init (S : MemStrategy A pl M) (μ : Pos D Q → M) :
    (resetAt S μ).init = S.init := rfl

end General

/-! ## One priority -/

/-- With one priority (`k = 0`), after a nonempty history the memory of `resetAt S μ` is `μ` of the
end position. -/
theorem resetAt_memory_one {D Q : Type} {A : Arena D Q (Fin 1)} {pl : Player} {M : Type}
    (S : MemStrategy A pl M) (μ : Pos D Q → M) (h : List A.Edge) (hne : h ≠ []) :
    (resetAt S μ).memory h = μ (A.endPos h) := by
  induction h using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton h' e _ =>
  have hl : e.label = Fin.last 0 := Subsingleton.elim _ _
  simp only [MemStrategy.memory, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [resetAt_update_top S μ _ e hl]
  simp [Arena.endPos]

/-! ## A model of the hypotheses -/

section Loop

/-- The arena on the chain `Unit^*` with one state and one priority: every edge is present and
every position is owned by `pl`. -/
def loopArena (pl : Player) : Arena Unit Unit (Fin 1) where
  edge _ _ _ _ := True
  owner _ := pl
  init := ([], ())
  total _ := ⟨0, (), (), trivial⟩

/-- The chain game in which `pl` wins every play: `W 0` is every branch when `pl` is Eve and no
branch when `pl` is Adam. -/
def loopGame (pl : Player) : PrioritizedGame Unit Unit 1 :=
  ⟨loopArena pl, fun _ => {_x | pl = .eve}⟩

/-- The memoryless strategy of `pl` in the chain game. -/
def loopMem (pl : Player) : MemStrategy (loopGame pl).arena pl Unit where
  init := ()
  update _ _ := ()
  choose _ v _ := ⟨v, 0, (), (), trivial⟩
  choose_src _ _ _ := rfl

theorem infOften_const {α : Type} (a : α) : InfOften (fun _ : ℕ => a) a := by
  simp [InfOften, Set.infinite_univ]

theorem isMaxInfOften_fin_one (f : ℕ → Fin 1) : IsMaxInfOften f 0 := by
  have hf : f = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  subst hf
  exact ⟨infOften_const 0, fun b _ => le_of_eq (Subsingleton.elim _ _)⟩

theorem loopGame_wonBy (pl : Player) (π : ℕ → (loopGame pl).arena.Edge) :
    (loopGame pl).toGame.WonBy pl π := by
  cases pl
  · rintro ⟨i, -, hb⟩
    exact absurd hb (by simp [loopGame])
  · exact ⟨0, isMaxInfOften_fin_one _, rfl⟩

theorem loopMem_winning (pl : Player) :
    (loopGame pl).toGame.IsWinning (loopMem pl).toStrategy :=
  fun π _ _ => loopGame_wonBy pl π

/-- The play of the chain game: edge `n` leaves the node of length `n`. -/
def loopPlay (pl : Player) : ℕ → (loopGame pl).arena.Edge :=
  fun n => ⟨(List.replicate n (), ()), 0, (), (), trivial⟩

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
  change (⟨(List.replicate n (), ()), 0, (), (), trivial⟩ : (loopGame pl).arena.Edge) =
    ⟨(loopGame pl).arena.endPos ((loopGame pl).arena.hist (loopPlay pl) n), 0, (), (), trivial⟩
  rw [loop_endPos_hist]

/-- The same play is consistent with `resetAt (loopMem pl) μ` for every `μ`: the model of the
hypotheses inside the conclusion of `Statement`. -/
theorem loopPlay_consistent_reset (pl : Player) (μ : Pos Unit Unit → Unit) :
    (resetAt (loopMem pl) μ).toStrategy.Consistent (loopPlay pl) := by
  intro n ho
  change (⟨(List.replicate n (), ()), 0, (), (), trivial⟩ : (loopGame pl).arena.Edge) =
    ⟨(loopGame pl).arena.endPos ((loopGame pl).arena.hist (loopPlay pl) n), 0, (), (), trivial⟩
  rw [loop_endPos_hist]

/-- Satisfiability formula of `Statement`: finite types, a number of priorities, a game, a player,
a memory type and a strategy with memory that wins the game. -/
theorem statement_witness :
    ∃ (D Q : Type) (_ : Finite D) (_ : Finite Q) (k : ℕ) (G : PrioritizedGame D Q (k + 1))
      (pl : Player) (M : Type) (S : MemStrategy G.arena pl M)
      (_ : G.toGame.IsWinning S.toStrategy), True :=
  ⟨Unit, Unit, inferInstance, inferInstance, 0, loopGame .eve, .eve, Unit, loopMem .eve,
    loopMem_winning .eve, trivial⟩

end Loop

/-! ## Not every map `μ` works -/

section Two

/-- The arena on `Bool^*` with one state and one priority: every edge is present and every
position is owned by Eve. -/
def twoArena : Arena Bool Unit (Fin 1) where
  edge _ _ _ _ := True
  owner _ := .eve
  init := ([], ())
  total _ := ⟨0, true, (), trivial⟩

/-- Eve wins iff the second direction of the branch is `true`. -/
def twoGame : PrioritizedGame Bool Unit 1 := ⟨twoArena, fun _ => {x | x 1 = true}⟩

/-- Memory `Bool`: play the direction stored; store `true` after every edge. -/
def twoMem : MemStrategy twoGame.arena .eve Bool where
  init := true
  update _ _ := true
  choose m v _ := ⟨v, 0, m, (), trivial⟩
  choose_src _ _ _ := rfl

/-- When the initial node is the root, the branch of a play is its sequence of directions. -/
theorem branch_eq_dir {D Q Λ : Type} (A : Arena D Q Λ) (h0 : A.init.1 = []) (π : ℕ → A.Edge)
    (n : ℕ) : A.branch π n = (π n).dir := by
  simp [Arena.branch, h0]

theorem twoMem_memory (h : List twoGame.arena.Edge) : twoMem.memory h = true := by
  unfold MemStrategy.memory
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h e _ => simp [twoMem]

/-- `twoMem` wins `twoGame`: it always plays the direction `true`. -/
theorem twoMem_winning : twoGame.toGame.IsWinning twoMem.toStrategy := by
  intro π _ hc
  refine ⟨0, isMaxInfOften_fin_one _, ?_⟩
  change twoGame.toGame.arena.branch π 1 = true
  rw [branch_eq_dir _ rfl, hc 1 rfl]
  exact twoMem_memory _

/-- The directions of the losing play: `true` at step `0`, then `false`. -/
def twoDir (n : ℕ) : Bool := decide (n = 0)

/-- The node of length `n` on the losing play. -/
def twoNode (n : ℕ) : List Bool := (List.range n).map twoDir

/-- The losing play of `resetAt twoMem (fun _ => false)`. -/
def twoPlay : ℕ → twoGame.arena.Edge := fun n => ⟨(twoNode n, ()), 0, twoDir n, (), trivial⟩

theorem twoPlay_isPlay : twoGame.arena.IsPlay twoPlay := by
  refine ⟨rfl, fun n => ?_⟩
  change (twoNode (n + 1), ()) = (twoNode n ++ [twoDir n], ())
  simp [twoNode, List.range_succ]

theorem two_endPos_hist (n : ℕ) :
    twoGame.arena.endPos (twoGame.arena.hist twoPlay n) = (twoNode n, ()) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [Arena.hist, Arena.endPos, List.range_succ, twoPlay, Arena.Edge.target, twoNode]

theorem twoPlay_consistent :
    (resetAt twoMem (fun _ => false)).toStrategy.Consistent twoPlay := by
  intro n ho
  change twoPlay n = twoMem.choose ((resetAt twoMem (fun _ => false)).memory
    (twoGame.arena.hist twoPlay n)) (twoGame.arena.endPos (twoGame.arena.hist twoPlay n)) ho
  rw [two_endPos_hist]
  cases n with
  | zero => rfl
  | succ n =>
    rw [resetAt_memory_one _ _ _ (by simp [Arena.hist, List.range_succ])]
    rfl

/-- **Not every map works.** `twoMem` wins `twoGame`, and `resetAt twoMem (fun _ => false)` does
not: the play `twoPlay` is consistent with it and Eve loses it. -/
theorem resetAt_not_winning :
    twoGame.toGame.IsWinning twoMem.toStrategy ∧
      ¬ twoGame.toGame.IsWinning (resetAt twoMem (fun _ => false)).toStrategy := by
  refine ⟨twoMem_winning, fun hw => ?_⟩
  obtain ⟨i, -, hb⟩ := hw twoPlay twoPlay_isPlay twoPlay_consistent
  have h2 : twoGame.toGame.arena.branch twoPlay 1 = false := rfl
  exact absurd (h2.symm.trans hb) (by decide)

end Two

end BCMPK10
