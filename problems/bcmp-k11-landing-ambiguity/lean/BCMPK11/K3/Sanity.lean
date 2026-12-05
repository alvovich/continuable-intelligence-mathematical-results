import BCMPK11.K3.Statement

/-!
# Sanity of `BCMPK3.Statement`

* `LexLt` unfolded: the first differing bit is `false` on the left and `true` on the right.
* The choice of `σ_T` never reads the arbitrary value of `Classical.epsilon`: with no greatest
  σ-history at `(v, m)` (in particular with `H_σ(v, m) = ∅`) it is the fixed edge `fallbackEdge`;
  with one, it is `σ` applied to a greatest σ-history.
* Degenerate memory: there is no transducer over an empty `M`; at `c = 0` both sides of Theorem R
  are false for every game, so Theorem R holds at `c = 0`.
* The hypotheses of `Statement` have a model: a game of the class with one state and one direction,
  every edge of label `0` (priority 1), with a winning strategy, a transducer and a play consistent
  with `σ_T` (`statement_witness`).
-/

set_option autoImplicit false

namespace BCMPK3

open BCMP

/-! ## The lexicographic order -/

theorem lexLt_iff (f g : ℕ → Bool) :
    LexLt f g ↔ ∃ i, (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true := by
  change (∃ i, (∀ j, j < i → f j = g j) ∧ f i < g i) ↔ _
  refine exists_congr fun i => and_congr Iff.rfl ?_
  cases f i <;> cases g i <;> decide

/-! ## The choice of `σ_T` does not depend on the value of `Classical.epsilon` -/

section Choice

variable {D Q : Type} {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
  (T : Transducer A M) (m : M) (v : Pos D Q) (hv : A.owner v = .eve)

/-- Without a greatest σ-history at `(v, m)`, `σ_T` plays the fixed edge `fallbackEdge A v`. -/
theorem sigmaTChoose_of_not_greatest (h : ¬ IsGreatestKey (Hset A σ T v m) (rep σ T v m)) :
    sigmaTChoose σ T m v hv = fallbackEdge A v := by
  unfold sigmaTChoose
  rw [dif_neg h]

/-- Where no σ-history reaches `(v, m)`, `σ_T` plays the fixed edge `fallbackEdge A v`. -/
theorem sigmaTChoose_of_Hset_empty (h : Hset A σ T v m = ∅) :
    sigmaTChoose σ T m v hv = fallbackEdge A v := by
  refine sigmaTChoose_of_not_greatest σ T m v hv fun hr => ?_
  have h1 := hr.1
  rw [h] at h1
  exact absurd h1 (Set.notMem_empty _)

/-- If a greatest σ-history at `(v, m)` exists, `rep` is one. -/
theorem rep_isGreatestKey (hex : ∃ h, IsGreatestKey (Hset A σ T v m) h) :
    IsGreatestKey (Hset A σ T v m) (rep σ T v m) :=
  Classical.epsilon_spec hex

/-- If a greatest σ-history at `(v, m)` exists, `σ_T` plays `σ` on a greatest σ-history. -/
theorem sigmaTChoose_of_greatest (hex : ∃ h, IsGreatestKey (Hset A σ T v m) h) :
    ∃ (h : List A.Edge) (hg : IsGreatestKey (Hset A σ T v m) h),
      sigmaTChoose σ T m v hv = σ.move h (by rw [hg.1.2.1]; exact hv) := by
  refine ⟨rep σ T v m, rep_isGreatestKey σ T m v hex, ?_⟩
  unfold sigmaTChoose
  rw [dif_pos (rep_isGreatestKey σ T m v hex)]

end Choice

/-! ## Degenerate memory -/

/-- There is no transducer over an empty memory type: it needs `m0`. -/
theorem transducer_isEmpty {D Q Λ : Type} (A : Arena D Q Λ) (M : Type) [IsEmpty M] :
    IsEmpty (Transducer A M) :=
  ⟨fun T => isEmptyElim T.m0⟩

/-- Theorem R holds at `c = 0` for every game with three priorities: both sides are false, the
left because a memory set contains `m0`, the right because a transducer contains `m0`. -/
theorem theoremR_zero {D Q : Type} (G : PrioritizedGame D Q 3) :
    WinsWithMemoryBound G.toGame .eve 0 ↔
      ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
        ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ 0 ∧
          ∃ T : Transducer G.toGame.arena M,
            ∀ π : ℕ → G.toGame.arena.Edge, G.toGame.arena.IsPlay π →
              (sigmaT σ T).toStrategy.Consistent π → ¬ IsPhantomDrift σ T π := by
  constructor
  · rintro ⟨M, _, hM, S, -⟩
    have := Fintype.card_pos_iff.mpr ⟨S.init⟩
    omega
  · rintro ⟨-, -, M, _, hM, T, -⟩
    have := Fintype.card_pos_iff.mpr ⟨T.m0⟩
    omega

/-! ## Plays and histories

The next three lemmas restate `Arena.hist_succ`, `Arena.endPos_hist_succ` and
`Arena.IsPlay.src_eq_endPos` of `BCMPK11.K3.Plays`. -/

section Plays

variable {D Q Λ : Type} (A : Arena D Q Λ)

theorem hist_succ (π : ℕ → A.Edge) (n : ℕ) : A.hist π (n + 1) = A.hist π n ++ [π n] := by
  simp [Arena.hist, List.range_succ]

theorem endPos_hist_succ (π : ℕ → A.Edge) (n : ℕ) :
    A.endPos (A.hist π (n + 1)) = (π n).target := by
  simp [Arena.endPos, hist_succ]

/-- Along a play, edge `n` starts where the history of length `n` ends. -/
theorem src_eq_endPos {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src = A.endPos (A.hist π n)
  | 0 => by simpa [Arena.endPos, Arena.hist] using hπ.1
  | n + 1 => by rw [hπ.2 n, endPos_hist_succ]

end Plays

/-! ## A model of the hypotheses -/

/-- One state, one direction, every edge has label `0` (priority 1), Eve owns every position. -/
def oneArena : Arena Unit Unit (Fin 3) where
  edge _ l _ _ := l = 0
  owner _ := .eve
  init := ([], ())
  total _ := ⟨0, (), (), rfl⟩

/-- The game of the class `G_alt` on `oneArena`: `W1 = 2^ω`, `W2 = ∅`, `W3 = 2^ω`. -/
def oneGame : PrioritizedGame Unit Unit 3 :=
  ⟨oneArena, fun i => if i = 1 then ∅ else Set.univ⟩

theorem oneGame_W0 : oneGame.W 0 = Set.univ := by simp [oneGame]

theorem oneGame_W1 : oneGame.W 1 = ∅ := by simp [oneGame]

/-- In `oneArena` an edge is determined by its source. -/
theorem oneArena_edge_eq (e e' : oneArena.Edge) (h : e.src = e'.src) : e = e' := by
  obtain ⟨s, l, d, p, hl⟩ := e
  obtain ⟨s', l', d', p', hl'⟩ := e'
  have hl0 : l = 0 := hl
  have hl0' : l' = 0 := hl'
  simp only at h
  subst h hl0 hl0'
  rfl

/-- Eve wins every infinite path of `oneGame`: the only label is `0`, and `W1 = 2^ω`. -/
theorem oneGame_eveWins (π : ℕ → oneArena.Edge) : oneGame.eveWins π := by
  have hl : ∀ n, (π n).label = 0 := fun n => (π n).legal
  refine ⟨0, ⟨?_, fun b hb => ?_⟩, ?_⟩
  · simp [InfOften, hl, Set.infinite_univ]
  · obtain ⟨n, hn⟩ := hb.nonempty
    simp only [Set.mem_ofPred_eq, hl] at hn
    exact hn ▸ le_rfl
  · rw [oneGame_W0]; trivial

/-- The memoryless strategy of Eve in `oneGame`. -/
def oneSigma : Strategy oneGame.toGame.arena .eve where
  move h _ := ⟨oneArena.endPos h, 0, (), (), rfl⟩
  move_src _ _ := rfl

theorem oneSigma_winning : oneGame.toGame.IsWinning oneSigma :=
  fun π _ _ => oneGame_eveWins π

/-- The transducer with one state. -/
def oneT : Transducer oneGame.toGame.arena Unit := ⟨(), fun _ _ => ()⟩

/-- The play along the unique branch. -/
def onePlay : ℕ → oneGame.toGame.arena.Edge :=
  fun n => ⟨(List.replicate n (), ()), 0, (), (), rfl⟩

theorem onePlay_isPlay : oneGame.toGame.arena.IsPlay onePlay :=
  ⟨rfl, fun n => by simp [onePlay, Arena.Edge.target, List.replicate_succ']⟩

theorem onePlay_consistent : (sigmaT oneSigma oneT).toStrategy.Consistent onePlay := fun n ho =>
  oneArena_edge_eq _ _ (by
    rw [src_eq_endPos _ onePlay_isPlay n, MemStrategy.toStrategy,
      (sigmaT oneSigma oneT).choose_src])

theorem onePlay_not_drift : ¬ IsPhantomDrift oneSigma oneT onePlay := by
  rintro ⟨h1, -, -⟩
  have : {n | (fun n => (onePlay n).label) n = 1} = ∅ := by
    ext n
    simp [onePlay]
  exact h1 (by rw [this]; exact Set.finite_empty)

/-- The hypotheses of `Statement` are satisfiable: every hypothesis of Lemma Y.1 and of Theorem R
holds in `oneGame`. -/
theorem statement_witness :
    (∃ (D Q : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Fintype Q) (_ : DecidableEq Q)
        (G : PrioritizedGame D Q 3) (_ : G.W 0 = Set.univ) (_ : G.W 1 = ∅)
        (σ : Strategy G.toGame.arena .eve) (_ : G.toGame.IsWinning σ) (M : Type)
        (T : Transducer G.toGame.arena M) (π : ℕ → G.toGame.arena.Edge)
        (_ : G.toGame.arena.IsPlay π) (_ : (sigmaT σ T).toStrategy.Consistent π)
        (_ : ¬ IsPhantomDrift σ T π), True) ∧
      ∃ (D Q : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Fintype Q) (_ : DecidableEq Q)
        (G : PrioritizedGame D Q 3) (_ : G.W 0 = Set.univ) (_ : G.W 1 = ∅) (_ : ℕ), True :=
  ⟨⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, oneGame, oneGame_W0,
      oneGame_W1, oneSigma, oneSigma_winning, Unit, oneT, onePlay, onePlay_isPlay,
      onePlay_consistent, onePlay_not_drift, trivial⟩,
    ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, oneGame, oneGame_W0,
      oneGame_W1, 0, trivial⟩⟩

end BCMPK3
