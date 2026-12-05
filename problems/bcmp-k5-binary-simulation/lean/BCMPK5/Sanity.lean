import BCMPK5.Statement

/-!
# Sanity of `BCMPK5.Statement`

* Degenerate data: there is no arena with `k = 0` priorities, with an empty type of directions or
  with an empty type of states, so `BinarySimulation` quantifies over no game in these cases; no
  player wins with an empty type of memory states.
* The pullback clause of `BinarySimulation` carries the class: if `dec` is continuous and
  `G'.W i = dec ⁻¹' G.W i`, then `G'.W i` is Borel when `G.W i` is, full when `G.W i` is full, and
  empty when `G.W i` is empty.
* The existential of `BinarySimulation` is not met by one fixed game: among binary games with one
  state and one priority, the all-Eve game with `W1 = 2^ω` is won by Eve with one memory state and
  the all-Adam game with `W1 = ∅` is won by Eve with no memory type, so no single game `G'` has
  the memory profile of both.
* `Prop41Binary` at `s = 0` holds: a binary game with one state, three priorities, `W1` full and
  `W2` empty is won by Eve with one memory state, and not with zero.
* The telescope of `Statement` has a model: a game with one priority, one state and the three
  directions `Fin 3`, and any `s`; the subject `Fintype.card M ≤ s` of Proposition 41 has the model
  `s = 1`, `M = Unit`.
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

/-! ## Degenerate data -/

/-- With `k = 0` there is no prioritized game: the initial position has no outgoing edge. -/
theorem isEmpty_prioritizedGame_zero (D Q : Type) : IsEmpty (PrioritizedGame D Q 0) :=
  ⟨fun G => by
    obtain ⟨l, -⟩ := G.arena.total G.arena.init
    exact l.elim0⟩

/-- With no direction there is no arena: an edge moves to a child `v ++ [d]`. -/
theorem isEmpty_arena_of_isEmpty_dir (D Q Λ : Type) [IsEmpty D] : IsEmpty (Arena D Q Λ) :=
  ⟨fun A => by
    obtain ⟨-, d, -⟩ := A.total A.init
    exact isEmptyElim d⟩

/-- With no state there is no arena: there is no initial position. -/
theorem isEmpty_arena_of_isEmpty_states (D Q Λ : Type) [IsEmpty Q] : IsEmpty (Arena D Q Λ) :=
  ⟨fun A => isEmptyElim A.init.2⟩

/-- No player wins with an empty type of memory states: a strategy with memory has `m0`. -/
theorem not_winsWithMemory_of_isEmpty {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) (M : Type)
    [IsEmpty M] : ¬ WinsWithMemory G pl M :=
  fun ⟨S, _⟩ => isEmptyElim S.init

/-! ## The pullback clause carries the class -/

theorem isBorelBranchSet_univ (D : Type) : IsBorelBranchSet (Set.univ : Set (Branch D)) :=
  @MeasurableSet.univ _ (branchBorel D)

theorem isBorelBranchSet_empty (D : Type) : IsBorelBranchSet (∅ : Set (Branch D)) :=
  @MeasurableSet.empty _ (branchBorel D)

/-- The preimage of a Borel set of branches under a continuous map is Borel. -/
theorem isBorelBranchSet_preimage {D E : Type} {f : Branch D → Branch E}
    (hf : @Continuous (Branch D) (Branch E) (branchTopology D) (branchTopology E) f)
    {B : Set (Branch E)} (hB : IsBorelBranchSet B) : IsBorelBranchSet (f ⁻¹' B) := by
  let _ := branchTopology D
  let _ := branchTopology E
  let _ : MeasurableSpace (Branch D) := borel (Branch D)
  let _ : MeasurableSpace (Branch E) := borel (Branch E)
  have : BorelSpace (Branch D) := ⟨rfl⟩
  have : BorelSpace (Branch E) := ⟨rfl⟩
  exact hf.measurable hB

/-- The pullback clause of `BinarySimulation` gives: Borel sets go to Borel sets, a full set to the
full set, the empty set to the empty set. In particular a game with `W1 = D^ω` and `W2 = ∅` is
simulated by one with `W1 = 2^ω` and `W2 = ∅`. -/
theorem pullback_class {D Q : Type} {k : ℕ} (G : PrioritizedGame D Q k)
    (G' : PrioritizedGame Bool Q k) (dec : Branch Bool → Branch D)
    (hdec : @Continuous (Branch Bool) (Branch D) (branchTopology Bool) (branchTopology D) dec)
    (hW : ∀ i : Fin k, G'.W i = dec ⁻¹' G.W i) :
    (G.IsBorel → G'.IsBorel) ∧ (∀ i, G.W i = Set.univ → G'.W i = Set.univ) ∧
      (∀ i, G.W i = ∅ → G'.W i = ∅) := by
  refine ⟨fun hG i => ?_, fun i h => ?_, fun i h => ?_⟩
  · rw [hW i]
    exact isBorelBranchSet_preimage hdec (hG i)
  · rw [hW i, h, Set.preimage_univ]
  · rw [hW i, h, Set.preimage_empty]

/-! ## One-state binary games with every label equal to `0` -/

section Const

variable (k : ℕ) [NeZero k]

/-- One state, every edge to either child with label `0` (priority 1), every position owned by
`pl`, initial position the root. -/
def constArena (pl : Player) : Arena Bool Unit (Fin k) where
  edge _ l _ _ := l = 0
  owner _ := pl
  init := ([], ())
  total _ := ⟨0, false, (), rfl⟩

/-- The play along the leftmost branch. -/
def constPlay (pl : Player) : ℕ → (constArena k pl).Edge :=
  fun n => ⟨(List.replicate n false, ()), 0, false, (), rfl⟩

variable {k}

theorem constPlay_isPlay (pl : Player) : (constArena k pl).IsPlay (constPlay k pl) :=
  ⟨rfl, fun n => by simp [constPlay, Arena.Edge.target, List.replicate_succ']⟩

/-- On every infinite path of `constArena`, the maximal label seen infinitely often is `0`. -/
theorem constArena_isMaxInfOften (pl : Player) (π : ℕ → (constArena k pl).Edge) :
    IsMaxInfOften (fun n => (π n).label) 0 := by
  have hl : ∀ n, (π n).label = 0 := fun n => (π n).legal
  refine ⟨?_, fun b hb => ?_⟩
  · simp [InfOften, hl, Set.infinite_univ]
  · obtain ⟨n, hn⟩ := hb.nonempty
    simp only [Set.mem_ofPred_eq, hl] at hn
    exact hn ▸ le_rfl

/-- In a game on `constArena`, Eve wins an infinite path iff its branch lies in `W 0`. -/
theorem constGame_eveWins_iff (pl : Player) (W : Fin k → Set (Branch Bool))
    (π : ℕ → (constArena k pl).Edge) :
    (⟨constArena k pl, W⟩ : PrioritizedGame Bool Unit k).eveWins π ↔
      (constArena k pl).branch π ∈ W 0 := by
  constructor
  · rintro ⟨i, hi, hb⟩
    have hl : ∀ n, (π n).label = 0 := fun n => (π n).legal
    obtain ⟨n, hn⟩ := hi.1.nonempty
    simp only [Set.mem_ofPred_eq, hl] at hn
    exact hn ▸ hb
  · intro hb
    exact ⟨0, constArena_isMaxInfOften pl π, hb⟩

/-- Eve's memoryless strategy in the all-Eve arena: go to the left child with label `0`. -/
def constEveStrategy (M : Type) (m0 : M) : MemStrategy (constArena k .eve) .eve M where
  init := m0
  update m _ := m
  choose _ v _ := ⟨v, 0, false, (), rfl⟩
  choose_src _ _ _ := rfl

/-- If `W1 = 2^ω`, Eve wins the all-Eve game with any nonempty type of memory states. -/
theorem constEve_wins (W : Fin k → Set (Branch Bool)) (hW : W 0 = Set.univ) (M : Type)
    (m0 : M) :
    WinsWithMemory (⟨constArena k .eve, W⟩ : PrioritizedGame Bool Unit k).toGame .eve M :=
  ⟨constEveStrategy M m0, fun π _ _ => (constGame_eveWins_iff .eve W π).2 (by rw [hW]; trivial)⟩

/-- If `W1 = ∅`, Eve wins the all-Adam game with no type of memory states: the leftmost play is
consistent with every strategy of Eve (she owns no position) and is lost by her. -/
theorem constAdam_not_eve (W : Fin k → Set (Branch Bool)) (hW : W 0 = ∅) (M : Type) :
    ¬ WinsWithMemory (⟨constArena k .adam, W⟩ : PrioritizedGame Bool Unit k).toGame .eve M := by
  rintro ⟨S, hS⟩
  have hwin := hS (constPlay k .adam) (constPlay_isPlay .adam) (fun n ho => by cases ho)
  have hb := (constGame_eveWins_iff .adam W (constPlay k .adam)).1 hwin
  rw [hW] at hb
  exact hb

end Const

/-- The existential of `BinarySimulation` is not met by one fixed game: no binary game with one
state and one priority has, for both players and every memory type, the memory profile of every
binary game with one state and one priority. -/
theorem no_uniform_simulation :
    ¬ ∃ G' : PrioritizedGame Bool Unit 1, ∀ G : PrioritizedGame Bool Unit 1,
      ∀ (pl : Player) (M : Type), WinsWithMemory G.toGame pl M ↔ WinsWithMemory G'.toGame pl M := by
  rintro ⟨G', h⟩
  have hE := (h ⟨constArena 1 .eve, fun _ => Set.univ⟩ .eve Unit).1
    (constEve_wins (fun _ => Set.univ) rfl Unit ())
  exact constAdam_not_eve (fun _ => ∅) rfl Unit
    ((h ⟨constArena 1 .adam, fun _ => ∅⟩ .eve Unit).2 hE)

/-! ## `Prop41Binary` at `s = 0` -/

/-- The sets `W1 = 2^ω`, `W2 = ∅`, `W3 = 2^ω`. -/
def zeroW : Fin 3 → Set (Branch Bool) := fun i => if i = 1 then ∅ else Set.univ

/-- The instance `s = 0` of `Prop41Binary` holds. -/
theorem prop41Binary_zero :
    ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
      Fintype.card Q = 2 * 0 + 1 ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅ ∧
      WinsWithMemory G.toGame .eve (Fin (0 + 1)) ∧
      ∀ (M : Type) [Fintype M], Fintype.card M ≤ 0 → ¬ WinsWithMemory G.toGame .eve M := by
  refine ⟨Unit, inferInstance, ⟨constArena 3 .eve, zeroW⟩, rfl, fun i => ?_, by simp [zeroW],
    by simp [zeroW], constEve_wins zeroW (by simp [zeroW]) _ 0, fun M _ hM ⟨S, _⟩ => ?_⟩
  · change IsBorelBranchSet (if i = 1 then ∅ else Set.univ)
    split_ifs
    · exact isBorelBranchSet_empty Bool
    · exact isBorelBranchSet_univ Bool
  · have := Fintype.card_pos_iff.mpr ⟨S.init⟩
    omega

/-! ## A model of the telescope -/

/-- A game with three directions, one state and one priority: every edge allowed, Eve owns every
position. -/
def fin3Game : PrioritizedGame (Fin 3) Unit 1 where
  arena :=
    { edge := fun _ _ _ _ => True
      owner := fun _ => .eve
      init := ([], ())
      total := fun _ => ⟨0, 0, (), trivial⟩ }
  W := fun _ => Set.univ

/-- Satisfiability of the telescope of `Statement`: `BinarySimulation` quantifies over a nonempty
family (`D = Fin 3`, `Q = Unit`, `k = 1`, `fin3Game`), and `Prop41Binary` over `s : ℕ`. -/
theorem statement_witness :
    (∃ (D Q : Type) (_ : Fintype D) (k : ℕ) (_ : PrioritizedGame D Q k), True) ∧
      ∃ _ : ℕ, True :=
  ⟨⟨Fin 3, Unit, inferInstance, 1, fin3Game, trivial⟩, ⟨1, trivial⟩⟩

/-- The subject `Fintype.card M ≤ s` of Proposition 41 has a model for every `s ≥ 1`
(`M = Unit`); for `s = 0` it forces `M` empty. -/
theorem prop41_subject_witness (s : ℕ) (hs : 0 < s) :
    ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ s :=
  ⟨Unit, inferInstance, by simp only [Fintype.card_unit]; omega⟩

end BCMPK5
