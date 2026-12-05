import BCMPK11.Games

/-!
# Plays, strategy profiles and limit maxima

Reusable infrastructure for the games of `Games.lean`, stated for an arbitrary arena and game.

* P1. Along a play, edge `n` starts at the end of the history of length `n`, the node visited at
  step `n` has length `|w0| + n`, and the memory of a strategy with memory follows the recursion
  `m_{n+1} = δ(m_n, π n)`. A play consistent with a strategy with memory takes the edge
  `σ(m_n, v_n)`.
* P2. A strategy profile (one strategy per player) produces a unique infinite play, which is a
  play from the initial position and is consistent with the strategy of each player. A winning
  strategy therefore wins the play of every profile in which it is used.
* P3. Eventual maxima: the maximal value occurring infinitely often exists for a finite linear
  order, and is identified by an eventual upper bound that occurs infinitely often.

The lemmas `Arena.hist_succ`, `Arena.endPos_hist_succ`, `Arena.IsPlay.src_eq_endPos`,
`MemStrategy.memory_hist_succ`, `MemStrategy.memory_hist_zero`, `exists_infOften` and
`exists_unique_isMaxInfOften` are restated from an earlier development of the same authors on the
games of `Games.lean`.
-/

set_option autoImplicit false

namespace BCMP

open Filter

/-! ## P3. Values occurring infinitely often -/

section Limits

variable {α : Type}

theorem infOften_iff_forall_exists (f : ℕ → α) (a : α) :
    InfOften f a ↔ ∀ N, ∃ n ≥ N, f n = a := by
  rw [InfOften, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]

theorem not_infOften_iff (f : ℕ → α) (a : α) :
    ¬ InfOften f a ↔ ∃ N, ∀ n ≥ N, f n ≠ a := by
  rw [infOften_iff_forall_exists]
  push Not
  rfl

/-- A value that never occurs from some step on does not occur infinitely often. -/
theorem not_infOften_of_eventually_ne {f : ℕ → α} {a : α} (N : ℕ) (h : ∀ n ≥ N, f n ≠ a) :
    ¬ InfOften f a :=
  (not_infOften_iff f a).mpr ⟨N, h⟩

theorem exists_infOften [Finite α] (f : ℕ → α) : ∃ a, InfOften f a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  exact ⟨a, Set.infinite_coe_iff.mp ha⟩

/-- For a sequence in a finite linear order, the maximal value seen infinitely often exists and is
unique. -/
theorem exists_unique_isMaxInfOften [Finite α] [LinearOrder α] (f : ℕ → α) :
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

theorem IsMaxInfOften.unique [LinearOrder α] {f : ℕ → α} {a b : α} (ha : IsMaxInfOften f a)
    (hb : IsMaxInfOften f b) : a = b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

/-- If from some step on every value is at most `a`, and `a` occurs infinitely often, then `a` is
the maximal value occurring infinitely often. -/
theorem isMaxInfOften_of_eventually_le [LinearOrder α] {f : ℕ → α} {a : α} (N : ℕ)
    (hle : ∀ n ≥ N, f n ≤ a) (ha : InfOften f a) : IsMaxInfOften f a := by
  refine ⟨ha, fun b hb => ?_⟩
  obtain ⟨n, hn, hfn⟩ := (infOften_iff_forall_exists f b).mp hb N
  exact hfn ▸ hle n hn

/-- The top value, if it occurs infinitely often, is the maximal value occurring infinitely
often. -/
theorem isMaxInfOften_top [LinearOrder α] [OrderTop α] {f : ℕ → α} (h : InfOften f ⊤) :
    IsMaxInfOften f ⊤ :=
  isMaxInfOften_of_eventually_le 0 (fun _ _ => le_top) h

/-- A predicate holding at arbitrarily late steps has, after every step `n`, a first step `k > n`
at which it holds. -/
theorem exists_next {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) (n : ℕ) :
    ∃ k, n < k ∧ P k ∧ ∀ j, n < j → j < k → ¬ P j := by
  classical
  have hex : ∃ k, n < k ∧ P k := by
    obtain ⟨k, hk, hPk⟩ := h (n + 1)
    exact ⟨k, hk, hPk⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hnj hjk hPj => ?_⟩
  exact Nat.find_min hex hjk ⟨hnj, hPj⟩

end Limits

/-! ## P1. Plays, histories and memory -/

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

/-- Along a play, the node visited at step `n` has length `|w0| + n`. -/
theorem Arena.IsPlay.src_length {A : Arena D Q Λ} {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src.1.length = A.init.1.length + n
  | 0 => by rw [hπ.1, Nat.add_zero]
  | n + 1 => by
    rw [hπ.2 n, Arena.Edge.target, List.length_append, hπ.src_length n, List.length_singleton,
      Nat.add_assoc]

/-- The branch of a play after the initial node is the sequence of directions. -/
theorem Arena.branch_add (π : ℕ → A.Edge) (n : ℕ) :
    A.branch π (A.init.1.length + n) = (π n).dir := by
  simp [Arena.branch]

/-- When the initial node is the root, the branch is the sequence of directions. -/
theorem Arena.branch_of_init_nil {π : ℕ → A.Edge} (h : A.init.1 = []) (n : ℕ) :
    A.branch π n = (π n).dir := by
  simpa [h] using A.branch_add π n

/-- The memory along a play: `m_{n+1} = δ(m_n, π n)`. -/
theorem MemStrategy.memory_hist_succ {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (π : ℕ → A.Edge) (n : ℕ) :
    S.memory (A.hist π (n + 1)) = S.update (S.memory (A.hist π n)) (π n) := by
  simp [MemStrategy.memory, Arena.hist_succ]

theorem MemStrategy.memory_hist_zero {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (π : ℕ → A.Edge) : S.memory (A.hist π 0) = S.init := rfl

/-- The memory is unchanged across the steps `a ≤ j < b` when each of these edges leaves every
memory state fixed. -/
theorem MemStrategy.memory_hist_eq_of_fix {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (π : ℕ → A.Edge) (a b : ℕ) (hab : a ≤ b)
    (hfix : ∀ j, a ≤ j → j < b → ∀ m, S.update m (π j) = m) :
    S.memory (A.hist π b) = S.memory (A.hist π a) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [S.memory_hist_succ, ih (fun j h1 h2 => hfix j h1 (Nat.lt_succ_of_lt h2))]
    exact hfix b hab (Nat.lt_succ_self b) _

/-- The choice of a strategy with memory depends on the position only through its value. -/
theorem MemStrategy.choose_congr {pl : Player} {M : Type} (S : MemStrategy A pl M) (m : M)
    {v v' : Pos D Q} (h : v = v') (hv : A.owner v = pl) (hv' : A.owner v' = pl) :
    S.choose m v hv = S.choose m v' hv' := by
  subst h
  rfl

/-- A play consistent with a strategy with memory takes, at every step from a position of the
player, the edge `σ(m_n, v_n)` for the memory `m_n` after the history and the position `v_n`. -/
theorem MemStrategy.eq_choose_of_consistent {pl : Player} {M : Type} {S : MemStrategy A pl M}
    {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : S.toStrategy.Consistent π) (n : ℕ)
    (ho : A.owner (π n).src = pl) :
    π n = S.choose (S.memory (A.hist π n)) (π n).src ho := by
  have he := hπ.src_eq_endPos n
  have hm := hc n (he ▸ ho)
  conv_lhs => rw [hm]
  exact S.choose_congr A _ he.symm _ _

end Plays

/-! ## P2. Strategy profiles and their plays -/

section Profiles

variable {D Q Λ : Type} {A : Arena D Q Λ}

/-- A strategy profile: one strategy for each player. -/
abbrev Profile (A : Arena D Q Λ) : Type := (pl : Player) → Strategy A pl

/-- The profile made of a strategy of Eve and a strategy of Adam. -/
def Strategy.profile (σE : Strategy A .eve) (σA : Strategy A .adam) : Profile A
  | .eve => σE
  | .adam => σA

namespace Profile

/-- The edge chosen after a finite path by the owner of its end position. -/
def move (σ : Profile A) (h : List A.Edge) : A.Edge := (σ (A.owner (A.endPos h))).move h rfl

theorem move_src (σ : Profile A) (h : List A.Edge) : (σ.move h).src = A.endPos h :=
  (σ (A.owner (A.endPos h))).move_src h rfl

theorem move_eq (σ : Profile A) (h : List A.Edge) (pl : Player)
    (ho : A.owner (A.endPos h) = pl) : σ.move h = (σ pl).move h ho := by
  subst ho
  rfl

/-- The histories produced by the profile. -/
def histories (σ : Profile A) : ℕ → List A.Edge
  | 0 => []
  | n + 1 => σ.histories n ++ [σ.move (σ.histories n)]

/-- The play of the profile: at every step the owner of the current position moves. -/
def play (σ : Profile A) : ℕ → A.Edge := fun n => σ.move (σ.histories n)

theorem hist_play (σ : Profile A) : ∀ n, A.hist σ.play n = σ.histories n
  | 0 => rfl
  | n + 1 => by rw [A.hist_succ, hist_play σ n]; rfl

/-- The play of a profile is an infinite path from the initial position. -/
theorem isPlay (σ : Profile A) : A.IsPlay σ.play := by
  refine ⟨σ.move_src [], fun n => ?_⟩
  change (σ.move (σ.histories n ++ [σ.play n])).src = _
  rw [σ.move_src, ← hist_play, ← A.hist_succ, A.endPos_hist_succ]

/-- The play of a profile is consistent with the strategy of each player. -/
theorem consistent (σ : Profile A) (pl : Player) : (σ pl).Consistent σ.play := by
  intro n ho
  calc σ.play n = σ.move (A.hist σ.play n) := by rw [hist_play]; rfl
    _ = (σ pl).move (A.hist σ.play n) ho := σ.move_eq _ pl ho

end Profile

/-- A winning strategy wins the play of every profile in which it is used. -/
theorem Game.IsWinning.wonBy_play {G : Game D Q Λ} {pl : Player} {σ : Profile G.arena}
    (hσ : G.IsWinning (σ pl)) : G.WonBy pl σ.play :=
  hσ _ σ.isPlay (σ.consistent pl)

end Profiles

end BCMP
