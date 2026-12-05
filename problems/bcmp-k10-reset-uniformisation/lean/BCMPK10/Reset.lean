import BCMPK10.LexLimit
import BCMPK10.Konig

/-!
# The reset map and the proof of the theorem

Fix a strategy with memory `S` of the player `pl` on an arena with labels `Fin (k + 1)`; the top
label is `Fin.last k`.

* `topProf h`: the profile of the top label.
* `Htop S y`: the σ-histories of `S` that end at `y` and whose last edge has the top label. It is
  finite (`Htop_finite`).
* `rhoLand S y`: an element of `Htop S y` with lexicographically greatest `topProf`, chosen by
  `Classical.epsilon`; it is one when `Htop S y` is nonempty (`rhoLand_spec`). The reset map is
  `muLand S y := S.memory (rhoLand S y)`.

Along a play `π` consistent with `resetAt S (muLand S)` the list `repAt S π n` is defined by
recursion: empty at `0`; after a top edge it is `rhoLand S` of its target; after another edge it is
extended by that edge.

* `repAt_inv`: `repAt S π n` is a σ-history of `S` with the end position of the first `n` edges
  of `π`, and the memory of `S` after it is the memory of `resetAt S (muLand S)` after those
  edges.
* `topProf_le_succ`, `topProf_lt_succ`: its top profile does not decrease, and increases strictly
  at every top edge of `π`.
* `exists_play_of_finite_top`: if `π` has finitely many top edges, Kőnig's lemma gives a play of
  `S` with the branch of `π` and the labels of `π` from some step on.
* `exists_play_of_infinite_top`: if `π` has infinitely many top edges, the top profiles converge
  to a limit with infinitely many `true`, and Kőnig's lemma gives a play of `S` with the branch of
  `π` that has infinitely many top edges.
* `reset_wins`: in both cases the winner of `π` is the winner of that play of `S`, since the
  winner of a play of a prioritized game is a function of its branch and of its maximal label seen
  infinitely often (`wonBy_congr`, `isMaxInfOften_top`).
-/

set_option autoImplicit false

namespace BCMPK10

open BCMP

/-! ## Values seen infinitely often -/

section Limits

variable {α : Type}

theorem infOften_iff_forall_exists (f : ℕ → α) (a : α) :
    InfOften f a ↔ ∀ N, ∃ n ≥ N, f n = a := by
  rw [InfOften, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]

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

/-- Sequences that agree from some step on see the same values infinitely often. -/
theorem infOften_congr {f g : ℕ → α} (N : ℕ) (h : ∀ n ≥ N, f n = g n) (a : α) :
    InfOften f a ↔ InfOften g a := by
  rw [infOften_iff_forall_exists, infOften_iff_forall_exists]
  constructor
  · intro hf M
    obtain ⟨n, hn, hfn⟩ := hf (max M N)
    exact ⟨n, le_of_max_le_left hn, (h n (le_of_max_le_right hn)).symm.trans hfn⟩
  · intro hg M
    obtain ⟨n, hn, hgn⟩ := hg (max M N)
    exact ⟨n, le_of_max_le_left hn, (h n (le_of_max_le_right hn)).trans hgn⟩

theorem isMaxInfOften_congr [LinearOrder α] {f g : ℕ → α} (N : ℕ) (h : ∀ n ≥ N, f n = g n)
    (a : α) : IsMaxInfOften f a ↔ IsMaxInfOften g a := by
  unfold IsMaxInfOften
  simp only [infOften_congr N h]

/-- If the top label occurs infinitely often, it is the maximal label occurring infinitely
often. -/
theorem isMaxInfOften_top {k : ℕ} {f : ℕ → Fin (k + 1)} (h : InfOften f (Fin.last k)) :
    IsMaxInfOften f (Fin.last k) :=
  isMaxInfOften_of_eventually_le 0 (fun _ _ => Fin.le_last _) h

end Limits

/-! ## The winner depends on the branch and the maximal label seen infinitely often -/

section Winner

variable {D Q : Type} {K : ℕ}

/-- Two plays with the same branch and the same maximal label seen infinitely often have the same
winner. -/
theorem wonBy_congr (G : PrioritizedGame D Q K) (pl : Player) {ρ π : ℕ → G.toGame.arena.Edge}
    (hb : G.toGame.arena.branch ρ = G.toGame.arena.branch π)
    (hm : ∀ i, IsMaxInfOften (fun n => (ρ n).label) i ↔ IsMaxInfOften (fun n => (π n).label) i) :
    G.toGame.WonBy pl ρ ↔ G.toGame.WonBy pl π := by
  have he : G.eveWins ρ ↔ G.eveWins π := by
    unfold PrioritizedGame.eveWins
    refine exists_congr fun i => and_congr (hm i) ?_
    change G.arena.branch ρ = G.arena.branch π at hb
    rw [hb]
  cases pl
  · exact not_congr he
  · exact he

end Winner

/-! ## The reset map -/

section Land

variable {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type}

/-- The profile of the top label `Fin.last k`. -/
abbrev topProf (h : List A.Edge) : ℕ → Bool := prof (Fin.last k) h

/-- The σ-histories of `S` that end at `y` and whose last edge has the top label. -/
def Htop (S : MemStrategy A pl M) (y : Pos D Q) : Set (List A.Edge) :=
  {h | IsSigmaHistory A S.toStrategy h ∧ A.endPos h = y ∧
    ∃ e, h.getLast? = some e ∧ e.label = Fin.last k}

/-- `h` is an element of `s` with lexicographically greatest top profile. -/
def IsLexGreatest (s : Set (List A.Edge)) (h : List A.Edge) : Prop :=
  h ∈ s ∧ ∀ h' ∈ s, toLex (topProf h') ≤ toLex (topProf h)

/-- A σ-history of `S` with lexicographically greatest top profile among those that end at `y`
with a top edge; an arbitrary list when there is none. -/
noncomputable def rhoLand (S : MemStrategy A pl M) (y : Pos D Q) : List A.Edge :=
  Classical.epsilon (IsLexGreatest (Htop S y))

/-- The reset map: the memory of `S` after `rhoLand S y`. -/
noncomputable def muLand (S : MemStrategy A pl M) (y : Pos D Q) : M := S.memory (rhoLand S y)

theorem Htop_finite [Finite D] [Finite Q] (S : MemStrategy A pl M) (y : Pos D Q) :
    (Htop S y).Finite :=
  (histories_endPos_finite A y).subset fun _ hh => ⟨hh.1.1, hh.2.1⟩

theorem rhoLand_spec [Finite D] [Finite Q] (S : MemStrategy A pl M) (y : Pos D Q)
    (hne : (Htop S y).Nonempty) : IsLexGreatest (Htop S y) (rhoLand S y) := by
  obtain ⟨h, hmem, hmax⟩ :=
    Set.exists_max_image _ (fun h => toLex (topProf h)) (Htop_finite S y) hne
  exact Classical.epsilon_spec (p := IsLexGreatest (Htop S y)) ⟨h, hmem, hmax⟩

end Land

/-! ## Along a play of the reset strategy -/

section Along

variable {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type}

theorem choose_congr (S : MemStrategy A pl M) {m m' : M} {v v' : Pos D Q} (hm : m = m')
    (hv : v = v') (p : A.owner v = pl) (p' : A.owner v' = pl) :
    S.choose m v p = S.choose m' v' p' := by
  subst hm; subst hv; rfl

/-- The σ-history of `S` that stands for the first `n` edges of `π`: empty at `0`; after a top
edge `rhoLand S` of its target; after another edge, the previous one extended by that edge. -/
noncomputable def repAt (S : MemStrategy A pl M) (π : ℕ → A.Edge) : ℕ → List A.Edge
  | 0 => []
  | n + 1 => if (π n).label = Fin.last k then rhoLand S (π n).target else repAt S π n ++ [π n]

theorem repAt_succ_top (S : MemStrategy A pl M) (π : ℕ → A.Edge) (n : ℕ)
    (hl : (π n).label = Fin.last k) : repAt S π (n + 1) = rhoLand S (π n).target := by
  simp [repAt, hl]

theorem repAt_succ_of_ne (S : MemStrategy A pl M) (π : ℕ → A.Edge) (n : ℕ)
    (hl : (π n).label ≠ Fin.last k) : repAt S π (n + 1) = repAt S π n ++ [π n] := by
  simp [repAt, hl]

variable [Finite D] [Finite Q] (S : MemStrategy A pl M) {π : ℕ → A.Edge} (hπ : A.IsPlay π)
  (hc : (resetAt S (muLand S)).toStrategy.Consistent π)
include hπ hc

omit [Finite D] [Finite Q] in
/-- One step of the invariant: if `r` is a σ-history of `S` with the end position of the first `n`
edges of `π` and the memory of the reset strategy after them, then `r` extended by edge `n` of `π`
is a σ-history of `S`. -/
theorem snoc_isSigmaHistory (n : ℕ) (r : List A.Edge) (hs : IsSigmaHistory A S.toStrategy r)
    (he : A.endPos r = A.endPos (A.hist π n))
    (hm : S.memory r = (resetAt S (muLand S)).memory (A.hist π n)) :
    IsSigmaHistory A S.toStrategy (r ++ [π n]) := by
  refine isSigmaHistory_snoc A S.toStrategy r (π n) hs ((src_eq_endPos A hπ n).trans he.symm) ?_
  intro ho
  have ho' : A.owner (A.endPos (A.hist π n)) = pl := he ▸ ho
  exact (hc n ho').trans (choose_congr S hm.symm he.symm _ _)

/-- **The invariant.** `repAt S π n` is a σ-history of `S`, it ends where the first `n` edges of
`π` end, and the memory of `S` after it is the memory of `resetAt S (muLand S)` after those
edges. -/
theorem repAt_inv (n : ℕ) :
    IsSigmaHistory A S.toStrategy (repAt S π n) ∧
      A.endPos (repAt S π n) = A.endPos (A.hist π n) ∧
      S.memory (repAt S π n) = (resetAt S (muLand S)).memory (A.hist π n) := by
  induction n with
  | zero => exact ⟨isSigmaHistory_nil A _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hs, he, hm⟩ := ih
    have hs' := snoc_isSigmaHistory S hπ hc n _ hs he hm
    have hmem : (resetAt S (muLand S)).memory (A.hist π (n + 1)) =
        (resetAt S (muLand S)).update ((resetAt S (muLand S)).memory (A.hist π n)) (π n) := by
      simp [MemStrategy.memory, hist_succ, List.foldl_append]
    have hend : A.endPos (repAt S π n ++ [π n]) = (π n).target := by simp [Arena.endPos]
    rw [hmem, endPos_hist_succ]
    by_cases hl : (π n).label = Fin.last k
    · have hne : (Htop S (π n).target).Nonempty :=
        ⟨repAt S π n ++ [π n], hs', hend, π n, by simp, hl⟩
      have hg := rhoLand_spec S _ hne
      rw [repAt_succ_top S π n hl]
      refine ⟨hg.1.1, hg.1.2.1, ?_⟩
      simp [resetAt, hl, muLand]
    · rw [repAt_succ_of_ne S π n hl]
      refine ⟨hs', hend, ?_⟩
      rw [show S.memory (repAt S π n ++ [π n]) = S.update (S.memory (repAt S π n)) (π n) by
        simp [MemStrategy.memory, List.foldl_append], hm]
      simp [resetAt, hl]

/-- `repAt S π n` has the directions of the first `n` edges of `π`. -/
theorem repAt_map_dir (n : ℕ) :
    (repAt S π n).map Arena.Edge.dir = (A.hist π n).map Arena.Edge.dir :=
  map_dir_eq_of_endPos A (repAt_inv S hπ hc n).1.1 (hist_isHistory A hπ n)
    (repAt_inv S hπ hc n).2.1

theorem repAt_length (n : ℕ) : (repAt S π n).length = n := by
  have := congrArg List.length (repAt_map_dir S hπ hc n)
  simpa [hist_length] using this

theorem repAt_dir (n i : ℕ) (hi : i < (repAt S π n).length) :
    ((repAt S π n)[i]'hi).dir = (π i).dir := by
  have h := List.getElem_of_eq (repAt_map_dir S hπ hc n) (i := i) (by simpa using hi)
  simpa [Arena.hist] using h

/-- `repAt S π n` extended by edge `n` of `π` is a σ-history of `S`. -/
theorem repAt_snoc_isSigmaHistory (n : ℕ) :
    IsSigmaHistory A S.toStrategy (repAt S π n ++ [π n]) := by
  obtain ⟨hs, he, hm⟩ := repAt_inv S hπ hc n
  exact snoc_isSigmaHistory S hπ hc n _ hs he hm

/-- At a top edge `π n`, `repAt S π n` extended by `π n` lies in `Htop S (π n).target`. -/
theorem repAt_snoc_mem_Htop (n : ℕ) (hl : (π n).label = Fin.last k) :
    repAt S π n ++ [π n] ∈ Htop S (π n).target :=
  ⟨repAt_snoc_isSigmaHistory S hπ hc n, by simp [Arena.endPos], π n, by simp, hl⟩

/-- **The top profile increases strictly at a top edge.** At a top edge `π n` the list
`repAt S π n` extended by `π n` lies in `Htop S (π n).target`; its top profile exceeds that of
`repAt S π n`, and `rhoLand S (π n).target` is greatest there. -/
theorem topProf_lt_succ (n : ℕ) (hl : (π n).label = Fin.last k) :
    toLex (topProf (repAt S π n)) < toLex (topProf (repAt S π (n + 1))) := by
  have hg := rhoLand_spec S _ ⟨_, repAt_snoc_mem_Htop S hπ hc n hl⟩
  rw [repAt_succ_top S π n hl]
  exact (prof_lt_snoc _ _ _ hl).trans_le (hg.2 _ (repAt_snoc_mem_Htop S hπ hc n hl))

/-- The top profile does not decrease. -/
theorem topProf_le_succ (n : ℕ) :
    toLex (topProf (repAt S π n)) ≤ toLex (topProf (repAt S π (n + 1))) := by
  by_cases hl : (π n).label = Fin.last k
  · exact (topProf_lt_succ S hπ hc n hl).le
  · rw [repAt_succ_of_ne S π n hl]
    exact prof_le_snoc _ _ _

/-- With no top edge from `N` on, `repAt S π n` agrees with `π` at the indices from `N` to `n`. -/
theorem repAt_get_of_ge (N : ℕ) (hN : ∀ n ≥ N, (π n).label ≠ Fin.last k) :
    ∀ n ≥ N, ∀ i, N ≤ i → i < n → (repAt S π n)[i]? = some (π i) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro i h1 h2; omega
  | succ n hn ih =>
    intro i hNi hin
    rw [repAt_succ_of_ne S π n (hN n hn)]
    rcases Nat.lt_or_ge i n with h | h
    · rw [List.getElem?_append_left (by rw [repAt_length S hπ hc]; exact h)]
      exact ih i hNi h
    · have e : i = n := by omega
      subst e
      simp [repAt_length S hπ hc]

/-- **Finitely many top edges.** Kőnig's lemma gives a play of `S` with the directions of `π` and,
from some step on, its labels. -/
theorem exists_play_of_finite_top (htop : ¬ InfOften (fun n => (π n).label) (Fin.last k)) :
    ∃ (N : ℕ) (ρ : ℕ → A.Edge), A.IsPlay ρ ∧ S.toStrategy.Consistent ρ ∧
      ∀ n, (ρ n).dir = (π n).dir ∧ (N ≤ n → (ρ n).label = (π n).label) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, (π n).label ≠ Fin.last k := by
    by_contra hcon
    refine htop ((infOften_iff_forall_exists _ _).2 fun N => ?_)
    by_contra hno
    exact hcon ⟨N, fun n hn hl => hno ⟨n, hn, hl⟩⟩
  obtain ⟨ρ, hρ, hρc, hρl⟩ := konig_play S.toStrategy (fun i => (π i).dir)
    (fun i l => N ≤ i → l = (π i).label) fun L => by
      refine ⟨(repAt S π (max L N)).take L,
        isSigmaHistory_take A _ (repAt_inv S hπ hc _).1 L,
        by simp [repAt_length S hπ hc], fun i hi => ?_⟩
      have hiL : i < L := by simp at hi; omega
      have him : i < (repAt S π (max L N)).length := by rw [repAt_length S hπ hc]; omega
      rw [List.getElem_take]
      refine ⟨repAt_dir S hπ hc _ i him, fun hNi => ?_⟩
      obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.1
        (repAt_get_of_ge S hπ hc N hN (max L N) (le_max_right _ _) i hNi (by omega))
      exact congrArg Arena.Edge.label he
  exact ⟨N, ρ, hρ, hρc, hρl⟩

/-- **Infinitely many top edges.** The top profiles converge to a limit with infinitely many
`true`, and Kőnig's lemma gives a play of `S` with the directions of `π` and infinitely many top
edges. -/
theorem exists_play_of_infinite_top (htop : InfOften (fun n => (π n).label) (Fin.last k)) :
    ∃ ρ : ℕ → A.Edge, A.IsPlay ρ ∧ S.toStrategy.Consistent ρ ∧
      (∀ n, (ρ n).dir = (π n).dir) ∧ InfOften (fun n => (ρ n).label) (Fin.last k) := by
  let f : ℕ → ℕ → Bool := fun n => topProf (repAt S π n)
  have hmono : Monotone fun n => toLex (f n) :=
    monotone_nat_of_le_succ (topProf_le_succ S hπ hc)
  obtain ⟨α, hconv, hdom⟩ := lex_limit f hmono
  have hαinf : {j | α j = true}.Infinite :=
    infinite_true_of_frequently_lt f α hconv hdom fun N => by
      obtain ⟨n, hn, hl⟩ := (infOften_iff_forall_exists _ _).1 htop N
      exact ⟨n, hn, topProf_lt_succ S hπ hc n hl⟩
  obtain ⟨ρ, hρ, hρc, hρl⟩ := konig_play S.toStrategy (fun i => (π i).dir)
    (fun i l => decide (l = Fin.last k) = α i) fun L => by
      obtain ⟨N, hN⟩ := hconv L
      refine ⟨(repAt S π (max L N)).take L,
        isSigmaHistory_take A _ (repAt_inv S hπ hc _).1 L,
        by simp [repAt_length S hπ hc], fun i hi => ?_⟩
      have hiL : i < L := by simp at hi; omega
      have him : i < (repAt S π (max L N)).length := by rw [repAt_length S hπ hc]; omega
      rw [List.getElem_take]
      refine ⟨repAt_dir S hπ hc _ i him, ?_⟩
      change decide (((repAt S π (max L N))[i]'him).label = Fin.last k) = α i
      rw [← prof_of_lt (Fin.last k) _ i him]
      exact hN _ (le_max_right _ _) i hiL
  refine ⟨ρ, hρ, hρc, fun n => (hρl n).1, ?_⟩
  unfold InfOften
  convert hαinf using 1
  ext n
  simp only [Set.mem_ofPred_eq, ← (hρl n).2, decide_eq_true_iff]

/-- **The reset strategy wins.** For any winning condition that depends only on the branch and the
maximal label seen infinitely often, if every play of `S` satisfies it, so does every play of
`resetAt S (muLand S)`. -/
theorem reset_wins (win : (ℕ → A.Edge) → Prop)
    (hcongr : ∀ ρ π : ℕ → A.Edge, A.branch ρ = A.branch π →
      (∀ i, IsMaxInfOften (fun n => (ρ n).label) i ↔ IsMaxInfOften (fun n => (π n).label) i) →
      (win ρ ↔ win π))
    (hS : ∀ ρ, A.IsPlay ρ → S.toStrategy.Consistent ρ → win ρ) : win π := by
  by_cases htop : InfOften (fun n => (π n).label) (Fin.last k)
  · obtain ⟨ρ, hρ, hρc, hρd, hρtop⟩ := exists_play_of_infinite_top S hπ hc htop
    refine (hcongr ρ π (branch_congr hρd) fun i => ⟨fun h => ?_, fun h => ?_⟩).1 (hS ρ hρ hρc)
    · rw [IsMaxInfOften.unique h (isMaxInfOften_top hρtop)]; exact isMaxInfOften_top htop
    · rw [IsMaxInfOften.unique h (isMaxInfOften_top htop)]; exact isMaxInfOften_top hρtop
  · obtain ⟨N, ρ, hρ, hρc, hρl⟩ := exists_play_of_finite_top S hπ hc htop
    exact (hcongr ρ π (branch_congr fun n => (hρl n).1)
      fun i => isMaxInfOften_congr N (fun n hn => (hρl n).2 hn) i).1 (hS ρ hρ hρc)

end Along

end BCMPK10
