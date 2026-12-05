import BCMPK10.Main

/-!
# Consequences of the theorem

* The witness: `resetAt S (muLand S)` wins whenever `S` wins (`muLand_wins`); at every top edge of
  a play of it the set `Htop S` of the target is nonempty (`Htop_nonempty_of_top`), so the value of
  `muLand S` at a position reached by no such history is never read (`reset_memory_eq_of_agree`,
  `consistent_of_agree`).
* The last top edge of a list of edges and the part after it (`topSplit`, `landing`, `suf`), with
  their characterisation (`topSplit_none`, `topSplit_some`, `topSplit_append_cons`).
* The memory of `resetAt S μ` after `h` is `μ` of the landing run by the update of `S` along the
  suffix, and the memory of `S` after `h` when `h` has no top edge (`reset_memory_some`,
  `reset_memory_none`); so after `h` the strategy `resetAt S μ` plays on every continuation as a
  function of the landing and the suffix (`reset_move_congr`).
* Memory that is a function of the landing after every top edge (`ResetsAtTop`): a player who
  wins with memory `M`, or with at most `c` memory states, wins with such a strategy, with the same
  `M` or with at most `c` states (`exists_resetsAtTop`, `winsWithMemoryBound_resetsAtTop`); on the
  class `G_alt(n)` (`InGalt`) for Eve (`galt_resetsAtTop`, `galt_resetsAtTop_bound`).
* The question of a computable memory bound on `G_alt(n)` (`QuestionO1`, stated and not asserted)
  and its form with such strategies (`questionO1_iff_resetsAtTop`).
-/

set_option autoImplicit false

namespace BCMPK10

open BCMP

/-! ## The witness -/

/-- The reset map `muLand S` is a witness of `Statement`. -/
theorem muLand_wins {D Q : Type} [Finite D] [Finite Q] {k : ℕ} (G : PrioritizedGame D Q (k + 1))
    {pl : Player} {M : Type} (S : MemStrategy G.arena pl M)
    (hS : G.toGame.IsWinning S.toStrategy) :
    G.toGame.IsWinning (resetAt S (muLand S)).toStrategy := fun _ hπ hc =>
  reset_wins S hπ hc (G.toGame.WonBy pl) (fun _ _ hb hm => wonBy_congr G pl hb hm) hS

/-- At every top edge of a play of `resetAt S (muLand S)` some σ-history of `S` ends at the target
with a top edge. -/
theorem Htop_nonempty_of_top {D Q : Type} [Finite D] [Finite Q] {k : ℕ}
    {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type} (S : MemStrategy A pl M)
    {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : (resetAt S (muLand S)).toStrategy.Consistent π)
    (n : ℕ) (hl : (π n).label = Fin.last k) : (Htop S (π n).target).Nonempty :=
  ⟨_, repAt_snoc_mem_Htop S hπ hc n hl⟩

/-- **The values of `muLand S` off the nonempty sets are never read.** If `μ` agrees with
`muLand S` at every position `y` with `Htop S y` nonempty, then along every play consistent with
`resetAt S (muLand S)` the memories of `resetAt S μ` and of `resetAt S (muLand S)` agree after
every prefix. -/
theorem reset_memory_eq_of_agree {D Q : Type} [Finite D] [Finite Q] {k : ℕ}
    {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (μ : Pos D Q → M) (hμ : ∀ y, (Htop S y).Nonempty → μ y = muLand S y)
    {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : (resetAt S (muLand S)).toStrategy.Consistent π) :
    ∀ n, (resetAt S μ).memory (A.hist π n) = (resetAt S (muLand S)).memory (A.hist π n)
  | 0 => rfl
  | n + 1 => by
    have ih := reset_memory_eq_of_agree S μ hμ hπ hc n
    simp only [MemStrategy.memory, hist_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih]
    by_cases hl : (π n).label = Fin.last k
    · simp only [resetAt, hl, if_true]
      exact hμ _ (Htop_nonempty_of_top S hπ hc n hl)
    · simp [resetAt, hl]

/-- Under the hypothesis of `reset_memory_eq_of_agree`, every play consistent with
`resetAt S (muLand S)` is consistent with `resetAt S μ`. -/
theorem consistent_of_agree {D Q : Type} [Finite D] [Finite Q] {k : ℕ}
    {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (μ : Pos D Q → M) (hμ : ∀ y, (Htop S y).Nonempty → μ y = muLand S y)
    {π : ℕ → A.Edge} (hπ : A.IsPlay π) (hc : (resetAt S (muLand S)).toStrategy.Consistent π) :
    (resetAt S μ).toStrategy.Consistent π := fun n ho =>
  (hc n ho).trans (choose_congr S (reset_memory_eq_of_agree S μ hμ hπ hc n).symm rfl ho ho)

/-! ## The last top edge and the suffix -/

section Split

variable {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))}

/-- The last edge of label `Fin.last k` of a list of edges and the part after it: `(some e, g)`
when `e` is that edge and `g` the edges after it, `(none, h)` when `h` has no such edge. -/
def topSplit : List A.Edge → Option A.Edge × List A.Edge
  | [] => (none, [])
  | e :: t =>
    match topSplit t with
    | (some e', g) => (some e', g)
    | (none, _) => if e.label = Fin.last k then (some e, t) else (none, e :: t)

/-- The landing of the last top edge of `h` (its target), `none` when `h` has no top edge. -/
def landing (h : List A.Edge) : Option (Pos D Q) := (topSplit h).1.map Arena.Edge.target

/-- The part of `h` after its last top edge; `h` itself when `h` has no top edge. -/
def suf (h : List A.Edge) : List A.Edge := (topSplit h).2

theorem topSplit_of_noTop : ∀ g : List A.Edge, (∀ e ∈ g, e.label ≠ Fin.last k) →
    topSplit g = (none, g)
  | [], _ => rfl
  | e :: t, hg => by
    have ht := topSplit_of_noTop t fun x hx => hg x (List.mem_cons_of_mem e hx)
    simp only [topSplit, ht, if_neg (hg e List.mem_cons_self)]

/-- `topSplit` of a list with a top edge `e` followed by a part `g` with no top edge is
`(some e, g)`. -/
theorem topSplit_append_cons (a : List A.Edge) (e : A.Edge) (g : List A.Edge)
    (he : e.label = Fin.last k) (hg : ∀ x ∈ g, x.label ≠ Fin.last k) :
    topSplit (a ++ e :: g) = (some e, g) := by
  induction a with
  | nil => simp only [List.nil_append, topSplit, topSplit_of_noTop g hg, if_pos he]
  | cons x a ih => simp only [List.cons_append, topSplit, ih]

/-- With no top edge, `topSplit h` is `(none, h)` and no edge of `h` is a top edge. -/
theorem topSplit_none : ∀ {h : List A.Edge}, (topSplit h).1 = none →
    (topSplit h).2 = h ∧ ∀ e ∈ h, e.label ≠ Fin.last k
  | [], _ => ⟨rfl, by simp⟩
  | e :: t, hn => by
    rcases ht : topSplit t with ⟨o, g⟩
    rcases o with _ | e'
    · obtain ⟨hg, hnt⟩ := topSplit_none (h := t) (by rw [ht])
      rw [ht] at hg
      simp only at hg
      subst hg
      by_cases hl : e.label = Fin.last k
      · simp [topSplit, ht, hl] at hn
      · refine ⟨by simp [topSplit, ht, hl], fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hl
        · exact hnt x hx
    · simp [topSplit, ht] at hn

/-- With a last top edge `e`, `h` is a list ending with `e` followed by `(topSplit h).2`, and no
edge of `(topSplit h).2` is a top edge. -/
theorem topSplit_some : ∀ {h : List A.Edge} {e : A.Edge}, (topSplit h).1 = some e →
    e.label = Fin.last k ∧ (∃ a, h = a ++ e :: (topSplit h).2) ∧
      ∀ x ∈ (topSplit h).2, x.label ≠ Fin.last k
  | [], _, hs => by simp [topSplit] at hs
  | e0 :: t, e, hs => by
    rcases ht : topSplit t with ⟨o, g⟩
    rcases o with _ | e'
    · obtain ⟨hg, hnt⟩ := topSplit_none (h := t) (by rw [ht])
      rw [ht] at hg
      simp only at hg
      subst hg
      by_cases hl : e0.label = Fin.last k
      · have h1 : topSplit (e0 :: g) = (some e0, g) := by simp [topSplit, ht, hl]
        rw [h1] at hs ⊢
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨hl, ⟨[], rfl⟩, hnt⟩
      · simp [topSplit, ht, hl] at hs
    · have h1 : topSplit (e0 :: t) = (some e', g) := by simp [topSplit, ht]
      rw [h1] at hs ⊢
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨hl, ⟨a, ha⟩, hg⟩ := topSplit_some (h := t) (by rw [ht])
      rw [ht] at ha hg
      exact ⟨hl, ⟨e0 :: a, by simp [ha]⟩, hg⟩

end Split

/-! ## Memory and moves of the reset strategy -/

section Memory

variable {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type}
  (S : MemStrategy A pl M) (μ : Pos D Q → M)

/-- Along edges with no top label the reset strategy updates as `S`. -/
theorem foldl_reset_of_noTop : ∀ (g : List A.Edge), (∀ e ∈ g, e.label ≠ Fin.last k) →
    ∀ m : M, g.foldl (resetAt S μ).update m = g.foldl S.update m
  | [], _, _ => rfl
  | e :: t, hg, m => by
    have he : (resetAt S μ).update m e = S.update m e := by
      simp [resetAt, hg e List.mem_cons_self]
    simp only [List.foldl_cons, he]
    exact foldl_reset_of_noTop t (fun x hx => hg x (List.mem_cons_of_mem e hx)) _

/-- **Memory after a last top edge.** If the last top edge of `h` is `e`, the memory of
`resetAt S μ` after `h` is `μ` of the target of `e` run by the update of `S` along the suffix. -/
theorem reset_memory_some {h : List A.Edge} {e : A.Edge} (hs : (topSplit h).1 = some e) :
    (resetAt S μ).memory h = (suf h).foldl S.update (μ e.target) := by
  obtain ⟨hl, ⟨a, ha⟩, hg⟩ := topSplit_some hs
  unfold suf
  rw [← foldl_reset_of_noTop S μ _ hg]
  conv_lhs => rw [ha]
  simp [MemStrategy.memory, List.foldl_append, resetAt, hl]

/-- **Memory with no top edge.** If `h` has no top edge, the memory of `resetAt S μ` after `h` is
the memory of `S` after `h`. -/
theorem reset_memory_none {h : List A.Edge} (hs : (topSplit h).1 = none) :
    (resetAt S μ).memory h = S.memory h :=
  foldl_reset_of_noTop S μ h (topSplit_none hs).2 _

theorem endPos_snoc (l : List A.Edge) (x : A.Edge) : A.endPos (l ++ [x]) = x.target := by
  simp [Arena.endPos]

theorem endPos_append_cons (a a' : List A.Edge) (e e' : A.Edge) (s : List A.Edge)
    (he : e.target = e'.target) : A.endPos (a ++ e :: s) = A.endPos (a' ++ e' :: s) := by
  induction s using List.reverseRecOn with
  | nil => simp [Arena.endPos, he]
  | append_singleton s x _ =>
    rw [show a ++ e :: (s ++ [x]) = (a ++ e :: s) ++ [x] by simp,
      show a' ++ e' :: (s ++ [x]) = (a' ++ e' :: s) ++ [x] by simp, endPos_snoc, endPos_snoc]

theorem endPos_append_congr {h h' : List A.Edge} (he : A.endPos h = A.endPos h')
    (g : List A.Edge) : A.endPos (h ++ g) = A.endPos (h' ++ g) := by
  induction g using List.reverseRecOn with
  | nil => simpa using he
  | append_singleton g x _ =>
    rw [← List.append_assoc, ← List.append_assoc, endPos_snoc, endPos_snoc]

/-- Lists with the same landing and the same suffix have the same end position and the same
memory of `resetAt S μ`. -/
theorem reset_state_congr {h h' : List A.Edge} (hL : landing h = landing h')
    (hs : suf h = suf h') :
    A.endPos h = A.endPos h' ∧ (resetAt S μ).memory h = (resetAt S μ).memory h' := by
  rcases h1 : (topSplit h).1 with _ | e
  · have h2 : (topSplit h').1 = none := by
      have := hL; simp only [landing, h1, Option.map_none] at this
      exact Option.map_eq_none_iff.1 this.symm
    have e1 := (topSplit_none h1).1
    have e2 := (topSplit_none h2).1
    have hh : h = h' := by rw [← e1, ← e2]; exact hs
    subst hh
    exact ⟨rfl, rfl⟩
  · obtain ⟨e', h2, het⟩ : ∃ e', (topSplit h').1 = some e' ∧ e.target = e'.target := by
      have := hL; simp only [landing, h1, Option.map_some] at this
      obtain ⟨e', h2, h3⟩ := Option.map_eq_some_iff.1 this.symm
      exact ⟨e', h2, h3.symm⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨-, ⟨a, ha⟩, -⟩ := topSplit_some h1
      obtain ⟨-, ⟨a', ha'⟩, -⟩ := topSplit_some h2
      rw [ha, ha']
      change A.endPos (a ++ e :: suf h) = A.endPos (a' ++ e' :: suf h')
      rw [hs]
      exact endPos_append_cons a a' e e' _ het
    · rw [reset_memory_some S μ h1, reset_memory_some S μ h2, hs, het]

/-- **The strategy after `h` is a function of the landing and the suffix.** If `h` and `h'` have
the same landing of the last top edge and the same suffix after it, then `resetAt S μ` makes the
same move after `h ++ g` and after `h' ++ g`, for every continuation `g`. -/
theorem reset_move_congr {h h' : List A.Edge} (hL : landing h = landing h')
    (hs : suf h = suf h') (g : List A.Edge) (ho : A.owner (A.endPos (h ++ g)) = pl)
    (ho' : A.owner (A.endPos (h' ++ g)) = pl) :
    (resetAt S μ).toStrategy.move (h ++ g) ho = (resetAt S μ).toStrategy.move (h' ++ g) ho' := by
  obtain ⟨he, hm⟩ := reset_state_congr S μ hL hs
  refine choose_congr (resetAt S μ) ?_ (endPos_append_congr he g) ho ho'
  simp only [MemStrategy.memory, List.foldl_append] at hm ⊢
  rw [hm]

end Memory

/-! ## Memory that is a function of the landing -/

section Uniform

variable {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type}

/-- After every top edge the memory of `S` is a function of the target of that edge. -/
def ResetsAtTop (S : MemStrategy A pl M) : Prop :=
  ∃ μ : Pos D Q → M, ∀ (h : List A.Edge) (e : A.Edge), e.label = Fin.last k →
    S.memory (h ++ [e]) = μ e.target

theorem resetAt_resetsAtTop (S : MemStrategy A pl M) (μ : Pos D Q → M) :
    ResetsAtTop (resetAt S μ) :=
  ⟨μ, fun h e he => by simp [MemStrategy.memory, List.foldl_append, resetAt, he]⟩

end Uniform

/-- A player who wins with memory `M` wins with memory `M` and a strategy whose memory after every
top edge is a function of the target of that edge. -/
theorem exists_resetsAtTop {D Q : Type} [Finite D] [Finite Q] {k : ℕ}
    (G : PrioritizedGame D Q (k + 1)) (pl : Player) (M : Type)
    (hw : WinsWithMemory G.toGame pl M) :
    ∃ S : MemStrategy G.arena pl M, G.toGame.IsWinning S.toStrategy ∧ ResetsAtTop S := by
  obtain ⟨S, hS⟩ := hw
  exact ⟨resetAt S (muLand S), muLand_wins G S hS, resetAt_resetsAtTop S _⟩

/-- A player who wins with at most `c` memory states wins with at most `c` memory states and a
strategy whose memory after every top edge is a function of the target of that edge. -/
theorem winsWithMemoryBound_resetsAtTop {D Q : Type} [Finite D] [Finite Q] {k : ℕ}
    (G : PrioritizedGame D Q (k + 1)) (pl : Player) (c : ℕ)
    (hw : WinsWithMemoryBound G.toGame pl c) :
    ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c ∧
      ∃ S : MemStrategy G.arena pl M, G.toGame.IsWinning S.toStrategy ∧ ResetsAtTop S := by
  obtain ⟨M, hM, hc, hw⟩ := hw
  exact ⟨M, hM, hc, exists_resetsAtTop G pl M hw⟩

/-- The class `G_alt(n)`: prioritized games on the binary tree (`D = Bool`) with three priorities,
at most `n` states, Borel sets `W`, `W_1 = 2^ω` (`W 0 = univ`) and `W_2 = ∅` (`W 1 = ∅`). -/
def InGalt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- In a game of `G_alt(n)`, if Eve wins with memory `M`, she wins with memory `M` and a strategy
whose memory after every edge of priority 3 is a function of the target of that edge. -/
theorem galt_resetsAtTop {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3)
    (_hG : InGalt n G) (M : Type) (hw : WinsWithMemory G.toGame .eve M) :
    ∃ S : MemStrategy G.arena .eve M, G.toGame.IsWinning S.toStrategy ∧ ResetsAtTop S :=
  exists_resetsAtTop G .eve M hw

/-- In a game of `G_alt(n)`, if Eve wins with at most `c` memory states, she wins with at most `c`
memory states and a strategy whose memory after every edge of priority 3 is a function of the
target of that edge. -/
theorem galt_resetsAtTop_bound {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3)
    (_hG : InGalt n G) (c : ℕ) (hw : WinsWithMemoryBound G.toGame .eve c) :
    ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c ∧
      ∃ S : MemStrategy G.arena .eve M, G.toGame.IsWinning S.toStrategy ∧ ResetsAtTop S :=
  winsWithMemoryBound_resetsAtTop G .eve c hw

/-- The question of a computable memory bound on `G_alt(n)`, stated and not asserted: is there a
computable `c : ℕ → ℕ` such that, for every `n`, every game of `G_alt(n)` that Eve wins, she wins
with at most `c n` memory states? -/
def QuestionO1 : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧
    ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
      G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)

/-- The question in the reset form: it has a positive answer iff there is a computable `c` such
that, for every `n`, in every game of `G_alt(n)` that Eve wins she wins with at most `c n` memory
states and a strategy whose memory after every edge of priority 3 is a function of the target of
that edge. -/
theorem questionO1_iff_resetsAtTop : QuestionO1 ↔
    ∃ c : ℕ → ℕ, Computable c ∧
      ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3), InGalt n G →
        G.toGame.Wins .eve →
          ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c n ∧
            ∃ S : MemStrategy G.arena .eve M, G.toGame.IsWinning S.toStrategy ∧
              ResetsAtTop S := by
  refine exists_congr fun c => and_congr Iff.rfl ?_
  refine forall_congr' fun n => forall_congr' fun Q => forall_congr' fun _ =>
    forall_congr' fun G => forall_congr' fun hG => imp_congr_right fun _ => ⟨fun hw =>
      galt_resetsAtTop_bound n G hG (c n) hw, fun ⟨M, hM, hc, S, hS, _⟩ => ⟨M, hM, hc, S, hS⟩⟩

end BCMPK10
