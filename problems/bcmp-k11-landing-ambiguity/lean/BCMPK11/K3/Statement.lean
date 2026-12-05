import BCMPK11.Games

/-!
# Lemma Y.1 (phantom-drift reduction) and Theorem R

Source: the accompanying note on Theorem R (same authors), Definitions 3 and 4 (transducers
`T = (M, m0, upd)`, σ-histories, `H_σ(v, m)`, the profiles `prof_r`, the key, `σ_T`,
phantom-drift plays), Lemma Y.1 and Theorem R; in this module "the note" is that note. The
statement is ours; the module `BCMPK11.Games` is the game notions of arXiv:2611.10136v1
(Definitions 10 and 18, Section 4.1).

Class: three priorities, `W1 = 2^ω`, `W2 = ∅`; `B := W3` is arbitrary (Borelness is not
used). Directions `D` and states `Q` are finite; the initial position is arbitrary.

Encoding of the names of the note.
* Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority `= label + 1`). So
  `W1 = 2^ω` is `G.W 0 = Set.univ`, `W2 = ∅` is `G.W 1 = ∅`, and `B = W3` is `G.W 2`.
* `prof_3` (main key) is `prof 2`, `prof_2` (second key) is `prof 1`.
* "priority 2 infinitely often" and "priority 3 finitely often" are `InfOften label 1` and
  `¬ InfOften label 2`.
* Finite edge lists are read from the initial position `A.init`.
-/

set_option autoImplicit false

namespace BCMPK3

open BCMP

section Defs

variable {D Q Λ : Type}

/-- A transducer reading the edges of the arena (Definition 3 of the note): `T = (M, m0, upd)` with
`upd : M × E → M`, where `E` is the full edge set, so `upd` may depend on nodes. `M` is arbitrary
here; finiteness and the bound `|M| ≤ c` are imposed in `TheoremR`. -/
structure Transducer (A : Arena D Q Λ) (M : Type) where
  /-- The initial state `m0`. -/
  m0 : M
  /-- The update `upd : M × E → M` (curried), reading complete edges of both players. -/
  upd : M → A.Edge → M

/-- `T(h)`, the run of `T` on `h` (Definition 3 of the note): the state after reading the finite
edge list `h` from `m0`. -/
def Transducer.run {A : Arena D Q Λ} {M : Type} (T : Transducer A M) (h : List A.Edge) : M :=
  h.foldl T.upd T.m0

/-- A σ-history (Definition 3 of the note): a finite history from the initial position consistent
with σ. It is a history
(`IsHistory`: a path from the initial position), and every edge of it that leaves a position of
Eve is the edge chosen by `σ` on the prefix before it (the finite form of
`Strategy.Consistent`). -/
def IsSigmaHistory (A : Arena D Q Λ) (σ : Strategy A .eve) (h : List A.Edge) : Prop :=
  A.IsHistory h ∧
    ∀ (i : ℕ) (hi : i < h.length) (ho : A.owner (A.endPos (h.take i)) = .eve),
      h[i]'hi = σ.move (h.take i) ho

/-- `H_σ(v, m) = {σ-histories h ending at v with T(h) = m}` (Definition 3 of the note). -/
def Hset (A : Arena D Q Λ) (σ : Strategy A .eve) {M : Type} (T : Transducer A M)
    (v : Pos D Q) (m : M) : Set (List A.Edge) :=
  {h | IsSigmaHistory A σ h ∧ A.endPos h = v ∧ T.run h = m}

/-- The profile `prof_r(h) ∈ {0,1}^ω` (Definition 3 of the note): it marks the steps of `h` with
priority `r`, padded with 0. Bit `i` is `true` iff `i < |h|` and edge `i` of `h` has label `r`; it
is `false` for
`i ≥ |h|`. With labels `Fin 3`, `prof_3` of the note is `prof 2` and its `prof_2` is `prof 1`. -/
def prof [DecidableEq Λ] {A : Arena D Q Λ} (r : Λ) (h : List A.Edge) : ℕ → Bool := fun i =>
  if hi : i < h.length then decide ((h[i]'hi).label = r) else false

end Defs

/-- The strict lexicographic order on `{0,1}^ω` (Definition 3 of the note), with
`false < true`: Mathlib's order on `Lex (ℕ → Bool)`. Unfolded: `f <lex g` iff at the first index
where they differ, `f` has `false` and `g` has `true` (`lexLt_iff` in `BCMPK11.K3.Sanity`). -/
def LexLt (f g : ℕ → Bool) : Prop := toLex f < toLex g

section Rep

variable {D Q : Type}

/-- The order key of a history (Definition 3 of the note): first `prof_3`, then `prof_2`, each in
the lexicographic order. In labels: the pair `(prof 2 h, prof 1 h)`, compared lexicographically,
each component in the lexicographic order of `{0,1}^ω`. -/
def histKey {A : Arena D Q (Fin 3)} (h : List A.Edge) : Lex (Lex (ℕ → Bool) × Lex (ℕ → Bool)) :=
  toLex (toLex (prof 2 h), toLex (prof 1 h))

/-- `h` is a greatest element of `S` for the key `histKey`. The key is a total preorder on
histories, so "maximal" and "greatest" are the same notion. -/
def IsGreatestKey {A : Arena D Q (Fin 3)} (S : Set (List A.Edge)) (h : List A.Edge) : Prop :=
  h ∈ S ∧ ∀ h' ∈ S, histKey h' ≤ histKey h

/-- The representative of `H_σ(v, m)` (Definition 4 of the note): a greatest element of
`H_σ(v, m)` for the key, fixed per `(σ, T, v, m)`. `Classical.epsilon` makes the choice a
function of `(σ, T, v, m)`, which is the fixed tie-break. When `H_σ(v, m)` has no greatest element
(in particular when it is empty) the value is an arbitrary list; `sigmaTChoose` does not use it in
that case. -/
noncomputable def rep {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) (v : Pos D Q) (m : M) : List A.Edge :=
  Classical.epsilon (IsGreatestKey (Hset A σ T v m))

/-- A fixed edge leaving `v`, taken from `Arena.total` ("every position has at least one outgoing
edge", p. 9 of arXiv:2611.10136v1). Used by `σ_T` where `H_σ(v, m)` has no greatest element. -/
noncomputable def fallbackEdge {Λ : Type} (A : Arena D Q Λ) (v : Pos D Q) : A.Edge :=
  ⟨v, Classical.choose (A.total v), Classical.choose (Classical.choose_spec (A.total v)),
    Classical.choose (Classical.choose_spec (Classical.choose_spec (A.total v))),
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (A.total v)))⟩

/-- The choice of `σ_T` at memory `m` and Eve position `v` (Definition 4 of the note): play `σ(h)`
for the representative `h = rep σ T v m`. The representative is used only when it is a greatest
element of
`H_σ(v, m)`; then it ends at `v`, so `σ` may be applied to it and its edge leaves `v`. Otherwise
(no σ-history reaches `(v, m)`, or no greatest one exists) the choice is `fallbackEdge A v`, so it
never depends on the arbitrary value of `Classical.epsilon`. -/
noncomputable def sigmaTChoose {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) (m : M) (v : Pos D Q) (hv : A.owner v = .eve) : A.Edge := by
  classical
  exact if hr : IsGreatestKey (Hset A σ T v m) (rep σ T v m) then
      σ.move (rep σ T v m) (by rw [hr.1.2.1]; exact hv)
    else fallbackEdge A v

theorem sigmaTChoose_src {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) (m : M) (v : Pos D Q) (hv : A.owner v = .eve) :
    (sigmaTChoose σ T m v hv).src = v := by
  unfold sigmaTChoose
  split_ifs with hr
  · rw [σ.move_src]; exact hr.1.2.1
  · rfl

/-- The strategy `σ_T` with memory `M` (Definition 4 of the note). Initial memory
`m0`, update `upd`, choice `sigmaTChoose`. -/
noncomputable def sigmaT {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) : MemStrategy A .eve M where
  init := T.m0
  update := T.upd
  choose := sigmaTChoose σ T
  choose_src := sigmaTChoose_src σ T

/-- The representative `h_n` of Lemma Y.1 along the play `π`: `rep σ T v_n m_n` with
`v_n = endPos (hist π n)` and `m_n = T(hist π n)`. -/
noncomputable def repAt {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) (π : ℕ → A.Edge) (n : ℕ) : List A.Edge :=
  rep σ T (A.endPos (A.hist π n)) (T.run (A.hist π n))

/-- A phantom-drift play (Definition 4 of the note): priority 2 infinitely often, priority 3
finitely often, and `prof_3(h_n) <_lex prof_3(h_{n+1})` for infinitely many `n`. In labels: label
`1` infinitely often,
label `2` finitely often, and `prof 2 (repAt n) <lex prof 2 (repAt (n+1))` for infinitely many `n`.
It is applied to plays consistent with `sigmaT σ T`; that hypothesis is stated separately. -/
def IsPhantomDrift {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) {M : Type}
    (T : Transducer A M) (π : ℕ → A.Edge) : Prop :=
  InfOften (fun n => (π n).label) 1 ∧ ¬ InfOften (fun n => (π n).label) 2 ∧
    {n | LexLt (prof 2 (repAt σ T π n)) (prof 2 (repAt σ T π (n + 1)))}.Infinite

end Rep

/-- **Lemma Y.1 (phantom-drift reduction)**, Theorem 5 of the note: every play of `σ_T` that is not
a phantom-drift play is won by Eve.

Quantifier prefix: every game `G` with three priorities (finite `D`, `Q`; `W1 = 2^ω`, `W2 = ∅`, i.e.
`G.W 0 = Set.univ`, `G.W 1 = ∅`), every winning `σ` (a general strategy), every transducer `T` over
any memory type `M`, every play `π` consistent with `σ_T`.

Form: the contrapositive "not a phantom-drift play ⇒ Eve wins `π`", equivalent to "Eve loses `π` ⇒
phantom drift". It is the form in which Theorem R (`⇐`) uses the lemma, and its hypotheses have a
model in which nothing is proved about drift (`statement_witness`). -/
def LemmaY1 : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ →
    ∀ (M : Type) (T : Transducer G.toGame.arena M) (π : ℕ → G.toGame.arena.Edge),
      G.toGame.arena.IsPlay π → (sigmaT σ T).toStrategy.Consistent π →
      ¬ IsPhantomDrift σ T π → G.toGame.WonBy .eve π

/-- **Theorem R**, Theorem 9 of the note: Eve wins with at most `c` memory states iff there are a
winning `σ` and a transducer `T` with `|M| ≤ c` such that `σ_T` has no phantom-drift play.

"Eve wins with at most `c` memory states" is `WinsWithMemoryBound G.toGame .eve c`. On the right,
`σ` is a general winning
strategy, `M` a finite type with at most `c` elements, `T` a transducer over `M`, and "`σ_T` has no
phantom-drift play" is: no play consistent with `sigmaT σ T` is a phantom-drift play. -/
def TheoremR : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ c : ℕ, WinsWithMemoryBound G.toGame .eve c ↔
      ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
        ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c ∧
          ∃ T : Transducer G.toGame.arena M,
            ∀ π : ℕ → G.toGame.arena.Edge, G.toGame.arena.IsPlay π →
              (sigmaT σ T).toStrategy.Consistent π → ¬ IsPhantomDrift σ T π

/-- The statement: Lemma Y.1 and Theorem R. -/
def Statement : Prop := LemmaY1 ∧ TheoremR

end BCMPK3
