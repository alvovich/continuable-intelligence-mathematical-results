import Mathlib

/-!
# Exchange distances between unions of arc-disjoint spanning arborescences

The definitions follow Kobayashi, Mahara and Schwarcz, *Reconfiguration of the Union of
Arborescences*, arXiv:2304.13217v2. Section numbers below refer to that text.

`StatementMaximum` is the exact value of the largest distance for every `k`, with a fixed root and
with free roots, and `StatementExact` is its case `k = 2` with a fixed root. The two possible
answers for `k = 2` and `|S \ T| = 3` are `StatementAttained` (distance five occurs) and
`StatementNever` (four exchanges always suffice). `StatementFour` is a lower bound:
distance four occurs. The results of the source bound the distance by five in this case, so that
distance five is the only value the two answers disagree about.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset Relation

/-- A directed multigraph (Section 2, "a digraph that may have parallel arcs"). Arcs are
identifiers with a tail and a head, so parallel arcs are different elements of `A`. -/
structure Multidigraph (V A : Type*) where
  /-- The tail of an arc. -/
  tail : A → V
  /-- The head of an arc. -/
  head : A → V

namespace Multidigraph

variable {V A : Type*} (D : Multidigraph V A)

/-- Some arc of `F` goes from `u` to `v`. -/
def Step (F : Finset A) (u v : V) : Prop :=
  ∃ a ∈ F, D.tail a = u ∧ D.head a = v

/-- `F` contains no directed cycle. A loop is a directed cycle. -/
def Acyclic (F : Finset A) : Prop :=
  ∀ v, ¬ TransGen (D.Step F) v v

variable [DecidableEq V]

/-- The indegree of `v` in `F`. -/
def indegree (F : Finset A) (v : V) : ℕ :=
  (F.filter fun a => D.head a = v).card

/-- An `r`-arborescence (Section 2): an acyclic arc subset with indegree zero at `r` and one at
every other vertex. Such a set spans `V`. -/
def IsArborescence (r : V) (F : Finset A) : Prop :=
  D.Acyclic F ∧ ∀ v, D.indegree F v = if v = r then 0 else 1

variable [DecidableEq A]

/-- The family `F_{k,r}` (Section 1.2): arc subsets that can be partitioned into `k` arc-disjoint
`r`-arborescences. The partition is not part of the state. -/
def rootedFamily (k : ℕ) (r : V) : Set (Finset A) :=
  {S | ∃ P : Fin k → Finset A, (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ univ.biUnion P = S ∧
    ∀ i, D.IsArborescence r (P i)}

/-- The family `F_k` (Theorem 1.2): arc subsets that can be partitioned into `k` arc-disjoint
arborescences, which may have distinct roots. -/
def freeFamily (k : ℕ) : Set (Finset A) :=
  {S | ∃ P : Fin k → Finset A, (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ univ.biUnion P = S ∧
    ∀ i, ∃ r, D.IsArborescence r (P i)}

end Multidigraph

section Sequences

variable {A : Type*} [DecidableEq A]

/-- One exchange: each of the two sets has exactly one arc outside the other. -/
def Exchange (S T : Finset A) : Prop := (S \ T).card = 1 ∧ (T \ S).card = 1

/-- A reconfiguration sequence `T_0, ..., T_l` of length `l` between `S` and `T` inside the
family `𝓕` (Section 2). The length is the number of exchanges. -/
def HasSequence (𝓕 : Set (Finset A)) (S T : Finset A) (l : ℕ) : Prop :=
  ∃ t : Fin (l + 1) → Finset A, t 0 = S ∧ t (Fin.last l) = T ∧ (∀ i, t i ∈ 𝓕) ∧
    ∀ i : Fin l, Exchange (t i.castSucc) (t i.succ)

/-- `n` is the length of a shortest reconfiguration sequence between `S` and `T` in `𝓕`. -/
def IsDistance (𝓕 : Set (Finset A)) (S T : Finset A) (n : ℕ) : Prop :=
  IsLeast {l | HasSequence 𝓕 S T l} n

end Sequences

/-- Some finite digraph has a pair `S, T ∈ F_{k,r}` with `|S \ T| = p` at distance exactly `n`. -/
def Attained (k p n : ℕ) : Prop :=
  ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
    (D : Multidigraph V A) (r : V), ∃ S ∈ D.rootedFamily k r, ∃ T ∈ D.rootedFamily k r,
      (S \ T).card = p ∧ IsDistance (D.rootedFamily k r) S T n

/-- In every finite digraph every pair `S, T ∈ F_{k,r}` with `|S \ T| = p` is connected by at most
`n` exchanges. -/
def Within (k p n : ℕ) : Prop :=
  ∀ (V A : Type) [Finite V] [Finite A] [DecidableEq V] [DecidableEq A]
    (D : Multidigraph V A) (r : V), ∀ S ∈ D.rootedFamily k r, ∀ T ∈ D.rootedFamily k r,
      (S \ T).card = p → ∃ l ≤ n, HasSequence (D.rootedFamily k r) S T l

/-- `Attained` for arborescences that may have distinct roots. -/
def AttainedFree (k p n : ℕ) : Prop :=
  ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
    (D : Multidigraph V A), ∃ S ∈ D.freeFamily k, ∃ T ∈ D.freeFamily k,
      (S \ T).card = p ∧ IsDistance (D.freeFamily k) S T n

/-- `Within` for arborescences that may have distinct roots. -/
def WithinFree (k p n : ℕ) : Prop :=
  ∀ (V A : Type) [Finite V] [Finite A] [DecidableEq V] [DecidableEq A]
    (D : Multidigraph V A), ∀ S ∈ D.freeFamily k, ∀ T ∈ D.freeFamily k,
      (S \ T).card = p → ∃ l ≤ n, HasSequence (D.freeFamily k) S T l

/-- The yes-answer: for `k = 2` and `|S \ T| = 3` distance five occurs. -/
def StatementAttained : Prop := Attained 2 3 5

/-- The no-answer: for `k = 2` and `|S \ T| = 3` four exchanges always suffice. -/
def StatementNever : Prop := Within 2 3 4

/-- A lower bound: for `k = 2` and `|S \ T| = 3` distance four occurs. -/
def StatementFour : Prop := Attained 2 3 4

/-- The maximum for `k = 2`: with `|S \ T| = p` the distance is at most `⌊3p/2⌋`, and this value
occurs. -/
def StatementExact : Prop := ∀ p : ℕ, Within 2 p (3 * p / 2) ∧ Attained 2 p (3 * p / 2)

/-- The uniform bound `2 p - ⌈p / k⌉` for every `k ≥ 1`, with a fixed root and with free roots. -/
def StatementGeneral : Prop := ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ,
  Within k p (2 * p - (p + k - 1) / k) ∧ WithinFree k p (2 * p - (p + k - 1) / k)

/-- The exact value for every `k ≥ 1`, with a fixed root and with free roots: `2 p - ⌈p / k⌉`
exchanges always suffice, and this distance occurs. -/
def StatementMaximum : Prop := ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ,
  Within k p (2 * p - (p + k - 1) / k) ∧ WithinFree k p (2 * p - (p + k - 1) / k) ∧
    Attained k p (2 * p - (p + k - 1) / k) ∧ AttainedFree k p (2 * p - (p + k - 1) / k)

/-- An attained distance excludes every smaller uniform bound. -/
theorem not_within_of_attained {k p n m : ℕ} (h : Attained k p n) (hm : m < n) :
    ¬ Within k p m := by
  obtain ⟨V, A, _, _, _, _, D, r, S, hS, T, hT, hp, _, hmin⟩ := h
  intro hw
  obtain ⟨l, hl, hseq⟩ := hw V A D r S hS T hT hp
  have hnl : n ≤ l := hmin hseq
  omega

/-- The two answers exclude each other. -/
theorem attained_never_exclusive : ¬ (StatementAttained ∧ StatementNever) :=
  fun h => not_within_of_attained h.1 (by omega) h.2

/-- The exact negation of the no-answer: some pair needs at least five exchanges. It differs from
`StatementAttained` only by the existence of a sequence of five exchanges for that pair. -/
theorem not_never_iff : ¬ StatementNever ↔
    ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
      (D : Multidigraph V A) (r : V), ∃ S ∈ D.rootedFamily 2 r, ∃ T ∈ D.rootedFamily 2 r,
        (S \ T).card = 3 ∧ ∀ l, HasSequence (D.rootedFamily 2 r) S T l → 5 ≤ l := by
  unfold StatementNever Within
  push Not
  constructor
  · rintro ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, h⟩
    refine ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, fun l hl => ?_⟩
    by_contra hlt
    exact h l (by omega) hl
  · rintro ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, h⟩
    refine ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, fun l hl hseq => ?_⟩
    have := h l hseq
    omega

end ArborescencePacking
