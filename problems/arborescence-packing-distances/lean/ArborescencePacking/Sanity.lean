import ArborescencePacking.Bridges

/-!
# Instances of the definitions

Example 1.3 of arXiv:2304.13217v2 (the digraph of Figure 1), its packings, one exchange, a pair at
distance one and the pair with `|S \ T| = 2` at distance three; a digraph with parallel arcs and a
pair with `|S \ T| = 3`, which shows that the hypotheses of the two statements are satisfiable.
-/

set_option autoImplicit false

namespace ArborescencePacking.Sanity

open Finset

/-- A packing of two arborescences from explicit parts and height certificates. -/
theorem mem_rootedFamily_two {V A : Type*} [DecidableEq V] [DecidableEq A]
    (D : Multidigraph V A) (r : V) (P Q : Finset A) (h g : V → ℕ) (hPQ : Disjoint P Q)
    (hP : ∀ a ∈ P, h (D.tail a) < h (D.head a)) (hQ : ∀ a ∈ Q, g (D.tail a) < g (D.head a))
    (dP : ∀ v, D.indegree P v = if v = r then 0 else 1)
    (dQ : ∀ v, D.indegree Q v = if v = r then 0 else 1) :
    P ∪ Q ∈ D.rootedFamily 2 r := by
  refine ⟨![P, Q], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hPQ
    · exact hPQ.symm
    · exact absurd rfl hij
  · ext a
    simp [Fin.exists_fin_two]
  · exact Fin.forall_fin_two.mpr ⟨⟨D.acyclic_of_height h hP, dP⟩, ⟨D.acyclic_of_height g hQ, dQ⟩⟩

/-! ### Example 1.3

Vertices: `0` root, `1` top, `2` left, `3` centre, `4` right, `5` bottom. Arcs:
`0 : r→l`, `1 : r→q`, `2 : l→a`, `3 : q→a`, `4 : m→a`, `5 : a→m`, `6 : m→l`, `7 : m→q`,
`8 : b→m`, `9 : m→b`, `10 : l→b`, `11 : q→b`. -/

/-- The digraph of Figure 1. -/
def ex : Multidigraph (Fin 6) (Fin 12) where
  tail := ![0, 0, 2, 4, 3, 1, 3, 3, 5, 3, 2, 4]
  head := ![2, 4, 1, 1, 1, 3, 2, 4, 3, 5, 5, 5]

/-- The first state of Figure 1. -/
def exS : Finset (Fin 12) := {0, 2, 5, 7, 9} ∪ {1, 11, 8, 4, 6}

/-- The second state of Figure 1. -/
def exT₁ : Finset (Fin 12) := {0, 2, 5, 7, 9} ∪ {1, 3, 11, 8, 6}

/-- The third state of Figure 1. -/
def exT₂ : Finset (Fin 12) := {0, 2, 10, 8, 7} ∪ {1, 3, 5, 6, 9}

/-- The last state of Figure 1. -/
def exT : Finset (Fin 12) := {0, 10, 8, 7, 4} ∪ {1, 3, 5, 6, 9}

/-- A packing of two arborescences. -/
theorem exS_mem : exS ∈ ex.rootedFamily 2 0 :=
  mem_rootedFamily_two ex 0 _ _ ![0, 2, 1, 3, 4, 4] ![0, 4, 4, 3, 1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exT₁_mem : exT₁ ∈ ex.rootedFamily 2 0 :=
  mem_rootedFamily_two ex 0 _ _ ![0, 2, 1, 3, 4, 4] ![0, 2, 4, 3, 1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exT₂_mem : exT₂ ∈ ex.rootedFamily 2 0 :=
  mem_rootedFamily_two ex 0 _ _ ![0, 2, 1, 3, 4, 2] ![0, 2, 4, 3, 1, 4]
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exT_mem : exT ∈ ex.rootedFamily 2 0 :=
  mem_rootedFamily_two ex 0 _ _ ![0, 4, 1, 3, 4, 2] ![0, 2, 4, 3, 1, 4]
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- One exchange: delete the arc `m→a`, insert the arc `q→a`. -/
theorem ex_exchange : Exchange exS exT₁ := by unfold Exchange; decide

/-- A pair at distance one. -/
theorem ex_distance_one : IsDistance (ex.rootedFamily 2 0) exS exT₁ 1 := by
  refine ⟨hasSequence_succ.mpr ⟨exS_mem, exT₁, ex_exchange,
    hasSequence_zero.mpr ⟨exT₁_mem, rfl⟩⟩, fun l hl => ?_⟩
  have h := HasSequence.card_sdiff_le hl
  have : (exS \ exT₁).card = 1 := by decide
  omega

theorem ex_sdiff : exS \ exT = {2, 11} ∧ exT \ exS = {3, 10} := by decide

/-- The three exchanges of Figure 1. -/
theorem ex_sequence : HasSequence (ex.rootedFamily 2 0) exS exT 3 :=
  hasSequence_succ.mpr ⟨exS_mem, exT₁, ex_exchange,
    hasSequence_succ.mpr ⟨exT₁_mem, exT₂, by unfold Exchange; decide,
      hasSequence_succ.mpr ⟨exT₂_mem, exT, by unfold Exchange; decide,
        hasSequence_zero.mpr ⟨exT_mem, rfl⟩⟩⟩⟩

/-- No two exchanges suffice. The four possible middle sets violate an indegree or a cut. -/
theorem ex_not_two : ¬ HasSequence (ex.rootedFamily 2 0) exS exT 2 := by
  intro h
  obtain ⟨_, U, hSU, hU⟩ := hasSequence_succ.mp h
  obtain ⟨hUF, W, hUW, hW⟩ := hasSequence_succ.mp hU
  obtain ⟨_, rfl⟩ := hasSequence_zero.mp hW
  obtain ⟨a, ha, e, he, rfl⟩ := middle_of_two (by decide) (by decide) hSU hUW
  rw [ex_sdiff.1, mem_insert, mem_singleton] at ha
  rw [ex_sdiff.2, mem_insert, mem_singleton] at he
  rcases ha with rfl | rfl <;> rcases he with rfl | rfl
  · exact absurd (ex.rooted_cut hUF (X := {1, 3, 5, 4}) (by decide) (by decide)) (by decide)
  · exact absurd (ex.rooted_indegree hUF 1) (by decide)
  · exact absurd (ex.rooted_indegree hUF 1) (by decide)
  · exact absurd (ex.rooted_cut hUF (X := {1, 3, 5, 2}) (by decide) (by decide)) (by decide)

/-- Example 1.3: the distance is three although `|S \ T| = |T \ S| = 2`. -/
theorem ex_distance_three : (exS \ exT).card = 2 ∧ (exT \ exS).card = 2 ∧
    IsDistance (ex.rootedFamily 2 0) exS exT 3 := by
  refine ⟨by decide, by decide, ex_sequence, fun l hl => ?_⟩
  have h := HasSequence.card_sdiff_le hl
  have h2 : (exS \ exT).card = 2 := by decide
  by_contra hlt
  obtain rfl : l = 2 := by
    simp only [not_le] at hlt
    omega
  exact ex_not_two hl

/-- The value of Example 1.3 in the vocabulary of the statements. -/
theorem attained_two_three : Attained 2 2 3 :=
  ⟨Fin 6, Fin 12, inferInstance, inferInstance, inferInstance, inferInstance, ex, 0, exS, exS_mem,
    exT, exT_mem, ex_distance_three.1, ex_distance_three.2.2⟩

/-- Two exchanges do not always suffice for `k = 2` and `|S \ T| = 2`. -/
theorem not_within_two_two_two : ¬ Within 2 2 2 :=
  not_within_of_attained attained_two_three (by omega)

/-! ### Parallel arcs and a pair with `|S \ T| = 3` -/

/-- Four parallel arcs from the root to each of two vertices. -/
def par : Multidigraph (Fin 3) (Fin 8) where
  tail := fun _ => 0
  head := ![1, 1, 1, 1, 2, 2, 2, 2]

theorem par_mem (P Q : Finset (Fin 8)) (hPQ : Disjoint P Q)
    (dP : ∀ v, par.indegree P v = if v = 0 then 0 else 1)
    (dQ : ∀ v, par.indegree Q v = if v = 0 then 0 else 1) : P ∪ Q ∈ par.rootedFamily 2 0 := by
  have hh : ∀ a, (![0, 1, 1] : Fin 3 → ℕ) (par.tail a) < (![0, 1, 1] : Fin 3 → ℕ) (par.head a) := by
    decide
  exact mem_rootedFamily_two par 0 P Q ![0, 1, 1] ![0, 1, 1] hPQ (fun a _ => hh a) (fun a _ => hh a)
    dP dQ

theorem par₀ : ({0, 4} ∪ {1, 5} : Finset (Fin 8)) ∈ par.rootedFamily 2 0 :=
  par_mem _ _ (by decide) (by decide) (by decide)

theorem par₁ : ({2, 4} ∪ {1, 5} : Finset (Fin 8)) ∈ par.rootedFamily 2 0 :=
  par_mem _ _ (by decide) (by decide) (by decide)

theorem par₂ : ({2, 4} ∪ {3, 5} : Finset (Fin 8)) ∈ par.rootedFamily 2 0 :=
  par_mem _ _ (by decide) (by decide) (by decide)

theorem par₃ : ({2, 6} ∪ {3, 5} : Finset (Fin 8)) ∈ par.rootedFamily 2 0 :=
  par_mem _ _ (by decide) (by decide) (by decide)

/-- The hypotheses of the statements hold for some pair, and the smallest value occurs. -/
theorem attained_three_three : Attained 2 3 3 := by
  refine ⟨Fin 3, Fin 8, inferInstance, inferInstance, inferInstance, inferInstance, par, 0,
    _, par₀, _, par₃, by decide, ?_, fun l hl => ?_⟩
  · exact hasSequence_succ.mpr ⟨par₀, _, by unfold Exchange; decide,
      hasSequence_succ.mpr ⟨par₁, _, by unfold Exchange; decide,
        hasSequence_succ.mpr ⟨par₂, _, by unfold Exchange; decide,
          hasSequence_zero.mpr ⟨par₃, rfl⟩⟩⟩⟩
  · have h := HasSequence.card_sdiff_le hl
    have : (({0, 4} ∪ {1, 5} : Finset (Fin 8)) \ ({2, 6} ∪ {3, 5})).card = 3 := by decide
    omega

/-- Fewer than three exchanges never suffice. -/
theorem not_within_three_two : ¬ Within 2 3 2 :=
  not_within_of_attained attained_three_three (by omega)

end ArborescencePacking.Sanity
