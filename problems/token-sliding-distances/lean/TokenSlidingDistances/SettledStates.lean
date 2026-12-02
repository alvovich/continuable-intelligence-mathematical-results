import TokenSlidingDistances.HalfGraph

/-! # Searches that settle states in distance order

A search from `S` that settles states in nondecreasing order of exact distance, and settles
every state strictly closer than a settled state, settles at least `2^k - 1` states before the
target of Theorem 2. This applies to Dijkstra's algorithm on full configurations with the
weighted fixed-token edges and to breadth-first search in the elementary slide graph.
-/

namespace TokenSlidingDistances

universe u

variable {V : Type u}

theorem ExactDistance.unique {edge : ℕ → V → V → Prop} {x y : V} {m n : ℕ}
    (hm : ExactDistance edge x y m) (hn : ExactDistance edge x y n) : m = n :=
  le_antisymm (hm.2 n hn.1) (hn.2 m hm.1)

variable [DecidableEq V]

/-- The list `L` records the order in which a search from `S` settles states: distances are
nondecreasing along the list, and once a state is settled every state strictly closer to `S`
is also settled. -/
structure SettlesInDistanceOrder (edge : ℕ → V → V → Prop) (S : V) (L : List V) : Prop where
  mono : ∀ x ∈ L, ∀ y ∈ L, L.idxOf x ≤ L.idxOf y →
    ∀ m n, ExactDistance edge S x m → ExactDistance edge S y n → m ≤ n
  closed : ∀ x ∈ L, ∀ n, ExactDistance edge S x n →
    ∀ y m, ExactDistance edge S y m → m < n → y ∈ L

/-- Every state strictly closer than a settled target is settled before it. -/
theorem card_closer_le_idxOf {edge : ℕ → V → V → Prop} {S T : V} {L : List V}
    (hL : SettlesInDistanceOrder edge S L) (hT : T ∈ L) {d : ℕ}
    (hd : ExactDistance edge S T d) (C : Finset V)
    (hC : ∀ y ∈ C, ∃ m < d, ExactDistance edge S y m) : C.card ≤ L.idxOf T := by
  have hsub : C ⊆ (L.take (L.idxOf T)).toFinset := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := hC y hy
    have hyL : y ∈ L := hL.closed T hT d hd y m hym hm
    have hlt : L.idxOf y < L.idxOf T := by
      by_contra hge
      have h := hL.mono T hT y hyL (le_of_not_gt hge) d m hd hym
      omega
    have hyl : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hyL
    rw [List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨L.idxOf y, by simp [List.length_take, hlt, hyl], ?_⟩
    rw [List.getElem_take]
    exact List.getElem_idxOf hyl
  calc C.card ≤ (L.take (L.idxOf T)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L.take (L.idxOf T)).length := List.toFinset_card_le _
    _ ≤ L.idxOf T := List.length_take_le _ _

/-- Breadth-first search in the elementary slide graph settles at least `2^k - 1` states
before the target of Theorem 2. -/
theorem elementary_search_settles {k : ℕ} {L : List (Finset (Vertex (2 * k)))}
    (hL : SettlesInDistanceOrder (Slide (halfGraph (2 * k))) (start k) L)
    (hT : configuration k (fun _ => false) ∈ L) :
    2 ^ k - 1 ≤ L.idxOf (configuration k (fun _ => false)) := by
  obtain ⟨C, hC, hcl⟩ := exponential_closer_states k
  rw [← hC]
  exact card_closer_le_idxOf hL hT (target_distance k) C hcl

/-- Dijkstra's algorithm on full configurations with the weighted fixed-token edges settles at
least `2^k - 1` states before the target of Theorem 2. -/
theorem weighted_search_settles {k : ℕ} {L : List (Finset (Vertex (2 * k)))}
    (hL : SettlesInDistanceOrder (ReducedMacro (halfGraph (2 * k))) (start k) L)
    (hT : configuration k (fun _ => false) ∈ L) :
    2 ^ k - 1 ≤ L.idxOf (configuration k (fun _ => false)) := by
  obtain ⟨C, hC, hcl⟩ := exponential_closer_states k
  rw [← hC]
  refine card_closer_le_idxOf hL hT ((reduced_weighted_distance_iff _).mpr (target_distance k))
    C fun y hy => ?_
  obtain ⟨m, hm, hd⟩ := hcl y hy
  exact ⟨m, hm, (reduced_weighted_distance_iff _).mpr hd⟩

end TokenSlidingDistances
