import SubdividedTrees.Main

/-!
# The objects

For a tree `G` with a vertex `r` the graph `subdivided G r` is a tree with `2 |V| + 1` vertices, the
neighbours of `r` are the edges of `G` at `r` and the two leaves, and `r` has degree at least four
if it has two neighbours in `G`.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset

section Coded

variable {t : ℕ} {par : ℕ → ℕ}

theorem adj_succ (k : Fin t) :
    (coded t par).Adj (Sum.inl k.succ) (Sum.inr (Sum.inl k)) := by
  rw [coded, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inl (by simp))⟩

theorem adj_par (hpar : ∀ k, par k ≤ k) (k : Fin t) :
    (coded t par).Adj (Sum.inl ⟨par k, by have := hpar k; omega⟩) (Sum.inr (Sum.inl k)) := by
  rw [coded, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr rfl)⟩

theorem adj_leaf (b : Fin 2) :
    (coded t par).Adj (Sum.inl 0) (Sum.inr (Sum.inr b)) := by
  rw [coded, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (by simp [codeLink])⟩

theorem adj_cases (hpar : ∀ k, par k ≤ k) {u v : Code t} (h : (coded t par).Adj u v) :
    (∃ k : Fin t, s(u, v) = s(Sum.inl k.succ, Sum.inr (Sum.inl k))) ∨
      (∃ k : Fin t, s(u, v) =
        s(Sum.inl ⟨par k, by have := hpar k; omega⟩, Sum.inr (Sum.inl k))) ∨
      ∃ b : Fin 2, s(u, v) = s(Sum.inl 0, Sum.inr (Sum.inr b)) := by
  have key : ∀ u v : Code t, codeLink t par u v →
      (∃ k : Fin t, s(u, v) = s(Sum.inl k.succ, Sum.inr (Sum.inl k))) ∨
      (∃ k : Fin t, s(u, v) =
        s(Sum.inl ⟨par k, by have := hpar k; omega⟩, Sum.inr (Sum.inl k))) ∨
      ∃ b : Fin 2, s(u, v) = s(Sum.inl 0, Sum.inr (Sum.inr b)) := by
    rintro (w | x) (w' | (k | b)) hl
    · exact hl.elim
    · rcases hl with hl | hl
      · have e : w = k.succ := Fin.ext (by simpa using hl)
        exact Or.inl ⟨k, by rw [e]⟩
      · have e : w = ⟨par k, by have := hpar k; omega⟩ := Fin.ext hl
        exact Or.inr (Or.inl ⟨k, by rw [e]⟩)
    · have e : w = 0 := Fin.ext hl
      exact Or.inr (Or.inr ⟨b, by rw [e]⟩)
    · exact hl.elim
    · exact hl.elim
    · exact hl.elim
  rw [coded, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact key u v h
  · have := key v u h
    rwa [Sym2.eq_swap] at this

/-- The coded graph is connected. -/
theorem connected_coded (hpar : ∀ k, par k ≤ k) : (coded t par).Connected := by
  have hreach : ∀ m (hm : m < t + 1),
      (coded t par).Reachable (Sum.inl 0) (Sum.inl ⟨m, hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact SimpleGraph.Reachable.refl _
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hk : k < t := by omega
        have h1 := ih (par k) (by have := hpar k; omega) (by have := hpar k; omega)
        exact (h1.trans (adj_par hpar ⟨k, hk⟩).reachable).trans (adj_succ ⟨k, hk⟩).symm.reachable
  have hall : ∀ v : Code t, (coded t par).Reachable (Sum.inl 0) v := by
    rintro (⟨m, hm⟩ | (k | b))
    · exact hreach m hm
    · exact (hreach _ k.succ.2).trans (adj_succ k).reachable
    · exact (adj_leaf b).reachable
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- The coded graph is a tree. -/
theorem isTree_coded (hpar : ∀ k, par k ≤ k) : (coded t par).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_coded hpar, le_antisymm ?_ ?_⟩
  · set F : (Fin t × Bool) ⊕ Fin 2 → Sym2 (Code t) := fun x => match x with
      | Sum.inl (k, true) => s(Sum.inl k.succ, Sum.inr (Sum.inl k))
      | Sum.inl (k, false) => s(Sum.inl ⟨par k, by have := hpar k; omega⟩, Sum.inr (Sum.inl k))
      | Sum.inr b => s(Sum.inl 0, Sum.inr (Sum.inr b)) with hF
    have hsub : (coded t par).edgeSet ⊆ Set.range F := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        intro he
        rcases adj_cases hpar ((SimpleGraph.mem_edgeSet _).1 he) with ⟨k, h⟩ | ⟨k, h⟩ | ⟨b, h⟩
        · exact ⟨Sum.inl (k, true), h.symm⟩
        · exact ⟨Sum.inl (k, false), h.symm⟩
        · exact ⟨Sum.inr b, h.symm⟩
    have h1 : Nat.card (coded t par).edgeSet ≤ Nat.card (Set.range F) :=
      Nat.card_mono (Set.toFinite _) hsub
    have h2 : Nat.card (Set.range F) ≤ Nat.card ((Fin t × Bool) ⊕ Fin 2) :=
      Finite.card_range_le F
    have h3 : Nat.card ((Fin t × Bool) ⊕ Fin 2) = t * 2 + 2 := by
      simp [Nat.card_eq_fintype_card]
    have h4 : Nat.card (Code t) = 2 * t + 3 := by
      rw [Nat.card_eq_fintype_card, card_code]
    omega
  · exact (connected_coded hpar).card_vert_le_card_edgeSet_add_one

end Coded

variable {V : Type*} {G : SimpleGraph V}

/-- The subdivided graph is a tree with `2 |V| + 1` vertices. -/
theorem isTree_subdivided [Fintype V] [Fintype G.edgeSet] (hG : G.IsTree) (r : V) :
    (subdivided G r).IsTree ∧ Fintype.card (Vertex G) = 2 * Fintype.card V + 1 := by
  obtain ⟨t, par, hpar, e, edge, ht, he, hedge⟩ := exists_code hG r
  subst he
  have φ : coded t par ≃g subdivided G (e 0) :=
    ⟨rename e edge, fun {u v} => (rename_adj hpar e edge hedge u v).symm⟩
  have h1 : (coded t par).IsTree := isTree_coded hpar
  refine ⟨⟨φ.connected_iff.1 h1.1, φ.isAcyclic_iff.1 h1.2⟩, ?_⟩
  rw [← Fintype.card_congr (rename e edge), card_code, ht]
  ring

/-- The neighbours of `r` in the subdivided graph. -/
theorem adj_root (r : V) (v : Vertex G) : (subdivided G r).Adj (Sum.inl r) v ↔
    (∃ e : G.edgeSet, r ∈ (e : Sym2 V) ∧ v = Sum.inr (Sum.inl e)) ∨
      ∃ b : Fin 2, v = Sum.inr (Sum.inr b) := by
  rw [subdivided, SimpleGraph.fromRel_adj]
  rcases v with w | (e | b)
  · simp [link]
  · simp [link]
  · simp [link]

/-- The vertex `r` has at least four neighbours if it has two neighbours in `G`. -/
theorem four_neighbours {r a b : V} (hab : a ≠ b) (ha : G.Adj r a) (hb : G.Adj r b) :
    ∃ s : Finset (Vertex G), #s = 4 ∧ ∀ v ∈ s, (subdivided G r).Adj (Sum.inl r) v := by
  classical
  have hne : (⟨s(r, a), (SimpleGraph.mem_edgeSet _).2 ha⟩ : G.edgeSet) ≠
      ⟨s(r, b), (SimpleGraph.mem_edgeSet _).2 hb⟩ := by
    intro h
    exact hab (Sym2.congr_right.1 (congrArg Subtype.val h))
  refine ⟨{Sum.inr (Sum.inl ⟨s(r, a), (SimpleGraph.mem_edgeSet _).2 ha⟩),
    Sum.inr (Sum.inl ⟨s(r, b), (SimpleGraph.mem_edgeSet _).2 hb⟩),
    Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)}, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp
    · simp
    · simpa using fun h => hne (Subtype.ext h)
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rw [adj_root]
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, Sym2.mem_mk_left _ _, rfl⟩
    · exact Or.inl ⟨_, Sym2.mem_mk_left _ _, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩

/-- The hypotheses of `Statement` hold for a path with three vertices. -/
theorem main_witness : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : Fintype G.edgeSet)
    (_ : V) (_ : G.IsTree) (_ : 3 ≤ Fintype.card V), True := by
  classical
  refine ⟨Code 0, inferInstance, coded 0 fun _ => 0, inferInstance, Sum.inl 0,
    isTree_coded fun _ => Nat.zero_le _, ?_, trivial⟩
  rw [card_code]

end SubdividedTrees
