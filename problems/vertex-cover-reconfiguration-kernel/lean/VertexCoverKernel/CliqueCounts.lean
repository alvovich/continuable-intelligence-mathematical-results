import VertexCoverKernel.SubdividedClique

/-! # Exact vertex and endpoint counts of the subdivided-clique example -/

namespace VertexCoverKernel.SubdividedClique

open Finset

variable {V : Type*}

open scoped Sym2 in
def pairEdge (x y : V) (h : x ≠ y) : Edge V :=
  ⟨s(x, y), fun hd => h (Sym2.mk_isDiag_iff.mp hd)⟩

theorem pairEdge_left (x y : V) (h : x ≠ y) : x ∈ (pairEdge x y h).val := by
  simp [pairEdge, Sym2.mem_iff]

theorem pairEdge_right (x y : V) (h : x ≠ y) : y ∈ (pairEdge x y h).val := by
  simp [pairEdge, Sym2.mem_iff]

theorem pairEdge_injective (a : V) {v w : V} (hv : v ≠ a) (hw : w ≠ a)
    (h : pairEdge a v hv.symm = pairEdge a w hw.symm) : v = w := by
  have p := congrArg Subtype.val h
  simp only [pairEdge] at p
  rcases (Sym2.mk_eq_mk_iff (p := (a, v)) (q := (a, w))).mp p with eq | eq
  · exact congrArg Prod.snd eq
  · exact False.elim (hw (congrArg Prod.fst eq).symm)

theorem distinct_neighborhoods (x y : Edge V)
    (h : ∀ v : Site V, (graph V).Adj (Sum.inr x) v ↔ (graph V).Adj (Sum.inr y) v) :
    x = y := by
  classical
  obtain ⟨p, hp, q, hq, hn⟩ := one_lt_card.mp
    (by rw [Sym2.card_toFinset_of_not_isDiag _ x.property]; decide :
      1 < x.val.toFinset.card)
  apply Subtype.ext
  exact Sym2.eq_of_ne_mem hn (Sym2.mem_toFinset.mp hp) (Sym2.mem_toFinset.mp hq)
    ((h (.inl p)).mp (Sym2.mem_toFinset.mp hp)) ((h (.inl q)).mp (Sym2.mem_toFinset.mp hq))

theorem at_least_two_neighbors [Fintype V] (h : 5 ≤ Fintype.card V) (x : Site V) :
    ∃ a b, a ≠ b ∧ (graph V).Adj x a ∧ (graph V).Adj x b := by
  classical
  cases x with
  | inl a =>
    have hc : 1 < (univ.erase a).card := by
      rw [card_erase_of_mem (mem_univ a), card_univ]
      omega
    obtain ⟨u, hu, v, hv, hn⟩ := one_lt_card.mp hc
    have hu' := (mem_erase.mp hu).1
    have hv' := (mem_erase.mp hv).1
    refine ⟨.inr (pairEdge a u hu'.symm), .inr (pairEdge a v hv'.symm), ?_,
      pairEdge_left _ _ _, pairEdge_left _ _ _⟩
    exact fun eq => hn (pairEdge_injective a hu' hv' (Sum.inr.inj eq))
  | inr e =>
    obtain ⟨p, hp, q, hq, hn⟩ := one_lt_card.mp
      (by rw [Sym2.card_toFinset_of_not_isDiag _ e.property]; decide :
        1 < e.val.toFinset.card)
    exact ⟨.inl p, .inl q, fun e => hn (Sum.inl.inj e),
      Sym2.mem_toFinset.mp hp, Sym2.mem_toFinset.mp hq⟩

variable [Fintype V] [DecidableEq V]

theorem incidentEdges_card (a : V) :
    (univ.filter fun e : Edge V => a ∈ e.val).card = Fintype.card V - 1 := by
  classical
  rw [← card_univ, ← card_erase_of_mem (mem_univ a)]
  symm
  refine card_bij (fun v hv => pairEdge a v (mem_erase.mp hv).1.symm) (fun v hv => ?_)
    (fun u hu v hv eq => pairEdge_injective a (mem_erase.mp hu).1 (mem_erase.mp hv).1 eq) ?_
  · exact mem_filter.mpr ⟨mem_univ _, pairEdge_left _ _ _⟩
  · intro e he
    have hx := (mem_filter.mp he).2
    let v := Sym2.Mem.other hx
    have hv : v ≠ a := Sym2.other_ne e.property hx
    refine ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, ?_⟩
    exact Subtype.ext (Sym2.other_spec hx)

theorem cover_card (a : V) : (cover a).card = 2 * (Fintype.card V - 1) := by
  classical
  let L : Finset (Site V) := (univ.erase a).map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (Site V) := (univ.filter fun e : Edge V => a ∈ e.val).map
    ⟨Sum.inr, Sum.inr_injective⟩
  have eq : cover a = L ∪ R := by
    ext x
    cases x <;> simp [L, R]
  have hdis : Disjoint L R := by
    simp [L, R, disjoint_left]
  rw [eq, card_union_of_disjoint hdis]
  change ((univ.erase a).map _).card + ((univ.filter fun e : Edge V => a ∈ e.val).map _).card = _
  rw [card_map, card_map, card_erase_of_mem (mem_univ a), card_univ, incidentEdges_card, two_mul]

theorem head_card (a b : V) (h : a ≠ b) : (head a b).card = Fintype.card V - 2 := by
  classical
  have eq : head a b = ((univ.erase a).erase b).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    cases x <;> simp [and_comm]
  rw [eq, card_map, card_erase_of_mem (by simp [h.symm]), card_erase_of_mem (mem_univ a),
    card_univ]
  omega

end VertexCoverKernel.SubdividedClique
