import DoubleTreeMinors.TreeBagSplit

/-! # The bag partition is obtained from the actual disconnected host side -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
variable [Fintype V] [Fintype I]
variable (D : TreeBags G T) {x y : I}

private theorem here_on_side (v : V) (h : v ∈ D.bag x) : v ∈ D.halfHost x y :=
  D.mem_halfHost.mpr ⟨x, mem_halfIndices.mpr .rfl, h⟩

private theorem small_side_subset {z : I} (edge : T.Adj x y) (other : T.Adj x z)
    (neq : z ≠ y) : D.halfHost z x ⊆ D.halfHost x y := by
  intro v hv
  obtain ⟨i, hi, bag⟩ := D.mem_halfHost.mp hv
  exact D.mem_halfHost.mpr ⟨i, D.branch_subset_opposite edge other neq hi, bag⟩

omit [Fintype V] in
private theorem component_eq_of_walk {R : Finset V} {u v : V} (p : WalkIn G R u v)
    (hu : u ∈ R) (hv : v ∈ R) :
    (G.induce (R : Set V)).connectedComponentMk ⟨u, hu⟩ =
      (G.induce (R : Set V)).connectedComponentMk ⟨v, hv⟩ := by
  obtain ⟨q, hq⟩ := p
  apply ConnectedComponent.sound
  exact ⟨(q.induce (R : Set V) hq).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- A proper disconnected side splits the bag according to its actual connected components. -/
theorem split_of_disconnected_side (connected : G.Connected)
    (edge : T.Adj x y) (some : (D.halfHost x y).Nonempty)
    (disconnected : ¬ (G.induce (D.halfHost x y : Set V)).Connected)
    (childConn : ∀ z, T.Adj x z → z ≠ y → (G.induce (D.halfHost z x : Set V)).Connected) :
    ∃ (assign : BranchAssign T x y (G.induce (D.halfHost x y : Set V)).ConnectedComponent)
      (piece : (G.induce (D.halfHost x y : Set V)).ConnectedComponent → Finset V),
      D.BagSplit assign piece ∧ ∀ c, (piece c).card < (D.bag x).card := by
  classical
  let H := D.halfHost x y
  let GH := G.induce (H : Set V)
  let tag (v : V) (hv : v ∈ H) := GH.connectedComponentMk ⟨v, hv⟩
  let piece (c : GH.ConnectedComponent) :=
    (D.bag x).filter fun v => ∃ hv : v ∈ H, tag v hv = c
  have memPiece (c : GH.ConnectedComponent) (v : V) :
      v ∈ piece c ↔ v ∈ D.bag x ∧ ∃ hv : v ∈ H, tag v hv = c := by simp [piece]
  have nonrepeat (c : GH.ConnectedComponent) : ∃ d : GH.ConnectedComponent, d ≠ c := by
    by_contra! h
    have hS : Subsingleton GH.ConnectedComponent := ⟨fun a b => (h a).trans (h b).symm⟩
    have yes : GH.Connected := by
      apply (SimpleGraph.connected_iff _).mpr
      refine ⟨fun u v => ConnectedComponent.exact (Subsingleton.elim _ _), ?_⟩
      obtain ⟨u, hu⟩ := some
      exact ⟨⟨u, hu⟩⟩
    exact disconnected yes
  have hProper : H ≠ univ := by
    intro eq
    apply disconnected
    have hReg : RegionConnected G (univ : Finset V) := by
      obtain ⟨v⟩ := connected.nonempty
      refine ⟨⟨v, mem_univ v⟩, ?_⟩
      intro u _ v _
      obtain ⟨p⟩ := connected.preconnected u v
      exact ⟨p, fun z _ => mem_univ z⟩
    exact (eq.symm ▸ hReg).induce_connected
  have hostRight : ∃ v : V, v ∉ H := by
    by_contra! all
    exact hProper (eq_univ_of_forall all)
  have nonempty_piece (c : GH.ConnectedComponent) : (piece c).Nonempty := by
    obtain ⟨a, ha⟩ := c.exists_rep
    obtain ⟨q, hq⟩ := hostRight
    obtain ⟨p⟩ := connected.preconnected a.val q
    have old : WalkIn G (univ \ (∅ : Finset V)) a.val q :=
      ⟨p, fun z _ => by simp⟩
    have hm (v : V) :
        v ∈ H ↔ v ∈ (univ : Finset V) ∧ v ∉ Hᶜ ∧ v ∉ (∅ : Finset V) := by simp
    obtain ⟨u, outside, path, hOut, actual⟩ := ForkWitness.bridge_leaving hm old
      (.nil a.property) (mem_compl.mpr hq)
    obtain ⟨p, hp⟩ := path
    have hu : u ∈ H := hp _ p.end_mem_support
    let sext := D.hostSeparation x y
    have rb : outside ∈ (D.halfHost y x) :=
      (D.halfHost_covers x y outside).resolve_left (mem_compl.mp hOut)
    have ur : u ∈ D.halfHost y x := by
      by_contra h
      exact sext.noncross hu h rb (mem_compl.mp hOut) actual
    have middle : u ∈ sext.middle := mem_inter.mpr ⟨hu, ur⟩
    rw [show sext.middle = D.bag x ∩ D.bag y from D.hostSeparation_middle edge] at middle
    have eq := component_eq_of_walk (show WalkIn G H a.val u from ⟨p, hp⟩) a.property hu
    exact ⟨u, (memPiece _ _).mpr ⟨(mem_inter.mp middle).1, hu, eq.symm.trans ha⟩⟩
  have anchors (z : {z : I // T.Adj x z ∧ z ≠ y}) :
      ∃ v, v ∈ D.halfHost z.val x := (RegionConnected.from_induce (childConn z.val
          z.property.1 z.property.2)).1
  let anchor (z : {z : I // T.Adj x z ∧ z ≠ y}) := Classical.choose (anchors z)
  have anchor_mem (z : {z : I // T.Adj x z ∧ z ≠ y}) :
      anchor z ∈ D.halfHost z.val x := Classical.choose_spec (anchors z)
  have sub (z : {z : I // T.Adj x z ∧ z ≠ y}) : D.halfHost z.val x ⊆ H :=
    D.small_side_subset edge z.property.1 z.property.2
  let assign : BranchAssign T x y GH.ConnectedComponent :=
    fun z => tag (anchor z) (sub z (anchor_mem z))
  refine ⟨assign, piece, ?_, ?_⟩
  · exact {
      subset := fun c _ hv => ((memPiece c _).mp hv).1
      unique := fun v hv => by
        have hH := D.here_on_side (y := y) v hv
        refine ⟨tag v hH, (memPiece _ _).mpr ⟨hv, hH, rfl⟩, fun c hc => ?_⟩
        obtain ⟨hw, eq⟩ := ((memPiece _ _).mp hc).2
        exact eq.symm
      edge := by
        intro u v hu hv adj
        have h1 := D.here_on_side (y := y) u hu
        have h2 := D.here_on_side (y := y) v hv
        have same : tag u h1 = tag v h2 :=
          ConnectedComponent.connectedComponentMk_eq_of_adj (show GH.Adj ⟨u, h1⟩ ⟨v, h2⟩ from adj)
        exact ⟨tag u h1, (memPiece _ _).mpr ⟨hu, h1, rfl⟩,
          (memPiece _ _).mpr ⟨hv, h2, same.symm⟩⟩
      attach := by
        intro z v hv hz
        have hSide : v ∈ D.halfHost z.val x := D.mem_halfHost.mpr
          ⟨z.val, mem_halfIndices.mpr .rfl, hz⟩
        have conn := RegionConnected.from_induce (childConn z.val z.property.1 z.property.2)
        have w := conn.2 v hSide (anchor z) (anchor_mem z)
        have same : tag v (sub z hSide) = assign z :=
          component_eq_of_walk (w.mono (sub z)) (sub z hSide) (sub z (anchor_mem z))
        exact (memPiece _ _).mpr ⟨hv, _, same⟩
    }
  · intro c
    obtain ⟨d, neq⟩ := nonrepeat c
    obtain ⟨v, hv⟩ := nonempty_piece d
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun u hu => ((memPiece c u).mp hu).1, fun equal => ?_⟩
    obtain ⟨_, _, rc⟩ := (memPiece d v).mp hv
    have hc := (memPiece c v).mp (equal.symm ▸ ((memPiece d v).mp hv).1)
    obtain ⟨_, cmp⟩ := hc.2
    exact neq (rc.symm.trans cmp)

end DoubleTreeMinors.TreeBags
