import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases

/-! # The positive semidefinite TAR graph of the gem -/

namespace PSDTAR

section Forcing

variable {V : Type*}

/-- The graph induced by the vertices outside the current blue set. -/
def whiteGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph {v : V // v ∉ S} :=
  G.induce {v | v ∉ S}

/-- A blue vertex can force the unique neighbor it has in a white component. -/
structure CanForce (G : SimpleGraph V) (S : Finset V) (u w : V) : Prop where
  blue : u ∈ S
  white : w ∉ S
  adj : G.Adj u w
  unique : ∀ {z : V} (hz : z ∉ S),
    (whiteGraph G S).Reachable ⟨w, white⟩ ⟨z, hz⟩ → G.Adj u z → z = w

variable {G : SimpleGraph V} {S T : Finset V} {u w : V}

theorem CanForce.mono (h : CanForce G S u w) (hST : S ⊆ T) (hw : w ∉ T) :
    CanForce G T u w := by
  refine ⟨hST h.blue, hw, h.adj, fun hz hr ha => ?_⟩
  let inclusion : whiteGraph G T →g whiteGraph G S :=
    { toFun := fun z => ⟨z.1, fun hz => z.2 (hST hz)⟩
      map_rel' := fun h' => h' }
  exact h.unique (fun hzS => hz (hST hzS)) (hr.map inclusion) ha

/-- A forward-closed region of the white graph certifies a force. -/
theorem force_of_region (C : Finset V) (hu : u ∈ S) (hw : w ∉ S)
    (ha : G.Adj u w) (hwC : w ∈ C)
    (closed : ∀ {x y : V}, x ∈ C → y ∉ S → G.Adj x y → y ∈ C)
    (unique : ∀ {z : V}, z ∈ C → G.Adj u z → z = w) : CanForce G S u w := by
  refine ⟨hu, hw, ha, fun hz hr huz => unique ?_ huz⟩
  have stays {a b : {v : V // v ∉ S}}
      (hab : Relation.ReflTransGen (whiteGraph G S).Adj a b) (haC : a.1 ∈ C) : b.1 ∈ C := by
    induction hab with
    | refl => exact haC
    | @tail b c _ hadj ih => exact closed ih c.2 hadj
  exact stays ((SimpleGraph.reachable_iff_reflTransGen ..).mp hr) hwC

variable [Fintype V] [DecidableEq V]

/-- A PSD forcing set admits a finite sequence of forces ending with all vertices blue. -/
inductive Forces (G : SimpleGraph V) : Finset V → Prop where
  | complete : Forces G Finset.univ
  | step {S : Finset V} {u w : V} : CanForce G S u w → Forces G (insert w S) → Forces G S

theorem Forces.mono (h : Forces G S) (hST : S ⊆ T) : Forces G T := by
  induction h generalizing T with
  | complete =>
    have heq := Finset.univ_subset_iff.mp hST
    exact heq ▸ .complete
  | @step S u w h _ ih =>
    by_cases hw : w ∈ T
    · exact ih (Finset.insert_subset_iff.mpr ⟨hw, hST⟩)
    · exact .step (h.mono hST hw) (ih (Finset.insert_subset_insert w hST))

/-- A terminal superset of a PSD forcing set must be the full vertex set. -/
theorem Forces.terminal_superset_eq_univ (h : Forces G S) (hST : S ⊆ T)
    (terminal : ∀ u w, ¬ CanForce G T u w) : T = Finset.univ := by
  cases h.mono hST with
  | complete => rfl
  | step hforce _ => exact (terminal _ _ hforce).elim

/-- Connected white vertices with two white neighbors for each blue vertex cannot force. -/
theorem not_forces_of_two_neighbors
    (proper : S ≠ Finset.univ)
    (connected : ∀ (x y : {v : V // v ∉ S}), (whiteGraph G S).Reachable x y)
    (neighbors : ∀ u ∈ S, ∃ x y, x ∉ S ∧ y ∉ S ∧ G.Adj u x ∧ G.Adj u y ∧ x ≠ y) :
    ¬ Forces G S := by
  intro h
  cases h with
  | complete => exact proper rfl
  | step hforce _ =>
    obtain ⟨x, y, hx, hy, hux, huy, hne⟩ := neighbors _ hforce.blue
    exact hne ((hforce.unique hx (connected _ _) hux).trans
      (hforce.unique hy (connected _ _) huy).symm)

end Forcing

abbrev Vertex := Fin 5

/-- The gem with hub 0 and path 4, 1, 2, 3. -/
def gem : SimpleGraph Vertex where
  Adj u v := u ≠ v ∧
    (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2) ∨
      (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨ (u = 2 ∧ v = 3) ∨ (v = 2 ∧ u = 3))
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance gemDecidableAdj : DecidableRel gem.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem white_edge {S : Finset Vertex} {u v : Vertex}
    (hu : u ∉ S) (hv : v ∉ S) (h : gem.Adj u v) :
    (whiteGraph gem S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable h

private theorem hub_connected {S : Finset Vertex} (h0 : 0 ∉ S)
    (u v : {v : Vertex // v ∉ S}) : (whiteGraph gem S).Reachable u v := by
  have toHub (x : {v : Vertex // v ∉ S}) :
      (whiteGraph gem S).Reachable x ⟨0, h0⟩ := by
    by_cases hx : x.1 = 0
    · have h : x = ⟨0, h0⟩ := Subtype.ext hx
      rw [h]
    · exact white_edge x.2 h0 ⟨hx, Or.inr (Or.inl rfl)⟩
  exact (toHub u).trans (toHub v).symm

private theorem path_connected (u v : {v : Vertex // v ∉ ({0} : Finset Vertex)}) :
    (whiteGraph gem {0}).Reachable u v := by
  have toOne (x : {v : Vertex // v ∉ ({0} : Finset Vertex)}) :
      (whiteGraph gem {0}).Reachable x ⟨1, by decide⟩ := by
    obtain ⟨x, hx⟩ := x
    fin_cases x
    · exact (hx (by decide)).elim
    · exact .rfl
    · exact white_edge hx (by decide) (by decide)
    · exact (white_edge hx (by decide) (show gem.Adj 3 2 by decide)).trans
        (white_edge (by decide) (by decide) (show gem.Adj 2 1 by decide))
    · exact white_edge hx (by decide) (by decide)
  exact (toOne u).trans (toOne v).symm

/-- The five maximal stalled colorings of the gem. -/
theorem gem_stalled :
    ¬ Forces gem {0} ∧ ¬ Forces gem {1, 2} ∧ ¬ Forces gem {1, 3} ∧
      ¬ Forces gem {2, 4} ∧ ¬ Forces gem {3, 4} := by
  refine ⟨not_forces_of_two_neighbors (by decide) path_connected ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have heq : u = 0 := Finset.mem_singleton.mp hu
    subst u
    exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
  · refine not_forces_of_two_neighbors (by decide) (hub_connected (by decide)) ?_
    intro u hu
    rcases (by simpa using hu : u = 1 ∨ u = 2) with rfl | rfl
    · exact ⟨0, 4, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
  · refine not_forces_of_two_neighbors (by decide) (hub_connected (by decide)) ?_
    intro u hu
    rcases (by simpa using hu : u = 1 ∨ u = 3) with rfl | rfl
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
  · refine not_forces_of_two_neighbors (by decide) (hub_connected (by decide)) ?_
    intro u hu
    rcases (by simpa using hu : u = 2 ∨ u = 4) with rfl | rfl
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
  · refine not_forces_of_two_neighbors (by decide) (hub_connected (by decide)) ?_
    intro u hu
    rcases (by simpa using hu : u = 3 ∨ u = 4) with rfl | rfl
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩


private theorem checked_force (S C : Finset Vertex) (u w : Vertex)
    (hu : u ∈ S) (hw : w ∉ S) (ha : gem.Adj u w) (hwC : w ∈ C)
    (closed : ∀ x y : Vertex, x ∈ C → y ∉ S → gem.Adj x y → y ∈ C)
    (unique : ∀ z : Vertex, z ∈ C → gem.Adj u z → z = w) : CanForce gem S u w :=
  force_of_region C hu hw ha hwC (closed _ _) (unique _)

/-- The six minimal PSD forcing sets, with explicit chronologies. -/
theorem gem_forcing_pairs :
    Forces gem {0, 1} ∧ Forces gem {0, 2} ∧ Forces gem {0, 3} ∧
      Forces gem {0, 4} ∧ Forces gem {1, 4} ∧ Forces gem {2, 3} := by
  have h012 : Forces gem {0, 1, 2} := by
    apply Forces.step (checked_force {0, 1, 2} {3} 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    apply Forces.step (checked_force {3, 0, 1, 2} {4} 0 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show (Finset.univ : Finset Vertex) = insert 4 {3, 0, 1, 2} by decide) ▸ .complete
  have h023 : Forces gem {0, 2, 3} := by
    apply Forces.step (checked_force {0, 2, 3} {1, 4} 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    apply Forces.step (checked_force {1, 0, 2, 3} {4} 0 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show (Finset.univ : Finset Vertex) = insert 4 {1, 0, 2, 3} by decide) ▸ .complete
  have h014 : Forces gem {0, 1, 4} := by
    apply Forces.step (checked_force {0, 1, 4} {2, 3} 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    apply Forces.step (checked_force {2, 0, 1, 4} {3} 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show (Finset.univ : Finset Vertex) = insert 3 {2, 0, 1, 4} by decide) ▸ .complete
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Forces.step (checked_force {0, 1} {2, 3} 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show ({0, 1, 2} : Finset Vertex) = {2, 0, 1} by decide) ▸ h012
  · apply Forces.step (checked_force {0, 2} {1, 4} 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show ({0, 1, 2} : Finset Vertex) = {1, 0, 2} by decide) ▸ h012
  · apply Forces.step (checked_force {0, 3} {1, 2, 4} 3 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show ({0, 2, 3} : Finset Vertex) = {2, 0, 3} by decide) ▸ h023
  · apply Forces.step (checked_force {0, 4} {1, 2, 3} 4 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (show ({0, 1, 4} : Finset Vertex) = {1, 0, 4} by decide) ▸ h014
  · exact .step (checked_force {1, 4} {0, 2, 3} 4 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h014
  · exact .step (checked_force {2, 3} {0, 1, 4} 3 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h023

private theorem pair_subset {S : Finset Vertex} {u v : Vertex} (hu : u ∈ S) (hv : v ∈ S) :
    {u, v} ⊆ S :=
  Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩

/-- A PSD forcing set of the gem is precisely a superset of one of the six pairs. -/
theorem gem_forces_iff (S : Finset Vertex) :
    Forces gem S ↔ ({0, 1} : Finset Vertex) ⊆ S ∨ ({0, 2} : Finset Vertex) ⊆ S ∨
      ({0, 3} : Finset Vertex) ⊆ S ∨ ({0, 4} : Finset Vertex) ⊆ S ∨
      ({1, 4} : Finset Vertex) ⊆ S ∨ ({2, 3} : Finset Vertex) ⊆ S := by
  obtain ⟨f01, f02, f03, f04, f14, f23⟩ := gem_forcing_pairs
  refine ⟨?_, ?_⟩
  · intro h
    by_contra hnone
    push Not at hnone
    obtain ⟨h01, h02, h03, h04, h14, h23⟩ := hnone
    obtain ⟨n0, n12, n13, n24, n34⟩ := gem_stalled
    by_cases h0 : 0 ∈ S
    · apply n0 (h.mono ?_)
      intro x hx
      fin_cases x
      · exact Finset.mem_singleton_self _
      · exact (h01 (pair_subset h0 hx)).elim
      · exact (h02 (pair_subset h0 hx)).elim
      · exact (h03 (pair_subset h0 hx)).elim
      · exact (h04 (pair_subset h0 hx)).elim
    · by_cases h1 : 1 ∈ S
      · have h4 : 4 ∉ S := fun h4 => h14 (pair_subset h1 h4)
        by_cases h2 : 2 ∈ S
        · have h3 : 3 ∉ S := fun h3 => h23 (pair_subset h2 h3)
          apply n12 (h.mono ?_)
          intro x hx
          fin_cases x <;> first | decide | exact (h0 hx).elim | exact (h3 hx).elim |
            exact (h4 hx).elim
        · apply n13 (h.mono ?_)
          intro x hx
          fin_cases x <;> first | decide | exact (h0 hx).elim | exact (h2 hx).elim |
            exact (h4 hx).elim
      · by_cases h2 : 2 ∈ S
        · have h3 : 3 ∉ S := fun h3 => h23 (pair_subset h2 h3)
          apply n24 (h.mono ?_)
          intro x hx
          fin_cases x <;> first | decide | exact (h0 hx).elim | exact (h1 hx).elim |
            exact (h3 hx).elim
        · apply n34 (h.mono ?_)
          intro x hx
          fin_cases x <;> first | decide | exact (h0 hx).elim | exact (h1 hx).elim |
            exact (h2 hx).elim
  · rintro (h | h | h | h | h | h)
    · exact f01.mono h
    · exact f02.mono h
    · exact f03.mono h
    · exact f04.mono h
    · exact f14.mono h
    · exact f23.mono h


/-- The inclusion-minimal forcing sets of the gem are exactly the six pairs. -/
theorem gem_minimal_iff (S : Finset Vertex) :
    (Forces gem S ∧ ∀ T ⊆ S, Forces gem T → S = T) ↔
      S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {0, 4} ∨ S = {1, 4} ∨ S = {2, 3} := by
  obtain ⟨f01, f02, f03, f04, f14, f23⟩ := gem_forcing_pairs
  constructor
  · rintro ⟨h, hmin⟩
    rcases (gem_forces_iff S).mp h with h | h | h | h | h | h
    · exact Or.inl (hmin _ h f01)
    · exact Or.inr (Or.inl (hmin _ h f02))
    · exact Or.inr (Or.inr (Or.inl (hmin _ h f03)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hmin _ h f04))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmin _ h f14)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmin _ h f23)))))
  · have all_card_ge_two (T : Finset Vertex) (h : Forces gem T) : 2 ≤ T.card := by
      rcases (gem_forces_iff T).mp h with h | h | h | h | h | h <;>
        exact le_trans (show 2 ≤ Finset.card _ by decide) (Finset.card_mono h)
    have minimal (T : Finset Vertex) (h : Forces gem T) (hcard : T.card = 2) :
        Forces gem T ∧ ∀ U ⊆ T, Forces gem U → T = U := by
      refine ⟨h, fun U hUT hU => ?_⟩
      exact (Finset.eq_of_subset_of_card_le hUT (hcard ▸ all_card_ge_two U hU)).symm
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact minimal _ f01 (by decide)
    · exact minimal _ f02 (by decide)
    · exact minimal _ f03 (by decide)
    · exact minimal _ f04 (by decide)
    · exact minimal _ f14 (by decide)
    · exact minimal _ f23 (by decide)

/-- The path vertices of the gem. -/
def pathVertices : Finset Vertex := {1, 2, 3, 4}

private theorem mem_pathVertices {x : Vertex} : x ∈ pathVertices ↔ x ≠ 0 := by
  fin_cases x <;> decide

/-- A disjoint split by hub membership, with two overlapping intervals in the hub-free part. -/
def gemFamily : Finset (Finset Vertex) :=
  Finset.Ioc {0} Finset.univ ∪
    (Finset.Icc {1, 4} pathVertices ∪ Finset.Icc {2, 3} pathVertices)

theorem mem_gemFamily_iff (S : Finset Vertex) : S ∈ gemFamily ↔ Forces gem S := by
  simp only [gemFamily, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc,
    Finset.subset_univ, and_true, gem_forces_iff]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · have h0 : 0 ∈ S := Finset.singleton_subset_iff.mp h.le
      have hn : ¬ S ⊆ {0} := h.not_ge
      obtain ⟨x, hx, hx0⟩ := Finset.not_subset.mp hn
      fin_cases x
      · exact (hx0 (by decide)).elim
      · exact Or.inl (pair_subset h0 hx)
      · exact Or.inr (Or.inl (pair_subset h0 hx))
      · exact Or.inr (Or.inr (Or.inl (pair_subset h0 hx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (pair_subset h0 hx))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · have includesHub {x : Vertex} (hx : x ≠ 0) (h : {0, x} ⊆ S) :
        ({0} : Finset Vertex) < S := by
      have h0 : 0 ∈ S := h (Finset.mem_insert_self _ _)
      have hmem : x ∈ S := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine lt_of_le_not_ge (Finset.singleton_subset_iff.mpr h0) ?_
      exact fun hn => hx (Finset.mem_singleton.mp (hn hmem))
    have includesPair {x y : Vertex} (hx : x ≠ 0) (h : {x, y} ⊆ S) :
        ({0} : Finset Vertex) < S ∨ S ⊆ pathVertices := by
      by_cases h0 : 0 ∈ S
      · have hmem : x ∈ S := h (Finset.mem_insert_self _ _)
        exact Or.inl (includesHub hx (pair_subset h0 hmem))
      · exact Or.inr (fun _ hz => mem_pathVertices.mpr (fun hz0 => h0 (hz0 ▸ hz)))
    rintro (h | h | h | h | h | h)
    · exact Or.inl (includesHub (by decide) h)
    · exact Or.inl (includesHub (by decide) h)
    · exact Or.inl (includesHub (by decide) h)
    · exact Or.inl (includesHub (by decide) h)
    · rcases includesPair (by decide) h with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl ⟨h, hh⟩)
    · rcases includesPair (by decide) h with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inr ⟨h, hh⟩)

theorem gemFamily_card : gemFamily.card = 22 := by
  have disjoint : Disjoint (Finset.Ioc ({0} : Finset Vertex) Finset.univ)
      (Finset.Icc {1, 4} pathVertices ∪ Finset.Icc {2, 3} pathVertices) := by
    apply Finset.disjoint_left.mpr
    intro S hhub hpath
    have h0 : 0 ∈ S := Finset.singleton_subset_iff.mp (Finset.mem_Ioc.mp hhub).1.le
    rcases Finset.mem_union.mp hpath with h | h
    · exact (mem_pathVertices.mp ((Finset.mem_Icc.mp h).2 h0)) rfl
    · exact (mem_pathVertices.mp ((Finset.mem_Icc.mp h).2 h0)) rfl
  have inter : Finset.Icc ({1, 4} : Finset Vertex) pathVertices ∩
      Finset.Icc {2, 3} pathVertices = {pathVertices} := by
    have h : ({1, 4} : Finset Vertex) ∪ {2, 3} = pathVertices := by decide
    ext S
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha, hS⟩, hb, _⟩
      exact le_antisymm hS (h ▸ Finset.union_subset ha hb)
    · rintro rfl
      exact ⟨⟨by decide, le_rfl⟩, by decide, le_rfl⟩
  have hc := Finset.card_union_add_card_inter
    (Finset.Icc ({1, 4} : Finset Vertex) pathVertices) (Finset.Icc {2, 3} pathVertices)
  rw [inter, Finset.card_singleton, Finset.card_Icc_finset (by decide),
    Finset.card_Icc_finset (by decide)] at hc
  rw [gemFamily, Finset.card_union_of_disjoint disjoint, Finset.card_Ioc_finset (by decide)]
  change _ + 1 = 4 + 4 at hc
  change 15 + _ = 22
  omega

/-- The full token-addition-and-removal graph on PSD forcing sets. -/
def tar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    SimpleGraph {S : Finset V // Forces G S} where
  Adj S T := (S.1 ⊆ T.1 ∧ (T.1 \ S.1).card = 1) ∨ (T.1 ⊆ S.1 ∧ (S.1 \ T.1).card = 1)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun S => by simp⟩

theorem tar_adj_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S T : {S : Finset V // Forces G S}) :
    (tar G).Adj S T ↔ (∃ v ∉ S.1, insert v S.1 = T.1) ∨ (∃ v ∉ T.1, insert v T.1 = S.1) := by
  simp only [tar, ← Finset.covBy_iff_card_sdiff_eq_one, Finset.covBy_iff_exists_insert]

instance gemForcingFintype : Fintype {S : Finset Vertex // Forces gem S} :=
  Fintype.ofFinset gemFamily mem_gemFamily_iff

theorem gem_forcing_card : Fintype.card {S : Finset Vertex // Forces gem S} = 22 :=
  (Fintype.card_ofFinset gemFamily mem_gemFamily_iff).trans gemFamily_card


/-- The 22 visited colorings, with the initial coloring repeated to close the walk. -/
def cycleSets : List (Finset Vertex) :=
  [{0, 1}, {0, 1, 3}, {0, 3}, {0, 3, 4}, {0, 4}, {0, 1, 4}, {1, 4}, {1, 3, 4},
    {0, 1, 3, 4}, {0, 1, 2, 3, 4}, {0, 1, 2, 4}, {1, 2, 4}, {1, 2, 3, 4},
    {2, 3, 4}, {2, 3}, {1, 2, 3}, {0, 1, 2, 3}, {0, 2, 3}, {0, 2, 3, 4},
    {0, 2, 4}, {0, 2}, {0, 1, 2}, {0, 1}]

private theorem cycleSet_forces (S : Finset Vertex) (hS : S ∈ cycleSets) : Forces gem S :=
  (mem_gemFamily_iff S).mp
    (of_decide_eq_true (List.all_eq_true.mp
      (show cycleSets.all (· ∈ gemFamily) = true by decide) S hS))

private def cycleVertices : List {S : Finset Vertex // Forces gem S} :=
  cycleSets.pmap (fun S hS => ⟨S, cycleSet_forces S hS⟩) (fun _ h => h)

private instance tarDecidableAdj : DecidableRel (tar gem).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem cycleVertices_chain : cycleVertices.IsChain (tar gem).Adj := by decide

/-- The walk supplied by the fixed list of colorings. -/
def gemCycle : (tar gem).Walk ⟨{0, 1}, gem_forcing_pairs.1⟩ ⟨{0, 1}, gem_forcing_pairs.1⟩ :=
  SimpleGraph.Walk.ofSupport cycleVertices (by decide) cycleVertices_chain

private theorem gemCycle_support_aux : gemCycle.support = cycleVertices :=
  SimpleGraph.Walk.support_ofSupport (by decide) cycleVertices_chain

theorem gemCycle_support : gemCycle.support.map Subtype.val = cycleSets := by
  rw [gemCycle_support_aux]
  rfl

theorem gemCycle_length : gemCycle.length = 22 :=
  (SimpleGraph.Walk.length_ofSupport (by decide) cycleVertices_chain).trans rfl

/-- The fixed walk is a Hamiltonian cycle in the full PSD TAR graph of the gem. -/
theorem gemCycle_isHamiltonianCycle : gemCycle.IsHamiltonianCycle := by
  refine SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩
  · refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil]
      · rw [gemCycle_support_aux]
        decide
      · rw [SimpleGraph.Walk.not_nil_iff_lt_length, gemCycle_length]
        decide
    · rw [gemCycle_length]
      decide
  · rw [gemCycle_length, gem_forcing_card]

/-- The gem answers the existence question for Hamiltonian PSD TAR graphs. -/
theorem gem_tar_isHamiltonian : (tar gem).IsHamiltonian :=
  fun _ => ⟨_, gemCycle, gemCycle_isHamiltonianCycle⟩


/-- Every set in the PSD TAR graph of the gem occurs in the displayed list. -/
theorem mem_cycleSets_iff (S : Finset Vertex) : S ∈ cycleSets ↔ Forces gem S := by
  refine ⟨cycleSet_forces S, fun h => ?_⟩
  rw [← gemCycle_support, List.mem_map]
  exact ⟨⟨S, h⟩, gemCycle_isHamiltonianCycle.mem_support _, rfl⟩

/-- The numbers of forcing sets at sizes two, three, four and five. -/
theorem gem_forcing_rank_counts :
    (gemFamily.filter (fun S => S.card = 2)).card = 6 ∧
    (gemFamily.filter (fun S => S.card = 3)).card = 10 ∧
    (gemFamily.filter (fun S => S.card = 4)).card = 5 ∧
    (gemFamily.filter (fun S => S.card = 5)).card = 1 := by
  have heq : gemFamily = cycleSets.tail.toFinset := by
    ext S
    rw [mem_gemFamily_iff, List.mem_toFinset, ← mem_cycleSets_iff]
    constructor
    · intro h
      rw [← gemCycle_support] at h
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h
      have hp := gemCycle_isHamiltonianCycle.isHamiltonian_tail.mem_support T
      rw [SimpleGraph.Walk.support_tail_of_not_nil _ gemCycle_isHamiltonianCycle.not_nil,
        gemCycle_support_aux] at hp
      change T.1 ∈ (cycleVertices.map Subtype.val).tail
      exact List.mem_map.mpr ⟨T, hp, rfl⟩
    · exact List.mem_of_mem_tail
  rw [heq]
  decide


/-- The PSD TAR graph induced by the forcing sets of size at most the cap. -/
def cappedGem (cap : ℕ) : SimpleGraph {S : Finset Vertex // Forces gem S ∧ S.card ≤ cap} :=
  (tar gem).comap (fun S => ⟨S.1, S.2.1⟩)

private def rankSign (S : Finset Vertex) : ℤ :=
  if S.card % 2 = 0 then 1 else -1

private theorem rankSign_neg_of_insert {S T : Finset Vertex} {v : Vertex}
    (h : v ∉ S) (hST : insert v S = T) : rankSign S = -rankSign T := by
  rw [← hST]
  unfold rankSign
  rw [Finset.card_insert_of_notMem h]
  split <;> split <;> omega

private theorem rankSign_neg_of_adj {cap : ℕ} {S T : {S : Finset Vertex //
    Forces gem S ∧ S.card ≤ cap}} (h : (cappedGem cap).Adj S T) :
    rankSign S.1 = -rankSign T.1 := by
  obtain ⟨v, hv, hST⟩ | ⟨v, hv, hTS⟩ := (tar_adj_iff gem _ _).mp h
  · exact rankSign_neg_of_insert hv hST
  · have heq : rankSign T.1 = -rankSign S.1 := rankSign_neg_of_insert hv hTS
    omega

private theorem walk_rankSign_sum {cap : ℕ} {S T : {S : Finset Vertex //
    Forces gem S ∧ S.card ≤ cap}} (p : (cappedGem cap).Walk S T) :
    2 * (p.support.tail.map (fun U => rankSign U.1)).sum = rankSign T.1 - rankSign S.1 := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | @cons S U T h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← p.cons_tail_support,
      List.map_cons, List.sum_cons]
    have hn := rankSign_neg_of_adj h
    omega

/-- At caps 2, 3 and 4, the gem has no PSD TAR Hamilton cycle. -/
theorem cappedGem_no_hamiltonianCycle (cap : ℕ) (hc : cap = 2 ∨ cap = 3 ∨ cap = 4)
    (S : {S : Finset Vertex // Forces gem S ∧ S.card ≤ cap})
    (p : (cappedGem cap).Walk S S) : ¬ p.IsHamiltonianCycle := by
  intro hp
  let witness := cycleSets.tail.filter (fun T => decide (T.card ≤ cap))
  have hperm : (p.support.tail.map Subtype.val).Perm witness := by
    apply (List.perm_ext_iff_of_nodup (hp.support_nodup.map Subtype.val_injective)
      ((show cycleSets.tail.Nodup by decide).filter _)).mpr
    intro T
    rw [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨U, _, rfl⟩
      refine ⟨?_, U.2.2⟩
      let gemState : {U : Finset Vertex // Forces gem U} := ⟨U.1, U.2.1⟩
      have hU := gemCycle_isHamiltonianCycle.isHamiltonian_tail.mem_support gemState
      rw [SimpleGraph.Walk.support_tail_of_not_nil _ gemCycle_isHamiltonianCycle.not_nil,
        gemCycle_support_aux] at hU
      change U.1 ∈ (cycleVertices.map Subtype.val).tail
      exact List.mem_map.mpr ⟨gemState, hU, rfl⟩
    · rintro ⟨hT, hcap⟩
      let U : {S : Finset Vertex // Forces gem S ∧ S.card ≤ cap} :=
        ⟨T, cycleSet_forces T (List.mem_of_mem_tail hT), hcap⟩
      refine ⟨U, ?_, rfl⟩
      rw [← SimpleGraph.Walk.support_tail_of_not_nil _ hp.not_nil]
      exact hp.isHamiltonian_tail.mem_support U
  have heq := (hperm.map rankSign).sum_eq
  rw [List.map_map] at heq
  have hzero := walk_rankSign_sum p
  change 2 * (List.map (rankSign ∘ Subtype.val) p.support.tail).sum = _ at hzero
  rw [heq] at hzero
  rcases hc with rfl | rfl | rfl
  · have hv : (witness.map rankSign).sum = 6 := by decide
    omega
  · have hv : (witness.map rankSign).sum = -4 := by decide
    omega
  · have hv : (witness.map rankSign).sum = 1 := by decide
    omega


private abbrev CappedState (cap : ℕ) :=
  {S : Finset Vertex // Forces gem S ∧ S.card ≤ cap}

private instance cappedDecidableAdj (cap : ℕ) : DecidableRel (cappedGem cap).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def cappedState (S : Finset Vertex) (hS : S ∈ gemFamily) (hcard : S.card ≤ 3) :
    CappedState 3 :=
  ⟨S, (mem_gemFamily_iff S).mp hS, hcard⟩

private theorem cappedStep (S T : CappedState 3) (h : (cappedGem 3).Adj S T) :
    (cappedGem 3).Reachable S T := h.reachable

/-- Every minimal forcing set lies in the component of the pair 01 at size cap three. -/
private theorem minimal_reaches_at_three (S : CappedState 3)
    (hmin : ∀ T ⊆ S.1, Forces gem T → S.1 = T) :
    (cappedGem 3).Reachable S (cappedState {0, 1} (by decide) (by decide)) := by
  let B01 := cappedState {0, 1} (by decide) (by decide)
  let B02 := cappedState {0, 2} (by decide) (by decide)
  let B03 := cappedState {0, 3} (by decide) (by decide)
  let B04 := cappedState {0, 4} (by decide) (by decide)
  let B14 := cappedState {1, 4} (by decide) (by decide)
  let B23 := cappedState {2, 3} (by decide) (by decide)
  let B012 := cappedState {0, 1, 2} (by decide) (by decide)
  let B013 := cappedState {0, 1, 3} (by decide) (by decide)
  let B014 := cappedState {0, 1, 4} (by decide) (by decide)
  let B023 := cappedState {0, 2, 3} (by decide) (by decide)
  have h02 := (cappedStep B02 B012 (by decide)).trans (cappedStep B012 B01 (by decide))
  change (cappedGem 3).Reachable S B01
  rcases (gem_minimal_iff S.1).mp ⟨S.2.1, hmin⟩ with h | h | h | h | h | h
  · rw [show S = B01 from Subtype.ext h]
  · exact (show S = B02 from Subtype.ext h).symm ▸ h02
  · rw [show S = B03 from Subtype.ext h]
    exact (cappedStep B03 B013 (by decide)).trans (cappedStep B013 B01 (by decide))
  · rw [show S = B04 from Subtype.ext h]
    exact (cappedStep B04 B014 (by decide)).trans (cappedStep B014 B01 (by decide))
  · rw [show S = B14 from Subtype.ext h]
    exact (cappedStep B14 B014 (by decide)).trans (cappedStep B014 B01 (by decide))
  · rw [show S = B23 from Subtype.ext h]
    exact (cappedStep B23 B023 (by decide)).trans ((cappedStep B023 B02 (by decide)).trans h02)

/-- Any two inclusion-minimal forcing sets are connected at size cap three. -/
theorem minimal_connected_at_three (S T : {B : Finset Vertex // Forces gem B ∧ B.card ≤ 3})
    (hS : ∀ U ⊆ S.1, Forces gem U → S.1 = U)
    (hT : ∀ U ⊆ T.1, Forces gem U → T.1 = U) :
    (cappedGem 3).Reachable S T :=
  (minimal_reaches_at_three S hS).trans (minimal_reaches_at_three T hT).symm

end PSDTAR
