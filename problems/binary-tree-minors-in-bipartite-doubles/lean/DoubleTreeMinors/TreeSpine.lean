import DoubleTreeMinors.TreeBranches
import DoubleTreeMinors.RegionalGlue
import DoubleTreeMinors.ForkMaps

/-! # The branches attached to an actual index-tree path -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
variable [Fintype I] [Fintype V] [DecidableEq V]
variable (D : TreeBags G T) {S : Finset I}

/-- The part of the host that occurs exclusively on this side of the index edge. -/
noncomputable def privateHost (z q : I) : Finset V := D.halfHost z q \ D.halfHost q z

theorem private_occurrence {z q i : I} {v : V} (privateMem : v ∈ D.privateHost z q)
    (mem : v ∈ D.bag i) : i ∈ halfIndices T z q := by
  rcases D.half_covers z q i with hin | hin
  · exact hin
  · exact ((mem_sdiff.mp privateMem).2 (D.mem_halfHost.mpr ⟨i, hin, mem⟩)).elim

theorem private_anticomplete {z q z' q' : I}
    (separate : Disjoint (halfIndices T z q) (halfIndices T z' q')) :
    Disjoint (D.privateHost z q) (D.privateHost z' q') ∧
      ∀ u ∈ D.privateHost z q, ∀ v ∈ D.privateHost z' q', ¬ G.Adj u v := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro v hv hw
    obtain ⟨i, hi⟩ := D.covers v
    exact Finset.disjoint_left.mp separate (D.private_occurrence hv hi) (D.private_occurrence hw hi)
  · intro u hu v hv h
    obtain ⟨i, hi, hj⟩ := D.edge h
    exact Finset.disjoint_left.mp separate (D.private_occurrence hu hi) (D.private_occurrence hv hj)

omit [Fintype V] [DecidableEq V] in
private theorem outside_cut_no_walk {z q a b : I}
    (ha : a ∈ halfIndices T z q) (hb : b ∉ halfIndices T z q) :
    ¬ (T.deleteEdges {s(z, q)}).Reachable a b :=
  fun h => hb (mem_halfIndices.mpr ((mem_halfIndices.mp ha).trans h))

include D in
omit [Fintype V] [DecidableEq V] in
/-- A branch departing a connected spine never returns to its index region. -/
theorem offshoot_disjoint_spine (conn : RegionConnected T S)
    {q z : I} (qS : q ∈ S) (zS : z ∉ S) (edge : T.Adj q z) :
    Disjoint (halfIndices T z q) S := by
  refine Finset.disjoint_left.mpr fun r hr hs => ?_
  obtain ⟨p, hp⟩ := conn.2 r hs q qS
  have absent : q ∉ halfIndices T z q := D.branch_excludes edge
  have crossing := p.mem_edges_of_not_reachable_deleteEdges (outside_cut_no_walk hr absent)
  exact zS (hp z (p.fst_mem_support_of_mem_edges crossing))

include D in
omit [Fintype V] [DecidableEq V] in
/-- Different offshoots from a connected spine are disjoint. -/
theorem offshoots_disjoint (conn : RegionConnected T S) {q r z w : I}
    (qS : q ∈ S) (rS : r ∈ S) (zS : z ∉ S) (wS : w ∉ S)
    (edge : T.Adj q z) (edge' : T.Adj r w) (ne : q ≠ r ∨ z ≠ w) :
    Disjoint (halfIndices T z q) (halfIndices T w r) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have away' := D.offshoot_disjoint_spine conn rS wS edge'
  have away := D.offshoot_disjoint_spine conn qS zS edge
  have notR : r ∉ halfIndices T z q := fun h => Finset.disjoint_left.mp away h rS
  by_cases hw : w ∈ halfIndices T z q
  · have cut : s(w, r) = s(z, q) := by
      by_contra no
      have remains : (T.deleteEdges {s(z, q)}).Adj w r := by
        simpa [deleteEdges_adj, no] using edge'.symm
      exact (outside_cut_no_walk hw notR) remains.reachable
    rcases Sym2.eq_iff.mp cut with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
    · exact ne.elim (fun nq => nq h₂.symm) (fun nz => nz h₁.symm)
    · exact zS (h₂ ▸ rS)
  · obtain ⟨p, hp⟩ := (half_connected (T := T) w r).2 i hj w (mem_halfIndices.mpr .rfl)
    have crosses := p.mem_edges_of_not_reachable_deleteEdges (outside_cut_no_walk hi hw)
    exact Finset.disjoint_left.mp away' (hp q (p.snd_mem_support_of_mem_edges crosses)) qS

include D in
omit [Fintype V] [DecidableEq V] in
/-- Every index outside a nonempty connected spine is in an offshoot. -/
theorem index_offshoot (conn : RegionConnected T S) {i : I} (out : i ∉ S) :
    ∃ q ∈ S, ∃ z ∉ S, T.Adj q z ∧ i ∈ halfIndices T z q := by
  obtain ⟨a, ha⟩ := conn.1
  obtain ⟨w⟩ := D.is_tree.connected.preconnected a i
  obtain ⟨q, hq, j, hj, p, simple, _, first, _⟩ :=
    Separation.trim_terminals w ha (mem_singleton_self i)
  have ej : j = i := mem_singleton.mp hj
  subst j
  cases p with
  | nil => exact (out hq).elim
  | @cons q z i edge tail =>
    have zS : z ∉ S := fun hz => edge.ne ((first z (List.mem_cons_of_mem _
      tail.start_mem_support) hz).symm)
    refine ⟨q, hq, z, zS, edge, mem_halfIndices.mpr ⟨tail.toDeleteEdges _ ?_⟩⟩
    intro c hc hm
    have h : c = s(z, q) := hm
    subst c
    have no : s(q, z) ∉ tail.edges := (List.nodup_cons.mp simple.isTrail.edges_nodup).1
    exact no (Sym2.eq_swap ▸ hc)

/-- Original neighbors of one spine node which are outside the spine. -/
noncomputable def offshoots (S : Finset I) (q : I) : Finset I := by
  classical
  exact univ.filter fun z => T.Adj q z ∧ z ∉ S

@[simp] theorem mem_offshoots (S : Finset I) (q z : I) :
    z ∈ offshoots (T := T) S q ↔ T.Adj q z ∧ z ∉ S := by
  simp [offshoots]

/-- The local host region consists of the spine bag and everything in its offshoots. -/
noncomputable def zone (S : Finset I) (q : I) : Finset V :=
  ((offshoots (T := T) S q).biUnion fun z => D.privateHost z q) ∪ D.bag q

theorem bag_sub_zone (S : Finset I) (q : I) : D.bag q ⊆ D.zone S q := subset_union_right

/-- The full content of any original bag lies in one spine zone. -/
theorem index_has_zone (conn : RegionConnected T S) (i : I) :
    ∃ q ∈ S, D.bag i ⊆ D.zone S q := by
  by_cases inside : i ∈ S
  · exact ⟨i, inside, D.bag_sub_zone S i⟩
  obtain ⟨q, hq, z, hz, edge, position⟩ := D.index_offshoot conn inside
  refine ⟨q, hq, fun v hv => ?_⟩
  by_cases root : v ∈ D.bag q
  · exact mem_union_right _ root
  · have inHost : v ∈ D.halfHost z q := D.mem_halfHost.mpr ⟨i, position, hv⟩
    have elsewhere : v ∉ D.halfHost q z := by
      intro other
      have hm : v ∈ (D.hostSeparation z q).middle := mem_inter.mpr ⟨inHost, other⟩
      rw [D.hostSeparation_middle edge.symm] at hm
      exact root (mem_inter.mp hm).2
    exact mem_union_left _ (mem_biUnion.mpr ⟨z, (mem_offshoots _ _ _).mpr ⟨edge, hz⟩,
      mem_sdiff.mpr ⟨inHost, elsewhere⟩⟩)

/-- Different local zones can overlap only in their own actual spine bags. -/
theorem zone_inter (conn : RegionConnected T S) {q r : I} (hq : q ∈ S) (hr : r ∈ S)
    (different : q ≠ r) {v : V} (left : v ∈ D.zone S q) (right : v ∈ D.zone S r) :
    v ∈ D.bag q ∧ v ∈ D.bag r := by
  have privateVsSpine {q r z : I} (hq : q ∈ S) (hr : r ∈ S)
      (hz : z ∈ offshoots (T := T) S q)
      (priv : v ∈ D.privateHost z q) (bag : v ∈ D.bag r) : False := by
    obtain ⟨ed, out⟩ := (mem_offshoots _ _ _).mp hz
    exact Finset.disjoint_left.mp (D.offshoot_disjoint_spine conn hq out ed)
      (D.private_occurrence priv bag) hr
  rcases mem_union.mp left with privateLeft | left
  · obtain ⟨z, hz, hp⟩ := mem_biUnion.mp privateLeft
    rcases mem_union.mp right with privateRight | right
    · obtain ⟨w, hw, hp'⟩ := mem_biUnion.mp privateRight
      obtain ⟨e, out⟩ := (mem_offshoots _ _ _).mp hz
      obtain ⟨e', out'⟩ := (mem_offshoots _ _ _).mp hw
      have hd := D.offshoots_disjoint conn hq hr out out' e e' (Or.inl different)
      exact (Finset.disjoint_left.mp (D.private_anticomplete hd).1 hp hp').elim
    · exact (privateVsSpine hq hr hz hp right).elim
  · rcases mem_union.mp right with privateRight | right
    · obtain ⟨z, hz, hp⟩ := mem_biUnion.mp privateRight
      exact (privateVsSpine hr hq hz hp left).elim
    · exact ⟨left, right⟩

theorem zone_bags (conn : RegionConnected T S) {q : I} (hq : q ∈ S) (w : ℕ)
    (narrow : ∀ z ∈ offshoots (T := T) S q,
      HasPathwidthAtMost (G.induce (D.privateHost z q : Set V)) w) :
    ∃ n, ∃ E : RegionalBags G (D.zone S q) (Fin (n + 1)),
      (∀ i, (E.bag i).card ≤ w + 1 + (D.bag q).card) ∧ (∀ i, D.bag q ⊆ E.bag i) := by
  classical
  let F := offshoots (T := T) S q
  let pieces := F.attach.toList.map (fun z => D.privateHost z.val q)
  have pairwise : pieces.Pairwise fun A B => Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    rw [List.pairwise_map]
    apply F.attach.nodup_toList.imp
    intro a b ne
    obtain ⟨e, out⟩ := (mem_offshoots _ _ _).mp a.property
    obtain ⟨e', out'⟩ := (mem_offshoots _ _ _).mp b.property
    exact D.private_anticomplete (D.offshoots_disjoint conn hq hq out out' e e'
      (Or.inr (fun he => ne (Subtype.ext he))))
  have bound (U : Finset V) (hu : U ∈ pieces) : HasPathwidthAtMost (G.induce (U : Set V)) w := by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    exact narrow _ z.property
  obtain ⟨n, E, cap, all⟩ := glue_with_separator (D.bag q) pieces w pairwise bound
  have exactParts : regionUnion pieces = F.biUnion (fun z => D.privateHost z q) := by
    ext v
    rw [mem_regionUnion, mem_biUnion]
    constructor
    · rintro ⟨U, hU, hv⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hU
      exact ⟨z.val, z.property, hv⟩
    · rintro ⟨z, hz, hv⟩
      exact ⟨D.privateHost z q, List.mem_map.mpr ⟨⟨z, hz⟩, by simp, rfl⟩, hv⟩
  let E' := E.relabelRegion (congrArg (· ∪ D.bag q) exactParts)
  exact ⟨n, E', fun i => by simpa only [E', RegionalBags.relabelRegion_bag] using cap i,
    fun i => by simpa only [E', RegionalBags.relabelRegion_bag] using all i⟩

end DoubleTreeMinors.TreeBags
