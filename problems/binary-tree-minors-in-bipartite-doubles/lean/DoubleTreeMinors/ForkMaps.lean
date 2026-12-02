import DoubleTreeMinors.ForkWitness
import DoubleTreeMinors.TripleWidth
import DoubleTreeMinors.TreeBags

/-! # Transporting witnesses and decompositions along induced host restrictions -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V X I : Type*} {G : SimpleGraph V} {H : SimpleGraph X} {T : SimpleGraph I}

namespace ForkWitness

variable [DecidableEq V] [DecidableEq X]

/-- The same rooted witness works in any larger connected region. -/
theorem enlarge {h : ℕ} {R S : Finset V} (w : ForkWitness G h R)
    (sub : R ⊆ S) (connected : RegionConnected G S) : ForkWitness G h S := by
  cases w with
  | base _ => exact .base connected
  | split _ C contained separate pieces bridges =>
    refine .split connected C (fun _ => (contained _).trans sub) separate pieces ?_
    intro i j k ij ik jk
    obtain ⟨u, hu, v, hv, p⟩ := bridges i j k ij ik jk
    exact ⟨u, hu, v, hv, p.mono (sdiff_subset_sdiff_left _ sub)⟩

omit [DecidableEq V] [DecidableEq X] in
theorem map_walk (f : H ↪g G) {R : Finset X} {u v : X} (p : WalkIn H R u v) :
    WalkIn G (R.map f.toEmbedding) (f u) (f v) := by
  obtain ⟨q, hq⟩ := p
  refine ⟨q.map f.toHom, fun w hw => ?_⟩
  rw [Walk.support_map] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact mem_map.mpr ⟨v, hq v hv, rfl⟩

/-- Preserve the witnessed subdivision under the actual induced embedding. -/
theorem map (f : H ↪g G) {h : ℕ} {R : Finset X} (w : ForkWitness H h R) :
    ForkWitness G h (R.map f.toEmbedding) := by
  have connected_map {S : Finset X} (conn : RegionConnected H S) :
      RegionConnected G (S.map f.toEmbedding) := by
    obtain ⟨v, hv⟩ := conn.1
    refine ⟨⟨f v, mem_map.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
    exact map_walk f (conn.2 u hu v hv)
  induction w with
  | base conn => exact .base (connected_map conn)
  | split conn C inside disj children bridges ih =>
    let piece (i : Fin 3) := (C i).map f.toEmbedding
    refine .split (connected_map conn) piece (fun i => map_subset_map.mpr (inside i)) ?_ ih ?_
    · intro i j ne
      refine Finset.disjoint_left.mpr (fun a ha hb => ?_)
      obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
      obtain ⟨v, hv, eq⟩ := mem_map.mp hb
      exact Finset.disjoint_left.mp (disj i j ne) hu (f.injective eq ▸ hv)
    · intro i j k ij ik jk
      obtain ⟨u, hu, v, hv, p⟩ := bridges i j k ij ik jk
      have route := map_walk f p
      rw [Finset.map_sdiff] at route
      exact ⟨f u, mem_map.mpr ⟨u, hu, rfl⟩, f v, mem_map.mpr ⟨v, hv, rfl⟩, route⟩

end ForkWitness

/-- Host restriction preserves the same tree decomposition and its capacity. -/
noncomputable def TreeBags.induceHost (D : TreeBags G T) (S : Set V) :
    TreeBags (G.induce S) T := by
  classical
  exact {
    is_tree := D.is_tree
    bag := fun i => (D.bag i).subtype (fun v => v ∈ S)
    covers := fun v => by
      obtain ⟨i, h⟩ := D.covers v.val
      exact ⟨i, mem_subtype.mpr h⟩
    edge := fun e => by
      obtain ⟨i, h₁, h₂⟩ := D.edge e
      exact ⟨i, mem_subtype.mpr h₁, mem_subtype.mpr h₂⟩
    interval := fun p hp hi hj z hz =>
      mem_subtype.mpr (D.interval p hp (mem_subtype.mp hi) (mem_subtype.mp hj) z hz) }

/-- Treewidth cannot grow by passing to any induced subgraph. -/
theorem treewidth_induce {w : ℕ} (width : HasTreewidthAtMost G w) (S : Set V) :
    HasTreewidthAtMost (G.induce S) w := by
  classical
  obtain ⟨n, T, D, cap⟩ := width
  refine ⟨n, T, D.induceHost S, fun i => ?_⟩
  apply le_trans _ (cap i)
  apply card_le_card_of_injOn Subtype.val
  · exact fun _ h => mem_subtype.mp h
  · exact Subtype.val_injective.injOn

/-- An induced embedding cannot increase the width of the smaller graph. -/
theorem pathwidth_of_embedding [Finite X] {w : ℕ}
    (map : H ↪g G) (width : HasPathwidthAtMost G w) : HasPathwidthAtMost H w := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨n, D, size⟩ := width
  refine ⟨n, D.pullEmbedding map, fun i => ?_⟩
  apply le_trans _ (size i)
  apply card_le_card_of_injOn map
  · exact fun x hx => (D.mem_pullEmbedding map i x).mp hx
  · exact map.injective.injOn

end DoubleTreeMinors
