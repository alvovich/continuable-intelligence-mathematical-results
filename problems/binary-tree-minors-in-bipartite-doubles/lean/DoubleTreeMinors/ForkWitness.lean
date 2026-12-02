import DoubleTreeMinors.BinaryEdges
import DoubleTreeMinors.Separations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Connected three-way witnesses yield actual rooted binary minors -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

/-- A route of the original graph constrained to a specified vertex region. -/
def WalkIn (G : SimpleGraph V) (R : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ R

namespace WalkIn

variable {R S : Finset V} {u v w : V}

theorem nil (ha : u ∈ R) : WalkIn G R u u := by
  refine ⟨Walk.nil, ?_⟩
  intro x hx
  simp only [support_nil, List.mem_singleton] at hx
  exact hx.symm ▸ ha

theorem edge (e : G.Adj u v) (ha : u ∈ R) (hb : v ∈ R) : WalkIn G R u v := by
  refine ⟨e.toWalk, ?_⟩
  intro x hx
  rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hx
  exact hx.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)

theorem mono (p : WalkIn G R u v) (sub : R ⊆ S) : WalkIn G S u v := by
  obtain ⟨p, hp⟩ := p
  exact ⟨p, fun x hx => sub (hp x hx)⟩

theorem symm (p : WalkIn G R u v) : WalkIn G R v u := by
  obtain ⟨p, hp⟩ := p
  exact ⟨p.reverse, fun x hx => hp x (by simpa only [support_reverse, List.mem_reverse] using hx)⟩

theorem trans (p : WalkIn G R u v) (q : WalkIn G R v w) : WalkIn G R u w := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  refine ⟨p.append q, fun x hx => ?_⟩
  rcases (mem_support_append_iff _ _).mp hx with h | h
  · exact hp x h
  · exact hq x h

end WalkIn

/-- Connectivity in the specified induced graph, stated using original walks. -/
def RegionConnected (G : SimpleGraph V) (R : Finset V) : Prop :=
  R.Nonempty ∧ ∀ u ∈ R, ∀ v ∈ R, WalkIn G R u v

namespace RegionConnected

theorem induce_connected {R : Finset V} (h : RegionConnected G R) :
    (G.induce (R : Set V)).Connected := by
  apply (SimpleGraph.connected_iff _).mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨q, hq⟩ := h.2 u hu v hv
    exact ⟨(q.induce (R : Set V) hq).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  · obtain ⟨u, hu⟩ := h.1
    exact ⟨⟨u, hu⟩⟩

theorem from_induce {R : Finset V} (h : (G.induce (R : Set V)).Connected) :
    RegionConnected G R := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v⟩ := h.nonempty
    exact ⟨v.val, v.property⟩
  · intro u hu v hv
    obtain ⟨p⟩ := h.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    let f : G.induce (R : Set V) →g G := ⟨Subtype.val, fun h => h⟩
    refine ⟨p.map f, fun x hx => ?_⟩
    rw [Walk.support_map] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact w.property

end RegionConnected

variable [DecidableEq V]

/-- A recursive three-way connected-piece witness of the specified depth. -/
inductive ForkWitness (G : SimpleGraph V) : ℕ → Finset V → Prop
  | base {R : Finset V} : RegionConnected G R → ForkWitness G 0 R
  | split {h : ℕ} {R : Finset V} (conn : RegionConnected G R) (C : Fin 3 → Finset V)
      (inside : ∀ i, C i ⊆ R) (disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
      (children : ∀ i, ForkWitness G h (C i))
      (bypass : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∃ x ∈ C i, ∃ y ∈ C j, WalkIn G (R \ C k) x y) : ForkWitness G (h + 1) R

namespace ForkWitness

theorem connected {h : ℕ} {R : Finset V} (w : ForkWitness G h R) : RegionConnected G R := by
  cases w with
  | base conn => exact conn
  | split conn => exact conn

/-- A binary minor on a region, whose root branch contains the specified vertex. -/
structure RootedModel (G : SimpleGraph V) (R : Finset V) (h : ℕ) (a : V) where
  model : OrdinaryMinorModel G (Binary.source h) (Binary.target h)
  inside : ∀ x v, v ∈ model.branch x → v ∈ R
  root_mem : a ∈ model.branch (Binary.root h)

private theorem other_labels (i : Fin 3) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

theorem bridge_leaving {R Z C K : Finset V} {a u v : V}
    (meaning : ∀ x, x ∈ Z ↔ x ∈ R ∧ x ∉ C ∧ x ∉ K)
    (path : WalkIn G (R \ K) u v)
    (first : WalkIn G Z a u) (last : v ∈ C) :
    ∃ x y, WalkIn G Z a x ∧ y ∈ C ∧ G.Adj x y := by
  obtain ⟨p, hp⟩ := path
  induction p with
  | nil =>
    obtain ⟨q, hq⟩ := first
    exact False.elim (((meaning _).mp (hq _ q.end_mem_support)).2.1 last)
  | @cons x y v edge tail ih =>
    by_cases hy : y ∈ C
    · exact ⟨x, y, first, hy, edge⟩
    · have hY := mem_sdiff.mp (hp y (List.mem_cons_of_mem _ tail.start_mem_support))
      have hStart : x ∈ Z := by
        obtain ⟨p, hp⟩ := first
        exact hp x p.end_mem_support
      have next := first.trans (.edge edge hStart ((meaning y).mpr ⟨hY.1, hy, hY.2⟩))
      exact ih next last (fun w h => hp w (List.mem_cons_of_mem _ h))

/-- Each witness places a complete binary minor with its root branch anchored at any vertex. -/
theorem rooted_minor {h : ℕ} {R : Finset V} (witness : ForkWitness G h R) {a : V} (root : a ∈ R) :
    Nonempty (RootedModel G R h a) := by
  classical
  induction witness generalizing a with
  | @base R conn =>
    exact ⟨⟨{
      branch := fun _ => (R : Set V)
      connected := fun _ => conn.induce_connected
      disjoint := fun x y neq => (neq (by
        change (show PUnit from x) = (show PUnit from y)
        exact Subsingleton.elim _ _)).elim
      edge_ne := fun e => e.elim
      between := fun e => e.elim },
      fun _ _ h => h, root⟩⟩
  | @split h R conn C sub disj children bypass ih =>
    let U := (univ : Finset (Fin 3)).biUnion C
    obtain ⟨u, hu⟩ := (children 0).connected.1
    obtain ⟨p, hp⟩ := conn.2 a root u (sub 0 hu)
    have huU : u ∈ U := mem_biUnion.mpr ⟨0, mem_univ _, hu⟩
    obtain ⟨a', aeq, v, hv, q, _, hs, _, terminal⟩ :=
      Separation.trim_terminals p (mem_singleton_self a) huU
    have ae : a' = a := mem_singleton.mp aeq
    subst a'
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    obtain ⟨j, k, nij, nik, njk⟩ := other_labels i
    let Z := R \ (C j ∪ C k)
    have meaning (v : V) : v ∈ Z ↔ v ∈ R ∧ v ∉ C j ∧ v ∉ C k := by
      simp only [Z, mem_sdiff, mem_union, not_or]
    have ciZ : C i ⊆ Z := by
      intro x hx
      exact (meaning _).mpr ⟨sub i hx, Finset.disjoint_left.mp (disj i j nij) hx,
        Finset.disjoint_left.mp (disj i k nik) hx⟩
    have reachV : WalkIn G Z a v := by
      refine ⟨q, fun x hx => (meaning _).mpr ⟨hp x (hs hx), ?_, ?_⟩⟩
      · intro hj
        have eq := terminal x hx (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
        exact ((meaning _).mp (ciZ hi)).2.1 (eq ▸ hj)
      · intro hk
        have eq := terminal x hx (mem_biUnion.mpr ⟨k, mem_univ _, hk⟩)
        exact ((meaning _).mp (ciZ hi)).2.2 (eq ▸ hk)
    have reachCi (x : V) (hx : x ∈ C i) : WalkIn G Z a x :=
      reachV.trans (((children i).connected.2 v hi x hx).mono ciZ)
    obtain ⟨xj, hxj, yj, hyj, pj⟩ := bypass i j k nij nik njk
    obtain ⟨xk, hxk, yk, hyk, pk⟩ := bypass i k j nik nij njk.symm
    obtain ⟨w1, v1, start1, end1, edge1⟩ := bridge_leaving meaning pj (reachCi xj hxj) hyj
    have meaning' (v : V) : v ∈ Z ↔ v ∈ R ∧ v ∉ C k ∧ v ∉ C j := by
      rw [meaning]
      tauto
    obtain ⟨w2, v2, start2, end2, edge2⟩ := bridge_leaving meaning' pk (reachCi xk hxk) hyk
    obtain ⟨M1⟩ := ih j end1
    obtain ⟨M2⟩ := ih k end2
    let host : Finset V := Z.filter (WalkIn G Z a)
    have memHost (x : V) : x ∈ host ↔ WalkIn G Z a x := by
      refine ⟨fun hx => (mem_filter.mp hx).2, fun hx => ?_⟩
      obtain ⟨p, hp⟩ := hx
      exact mem_filter.mpr ⟨hp _ p.end_mem_support, p, hp⟩
    have aZ : a ∈ Z := by
      obtain ⟨p, hp⟩ := reachV
      exact hp _ p.start_mem_support
    have hostConn : RegionConnected G host := by
      refine ⟨⟨a, (memHost _).mpr (.nil aZ)⟩, ?_⟩
      intro x hx y hy
      have lift {v : V} (h : WalkIn G Z a v) : WalkIn G host a v := by
        obtain ⟨p, hp⟩ := h
        refine ⟨p, fun u hu => (memHost u).mpr ⟨p.takeUntil u hu, fun x hx => ?_⟩⟩
        exact hp x (p.support_takeUntil_subset_support hu hx)
      exact (lift ((memHost _).mp hx)).symm.trans (lift ((memHost _).mp hy))
    let part (b : Bool) : OrdinaryMinorModel G (Binary.source h) (Binary.target h) :=
      if b then M2.model else M1.model
    let branch : Binary.Node (h + 1) → Set V
      | none => host
      | some (b, x) => (part b).branch x
    have partIn (b : Bool) (x : Binary.Node h) {z : V} (hz : z ∈ (part b).branch x) :
        z ∈ (if b then C k else C j) := by
      cases b
      · exact M1.inside x _ hz
      · exact M2.inside x _ hz
    have separateHost (b : Bool) (x : Binary.Node h) (z : V)
        (hz : z ∈ host) (h' : z ∈ (part b).branch x) : False := by
      have no := (meaning _).mp (mem_filter.mp hz).1
      have partmem := partIn b x h'
      cases b
      · exact no.2.1 partmem
      · exact no.2.2 partmem
    refine ⟨⟨{
      branch := branch
      connected := ?_
      disjoint := ?_
      edge_ne := fun e => (Binary.edge_adj (h + 1) e).ne
      between := ?_ }, ?_, ?_⟩⟩
    · intro x
      rcases x with _ | ⟨b, x⟩
      · exact hostConn.induce_connected
      · exact (part b).connected x
    · intro x y ne
      rcases x with _ | ⟨b, x⟩ <;> rcases y with _ | ⟨c, y⟩
      · exact (ne rfl).elim
      · exact Set.disjoint_left.mpr (separateHost c y)
      · exact (Set.disjoint_left.mpr (separateHost b x)).symm
      · by_cases eq : b = c
        · subst c
          exact (part b).disjoint x y (fun he => ne (congrArg (Binary.child b) he))
        · refine Set.disjoint_left.mpr fun z hx hy => ?_
          have left := partIn b x hx
          have right := partIn c y hy
          cases b <;> cases c
          · exact (eq rfl).elim
          · exact Finset.disjoint_left.mp (disj j k njk) left right
          · exact Finset.disjoint_left.mp (disj k j njk.symm) left right
          · exact (eq rfl).elim
    · intro e
      rcases e with b | ⟨b, e⟩
      · cases b
        · exact ⟨w1, (memHost _).mpr start1, v1, M1.root_mem, edge1⟩
        · exact ⟨w2, (memHost _).mpr start2, v2, M2.root_mem, edge2⟩
      · exact (part b).between e
    · intro x v hv
      rcases x with _ | ⟨b, x⟩
      · have hv' : v ∈ host := hv
        exact ((meaning _).mp (mem_filter.mp hv').1).1
      · have hPart := partIn b x hv
        cases b
        · exact sub j hPart
        · exact sub k hPart
    · exact (memHost _).mpr (.nil aZ)

/-- The recursive witness supplies the actual subdivision with the original edge indexing. -/
theorem binary_subdivision {h : ℕ} {R : Finset V} (witness : ForkWitness G h R) :
    Nonempty (TopologicalModel G (Binary.source h) (Binary.target h)) := by
  obtain ⟨a, ha⟩ := witness.connected.1
  obtain ⟨M⟩ := witness.rooted_minor ha
  have hc (v : Binary.Node h) := Binary.children h v
  have hp (v : Binary.Node h) := Binary.parents h v
  exact M.model.exists_topological (fun v => by have h1 := hc v; have h2 := hp v; omega)

end ForkWitness
end DoubleTreeMinors
