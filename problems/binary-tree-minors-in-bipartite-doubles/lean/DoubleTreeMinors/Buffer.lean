import DoubleTreeMinors.BipartiteBarrier
import DoubleTreeMinors.Model
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-! # Boundary accounting and the sharp side-buffer bound -/

namespace DoubleTreeMinors

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The external vertex boundary of a set. -/
noncomputable def boundary (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v

/-- Right neighbors, projected onto the base vertex type. -/
noncomputable def oppositeNeighbors (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ u ∈ S, (double G).Adj (u, false) (v, true)

lemma oppositeNeighbors_eq (G : SimpleGraph V) (S : Finset V) :
    oppositeNeighbors G S = S ∪ boundary G S := by
  classical
  ext v
  simp only [oppositeNeighbors, boundary, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨u, hu, h⟩
    rcases ((double_adj G _ _).mp h).2 with rfl | h
    · exact Or.inl hu
    · by_cases hv : v ∈ S
      · exact Or.inl hv
      · exact Or.inr ⟨hv, u, hu, h⟩
  · rintro (hv | ⟨_, u, hu, h⟩)
    · exact ⟨v, hv, matching_adj v false⟩
    · exact ⟨u, hu, cross_adj (Or.inr h) false⟩

lemma oppositeNeighbors_card (G : SimpleGraph V) (S : Finset V) :
    (oppositeNeighbors G S).card = S.card + (boundary G S).card := by
  classical
  rw [oppositeNeighbors_eq, card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hs hb => (mem_filter.mp hb).2.1 hs

/-- The buffer peak of one monotone transition from a prefix of size `S.card - 1`,
when `S` is nonempty. -/
lemma prefix_peak (G : SimpleGraph V) (S : Finset V) (hS : S.Nonempty) :
    (oppositeNeighbors G S).card - (S.card - 1) = (boundary G S).card + 1 := by
  have hpos := card_pos.mpr hS
  rw [oppositeNeighbors_card]
  omega

omit [Fintype V] [DecidableEq V] in
/-- An excluded BTD model bounds the side buffer once the two cited graph-width inputs
are available. The forest-minor and subcubic conversion input gives a topological model
when `t - 1 ≤ p`. The monotone-route and vertex-separation input is `b = p + 1`. -/
theorem excluded_buffer_bound {W E : Type*} [Fintype E] [DecidableEq W]
    {G : SimpleGraph V} {source target : E → W} {b p t : ℕ}
    (hb : b = p + 1)
    (hdeg : ∀ x, ((univ : Finset E).filter fun e => source e = x).card ≤ 2)
    (hforest : t - 1 ≤ p → Nonempty (TopologicalModel G source target))
    (hfree : ¬ Nonempty (DoubleModel G source target (fun _ => True))) : b ≤ t - 1 := by
  by_contra! h
  have hp : t - 1 ≤ p := by omega
  obtain ⟨M⟩ := hforest hp
  let D := M.toDoubleModel hdeg
  apply hfree
  refine ⟨{ D with branch_shape := ?_ }⟩
  intro x
  rcases D.branch_shape x with he | ⟨a, q, hq, he, _, hs⟩
  · exact Or.inl he
  · exact Or.inr ⟨a, q, hq, he, trivial, hs⟩

omit [DecidableEq V] in
/-- In a double model the false-side vertices of the branch pieces are distinct. -/
theorem DoubleModel.card_le {W E : Type*} [Fintype W] {G : SimpleGraph V}
    {source target : E → W} {allowedLength : ℕ → Prop}
    (M : DoubleModel G source target allowedLength) :
    Fintype.card W ≤ Fintype.card V := by
  classical
  have hs (w : W) : ∃ v, (v, false) ∈ M.branch w := by
    rcases M.branch_shape w with ⟨x, y, hxy, h⟩ | ⟨x, cycle, _, _, _, h⟩
    · rw [h]
      rcases x with ⟨x, s⟩
      rcases y with ⟨y, t⟩
      cases s <;> cases t <;> simp_all [double_adj]
    · rw [h]
      rcases x with ⟨x, s⟩
      cases s
      · exact ⟨x, cycle.start_mem_support⟩
      · cases cycle with
        | nil => simp_all
        | @cons _ y _ hadj q =>
          rcases y with ⟨y, side⟩
          have hside : side = false := by
            have hn := ((double_adj G _ _).mp hadj).1
            cases side <;> simp_all
          subst side
          exact ⟨y, List.mem_cons_of_mem _ q.start_mem_support⟩
  choose pick hpick using hs
  exact Fintype.card_le_of_injective pick fun a b hab => by
    by_contra hne
    exact Set.disjoint_left.mp (M.branch_disjoint a b hne) (hpick a) (hab ▸ hpick b)

lemma complete_boundary_card (S : Finset V) (hS : S.Nonempty) :
    (boundary (⊤ : SimpleGraph V) S).card = Fintype.card V - S.card := by
  classical
  have he : boundary (⊤ : SimpleGraph V) S = univ \ S := by
    ext v
    simp only [boundary, mem_filter, mem_univ, true_and, mem_sdiff, SimpleGraph.top_adj]
    constructor
    · exact And.left
    · intro hv
      obtain ⟨u, hu⟩ := hS
      exact ⟨hv, u, hu, fun h => hv (h ▸ hu)⟩
  rw [he, card_sdiff_of_subset (subset_univ S), card_univ]

section CompleteDouble

omit [DecidableEq V]

/-- A whole bipartite side, indexed by its copy label. -/
def side (s : Bool) : Finset (Copy V) :=
  (univ : Finset V) ×ˢ {s}

private theorem side_card (s : Bool) : (side (V := V) s).card = Fintype.card V := by
  simp [side]

private theorem sides_disjoint : Disjoint (side (V := V) false) (side true) := by
  simp [disjoint_left, side]

private theorem top_double_cover_iff (C : Finset (Copy V)) :
    (double (⊤ : SimpleGraph V)).IsVertexCover (C : Set (Copy V)) ↔
      C ∈ BipartiteBarrier.sufficientFamily (side (V := V) false) (side true) := by
  classical
  rw [← BipartiteBarrier.hitting_iff]
  constructor
  · intro h l hl r hr
    have hl' : l.2 = false := mem_singleton.mp (mem_product.mp hl).2
    have hr' : r.2 = true := mem_singleton.mp (mem_product.mp hr).2
    have he : (double (⊤ : SimpleGraph V)).Adj l r :=
      (double_adj _ _ _).mpr ⟨by simp [hl', hr'], by exact eq_or_ne _ _⟩
    exact h he
  · intro h l r he
    have hside := ((double_adj _ _ _).mp he).1
    have mem_side {v : Copy V} {s : Bool} (hv : v.2 = s) : v ∈ side s :=
      mem_product.mpr ⟨mem_univ _, mem_singleton.mpr hv⟩
    cases hl : l.2 <;> cases hr : r.2
    · exact (hside (hl.trans hr.symm)).elim
    · exact h l (mem_side hl) r (mem_side hr)
    · exact (h r (mem_side hr) l (mem_side hl)).symm
    · exact (hside (hl.trans hr.symm)).elim

/-- On a complete base the exact two-support peak is the double's cover cap. -/
theorem complete_double_cover_route_iff (k : ℕ) :
    SupportReachability.Reach
        {C : Finset (Copy V) | (double (⊤ : SimpleGraph V)).IsVertexCover (↑C : Set (Copy V))}
        k (side (V := V) false) (side true) ↔ 2 * Fintype.card V ≤ k := by
  classical
  let L := side (V := V) false
  let R := side (V := V) true
  let F := BipartiteBarrier.sufficientFamily L R
  have families :
      {C : Finset (Copy V) | (double (⊤ : SimpleGraph V)).IsVertexCover (↑C : Set (Copy V))} =
        F := by
    ext C
    exact top_double_cover_iff C
  rw [families]
  have hpeak := BipartiteBarrier.disjoint_equal_sides_barrier L R (Fintype.card V)
    sides_disjoint (side_card false) (side_card true)
  exact (SupportBarriers.barrier_le_iff F (BipartiteBarrier.family_upward L R)
    ⟨L, Or.inl le_rfl⟩ ⟨R, Or.inr le_rfl⟩ k).symm.trans (by rw [hpeak])

end CompleteDouble

/-- A family of path-decomposition bags indexed by a linear order. -/
structure PathBags {X I : Type*} [LinearOrder I] (G : SimpleGraph X) where
  bag : I → Finset X
  covers : ∀ v, ∃ i, v ∈ bag i
  edge : ∀ {v w}, G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i
  interval : ∀ {v i j k}, i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j

namespace PathBags

variable {X I : Type*} [LinearOrder I] {G : SimpleGraph X}

/-- Double every bag along with its graph. -/
protected def double (D : PathBags (I := I) G) : PathBags (I := I) (double G) where
  bag i := (D.bag i) ×ˢ Finset.univ
  covers v := by
    obtain ⟨i, hi⟩ := D.covers v.1
    exact ⟨i, mem_product.mpr ⟨hi, mem_univ _⟩⟩
  edge := by
    intro v w h
    have hbase : ∃ i, v.1 ∈ D.bag i ∧ w.1 ∈ D.bag i := by
      rcases ((double_adj G _ _).mp h).2 with he | ha
      · obtain ⟨i, hi⟩ := D.covers v.1
        exact ⟨i, hi, he ▸ hi⟩
      · exact D.edge ha
    obtain ⟨i, hv, hw⟩ := hbase
    exact ⟨i, mem_product.mpr ⟨hv, mem_univ _⟩, mem_product.mpr ⟨hw, mem_univ _⟩⟩
  interval hij hjk hi hk :=
    mem_product.mpr ⟨D.interval hij hjk (mem_product.mp hi).1 (mem_product.mp hk).1, mem_univ _⟩

lemma card_double (D : PathBags (I := I) G) (i : I) :
    (D.double.bag i).card = 2 * (D.bag i).card := by
  change ((D.bag i) ×ˢ (Finset.univ : Finset Bool)).card = _
  rw [card_product, card_univ]
  simp [Nat.mul_comm]

/-- Restrict each bag to the vertices of an induced subgraph. -/
protected noncomputable def induce (D : PathBags (I := I) G) (S : Set X) :
    PathBags (I := I) (G.induce S) := by
  classical
  let bag' (i : I) := (D.bag i).subtype (· ∈ S)
  exact {
    bag := bag'
    covers := fun v => by simpa [bag'] using D.covers v.1
    edge := fun h => by simpa [bag'] using D.edge h
    interval := fun hij hjk hi hk => by
      simpa [bag'] using D.interval hij hjk (mem_subtype.mp hi) (mem_subtype.mp hk) }

lemma card_induce_le (D : PathBags (I := I) G) (S : Set X) (i : I) :
    ((D.induce S).bag i).card ≤ (D.bag i).card := by
  classical
  apply card_le_card_of_injOn Subtype.val
  · intro v hv
    exact mem_subtype.mp hv
  · exact Subtype.val_injective.injOn

/-- The bag sizes in an induced subgraph of a double are at most twice the base bag sizes. -/
theorem card_induced_double (D : PathBags (I := I) G) (S : Set (Copy X)) (i : I) :
    ((D.double.induce S).bag i).card ≤ 2 * (D.bag i).card := by
  rw [← D.card_double]
  exact D.double.card_induce_le S i

end PathBags

end DoubleTreeMinors
