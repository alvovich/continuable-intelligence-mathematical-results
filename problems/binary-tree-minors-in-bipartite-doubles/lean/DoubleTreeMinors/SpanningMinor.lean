import DoubleTreeMinors.Pullback
import DoubleTreeMinors.Minor
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # A minor model which meets every designated boundary through its branches -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Separation

variable {V W : Type*} [DecidableEq V] {G : SimpleGraph V} {T : SimpleGraph W}

/-- A minor model inside a left region, with each branch touching its boundary. -/
structure SpanningMinor (S : Separation G) (T : SimpleGraph W) where
  branch : W → Set V
  inside : ∀ x v, v ∈ branch x → v ∈ S.left
  connected : ∀ x, (G.induce (branch x)).Connected
  disjoint : ∀ x y, x ≠ y → Disjoint (branch x) (branch y)
  between : ∀ {x y}, T.Adj x y → ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v
  touches : ∀ x, ∃ v ∈ S.middle, v ∈ branch x

variable {S P : Separation G}

namespace SpanningMinor

/-- Forgetting the distinguished boundary turns a spanning model into an ordinary model. -/
def ordinary {E : Type*} {source target : E → W} (M : SpanningMinor S T)
    (edges : ∀ e, T.Adj (source e) (target e)) :
    OrdinaryMinorModel G source target where
  branch := M.branch
  connected := M.connected
  disjoint := M.disjoint
  edge_ne e := (edges e).ne
  between e := M.between (edges e)

/-- Disjoint trimmed paths extend every old branch to the new separating set. -/
noncomputable def extend (M : SpanningMinor S T) (L : Linkage S P S.middle.card)
    (hord : S.Before P) : SpanningMinor P T := by
  classical
  choose old hOld hTouch using M.touches
  choose idx hIdx using fun x => L.src_exhausts le_rfl (hOld x)
  let new (x : W) : Set V := M.branch x ∪ vertices (L.path (idx x))
  have index_inj : Function.Injective idx := by
    intro x y eq
    by_contra neq
    have h : old x = old y := (hIdx x).symm.trans ((congrArg L.src eq).trans (hIdx y))
    exact Set.disjoint_left.mp (M.disjoint x y neq) (hTouch x) (h.symm ▸ hTouch y)
  have cross {x y : W} (hne : x ≠ y) (v : V) (h₁ : v ∈ M.branch x)
      (h₂ : v ∈ vertices (L.path (idx y))) : False := by
    have eq := (L.left_only _ _ h₂ (M.inside x v h₁)).trans (hIdx y)
    exact Set.disjoint_left.mp (M.disjoint x y hne) h₁ (eq.symm ▸ hTouch y)
  exact {
    branch := new
    inside := fun x v h => h.elim (fun hv => hord.1 (M.inside x v hv))
      (fun hv => (L.inside _ _ hv).1)
    connected := fun x => by
      apply SimpleGraph.induce_union_connected (M.connected x).preconnected
        (L.path (idx x)).connected_induce_support.preconnected
      refine ⟨old x, hTouch x, ?_⟩
      exact Eq.mp (congrArg (fun v => v ∈ (L.path (idx x)).support) (hIdx x))
        (L.path (idx x)).start_mem_support
    disjoint := fun x y ne => by
      refine Set.disjoint_left.mpr fun v hx hy => ?_
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Set.disjoint_left.mp (M.disjoint x y ne) hx hy
      · exact cross ne v hx hy
      · exact cross ne.symm v hy hx
      · exact Set.disjoint_left.mp (L.disjoint _ _ (index_inj.ne ne)) hx hy
    between := fun e => by
      obtain ⟨u, hu, v, hv, he⟩ := M.between e
      exact ⟨u, Or.inl hu, v, Or.inl hv, he⟩
    touches := fun x => ⟨L.dst (idx x), L.dst_mem _, Or.inr (L.path (idx x)).end_mem_support⟩ }

section Add

variable {leaf : W} {v : V}
variable (M : SpanningMinor S (T.induce ({leaf}ᶜ : Set W)))

/-- Add one original leaf branch as a fresh singleton of the host graph. -/
noncomputable def addLeaf (right : v ∈ S.right) (fresh : v ∉ S.left)
    (attached : ∀ {x : W} (ne : x ≠ leaf), T.Adj leaf x →
      ∃ u ∈ M.branch ⟨x, ne⟩, G.Adj v u) :
    SpanningMinor (S.adjoin v right) T := by
  classical
  let branch (x : W) : Set V := if ne : x = leaf then {v} else M.branch ⟨x, ne⟩
  have leafBranch : branch leaf = {v} := dif_pos rfl
  have oldBranch {x : W} (ne : x ≠ leaf) : branch x = M.branch ⟨x, ne⟩ := dif_neg ne
  refine {
    branch := branch
    inside := ?_
    connected := ?_
    disjoint := ?_
    between := ?_
    touches := ?_
  }
  · intro x u hu
    by_cases eq : x = leaf
    · subst x
      simp only [leafBranch, Set.mem_singleton_iff] at hu
      subst u
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (M.inside ⟨x, eq⟩ u (oldBranch eq ▸ hu))
  · intro x
    by_cases eq : x = leaf
    · subst x
      rw [leafBranch]
      have he : {x | x ∈ (Walk.nil : G.Walk v v).support} = ({v} : Set V) := by
        ext x
        simp
      rw [← he]
      exact (Walk.nil : G.Walk v v).connected_induce_support
    · rw [oldBranch eq]
      exact M.connected _
  · intro x y neq
    have disj {x : W} (ne : x ≠ leaf) : Disjoint ({v} : Set V) (M.branch ⟨x, ne⟩) := by
      refine Set.disjoint_left.mpr fun u hu hm => ?_
      obtain rfl := Set.mem_singleton_iff.mp hu
      exact fresh (M.inside _ _ hm)
    by_cases hx : x = leaf
    · subst x
      rw [leafBranch, oldBranch neq.symm]
      exact disj _
    · rw [oldBranch hx]
      by_cases hy : y = leaf
      · subst y
        rw [leafBranch]
        exact (disj hx).symm
      · rw [oldBranch hy]
        exact M.disjoint _ _ (fun he => neq (congrArg Subtype.val he))
  · intro x y edge
    by_cases hx : x = leaf
    · subst x
      rw [leafBranch, oldBranch edge.ne.symm]
      obtain ⟨u, hu, he⟩ := attached edge.ne.symm edge
      exact ⟨v, Set.mem_singleton _, u, hu, he⟩
    · rw [oldBranch hx]
      by_cases hy : y = leaf
      · subst y
        rw [leafBranch]
        obtain ⟨u, hu, he⟩ := attached hx edge.symm
        exact ⟨u, hu, v, Set.mem_singleton _, he.symm⟩
      · rw [oldBranch hy]
        exact M.between (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) edge
  · intro x
    rw [middle_adjoin]
    by_cases eq : x = leaf
    · subst x
      rw [leafBranch]
      exact ⟨v, mem_insert_self _ _, Set.mem_singleton _⟩
    · rw [oldBranch eq]
      obtain ⟨u, hu, hb⟩ := M.touches ⟨x, eq⟩
      exact ⟨u, mem_insert_of_mem hu, hb⟩

end Add
end SpanningMinor

/-- A maximal good separation must attach each boundary vertex to the undecomposed part. -/
theorem maximal_has_neighbor {w : ℕ} (hS : S.MaximalGood w) {u : V} (hu : u ∈ S.middle) :
    ∃ v ∈ S.right, v ∉ S.left ∧ G.Adj u v := by
  classical
  by_contra! hnone
  let S' := S.forget u (mem_inter.mp hu).1 hnone
  have extension : S.Extends S' := by
    refine ⟨⟨Subset.rfl, erase_subset _ _⟩, ?_⟩
    rw [show S'.middle = S.middle.erase u from middle_forget _ _ _ _]
    exact card_le_card (erase_subset _ _)
  have same := hS.2 S' extension (good_forget (mem_inter.mp hu).1 hnone hS.1)
  have hw := congrArg Separation.right same
  have : u ∈ S'.right := Eq.mpr (congrArg (fun A => u ∈ A) hw) (mem_inter.mp hu).2
  exact (notMem_erase u S.right) this

end DoubleTreeMinors.Separation
