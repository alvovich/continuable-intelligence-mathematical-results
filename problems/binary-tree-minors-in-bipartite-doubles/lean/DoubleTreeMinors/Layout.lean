import DoubleTreeMinors.Buffer
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Order.Extension.Linear

/-! # Exact finite pathwidth and vertex separation on original base vertices -/

namespace DoubleTreeMinors

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite path decompositions of width at most the given value. -/
def HasPathwidthAtMost (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ l, ∃ D : PathBags (I := Fin l) G, ∀ i, (D.bag i).card ≤ w + 1

/-- An order of the actual base vertices, without measured widths supplied. -/
abbrev Layout (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

def initialVertices (e : Layout V) (i : ℕ) : Finset V :=
  univ.filter fun v => (e v).val < i

omit [DecidableEq V] in
@[simp] theorem mem_prefix (e : Layout V) (i : ℕ) (v : V) :
    v ∈ initialVertices e i ↔ (e v).val < i := by simp [initialVertices]

open scoped Classical in
/-- Vertices of an initial segment that have a neighbor outside it. -/
noncomputable def internalBoundary (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S.filter fun u => ∃ v ∉ S, G.Adj u v

@[simp] theorem mem_internalBoundary (G : SimpleGraph V) (S : Finset V) (u : V) :
    u ∈ internalBoundary G S ↔ u ∈ S ∧ ∃ v ∉ S, G.Adj u v := by
  simp [internalBoundary]

private theorem boundary_prefix_steps (G : SimpleGraph V) (e : Layout V) {w : ℕ}
    (h : ∀ i, (internalBoundary G (initialVertices e i)).card ≤ w) :
    HasPathwidthAtMost G w := by
  let bag (i : Fin (Fintype.card V)) :=
    insert (e.symm i) (internalBoundary G (initialVertices e i.val))
  have mem_bag (v : V) (i : Fin (Fintype.card V)) :
      v ∈ bag i ↔ (e v).val = i.val ∨
        (e v).val < i.val ∧ ∃ u, i.val ≤ (e u).val ∧ G.Adj v u := by
    simp only [bag, mem_insert, mem_internalBoundary, mem_prefix, not_lt]
    constructor
    · rintro (equality | active)
      · exact Or.inl (congrArg Fin.val (e.eq_symm_apply.mp equality))
      · exact Or.inr active
    · rintro (equality | active)
      · exact Or.inl (e.eq_symm_apply.mpr (Fin.ext equality))
      · exact Or.inr active
  let D : PathBags (I := Fin (Fintype.card V)) G :=
    { bag := bag
      covers := fun v => ⟨e v, (mem_bag v (e v)).mpr (Or.inl rfl)⟩
      edge := by
        intro u v edge
        have diff : e u ≠ e v := fun eq => edge.ne (e.injective eq)
        rcases lt_or_gt_of_ne diff with hu | hv
        · exact ⟨e v, (mem_bag u (e v)).mpr (Or.inr ⟨hu, v, le_rfl, edge⟩),
            (mem_bag v (e v)).mpr (Or.inl rfl)⟩
        · exact ⟨e u, (mem_bag u (e u)).mpr (Or.inl rfl),
            (mem_bag v (e u)).mpr (Or.inr ⟨hv, u, le_rfl, edge.symm⟩)⟩
      interval := by
        intro v i j k hij hjk hi hk
        have hlow : (e v).val ≤ i.val := by
          rcases (mem_bag v i).mp hi with eq | live
          · exact eq.le
          · exact live.1.le
        have hlow' : (e v).val ≤ j.val := hlow.trans hij
        apply (mem_bag v j).mpr
        by_cases eq : (e v).val = j.val
        · exact Or.inl eq
        · refine Or.inr ⟨lt_of_le_of_ne hlow' eq, ?_⟩
          rcases (mem_bag v k).mp hk with hk | hk
          · exact (eq (le_antisymm hlow' (hk ▸ hjk))).elim
          · obtain ⟨u, hu, edge⟩ := hk.2
            exact ⟨u, hjk.trans hu, edge⟩ }
  refine ⟨_, D, fun i => ?_⟩
  change (bag i).card ≤ w + 1
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (h i.val) _)

private theorem layout_from_bags (G : SimpleGraph V) (w : ℕ)
    (good : HasPathwidthAtMost G w) :
    ∃ e : Layout V, ∀ i, (internalBoundary G (initialVertices e i)).card ≤ w := by
  classical
  obtain ⟨l, D, hb⟩ := good
  let indexSet (v : V) : Finset (Fin l) := univ.filter fun i => v ∈ D.bag i
  have nonempty (v : V) : (indexSet v).Nonempty := by
    obtain ⟨i, hi⟩ := D.covers v
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let first (v : V) := (indexSet v).min' (nonempty v)
  have first_mem (v : V) : v ∈ D.bag (first v) :=
    (mem_filter.mp (show first v ∈ univ.filter (fun i => v ∈ D.bag i) from
      min'_mem (indexSet v) (nonempty v))).2
  have first_le (v : V) (i : Fin l) (h : v ∈ D.bag i) : first v ≤ i :=
    min'_le (indexSet v) i (by exact mem_filter.mpr ⟨mem_univ _, h⟩)
  let e0 := Fintype.equivFin V
  let rank (v : V) : Fin l ×ₗ Fin (Fintype.card V) := toLex (first v, e0 v)
  have rinj : Function.Injective rank := fun _ _ h =>
    e0.injective (congrArg (fun p => (ofLex p).2) h)
  let : LinearOrder V := LinearOrder.lift' rank rinj
  let eo : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let e : Layout V := eo.toEquiv
  have first_le_rank {u v : V} (h : e u ≤ e v) : first u ≤ first v := by
    have hh : rank u ≤ rank v := eo.le_iff_le.mp h
    rcases Prod.Lex.toLex_le_toLex.mp hh with less | ⟨eq, _⟩
    · exact less.le
    · exact eq.le
  refine ⟨e, fun i => ?_⟩
  by_cases hi : i < Fintype.card V
  · let marker := e.symm ⟨i, hi⟩
    have rank_marker : (e marker).val = i := by simp [marker]
    have hnot : marker ∉ internalBoundary G (initialVertices e i) := by
      intro h
      have hm := (mem_internalBoundary _ _ _).mp h
      have hlt := (mem_prefix _ _ _).mp hm.1
      omega
    have cover :
        insert marker (internalBoundary G (initialVertices e i)) ⊆ D.bag (first marker) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hd
      · exact first_mem _
      obtain ⟨hv, u, hu, edge⟩ := (mem_internalBoundary _ _ _).mp hd
      have rlt := (mem_prefix _ _ _).mp hv
      have rge : i ≤ (e u).val := le_of_not_gt fun h => hu ((mem_prefix _ _ _).mpr h)
      obtain ⟨j, hovers, hu'⟩ := D.edge edge
      refine D.interval (first_le_rank (show e v ≤ e marker from by
          change (e v).val ≤ (e marker).val
          omega)) ?_ (first_mem v) hovers
      apply (first_le_rank (show e marker ≤ e u from by
        change (e marker).val ≤ (e u).val
        omega)).trans (first_le _ _ hu')
    have hcap := (card_le_card cover).trans (hb (first marker))
    rw [card_insert_of_notMem hnot] at hcap
    omega
  · have all : initialVertices e i = univ := by
      ext v
      simp only [mem_prefix, mem_univ, iff_true]
      have hv := (e v).isLt
      omega
    have empty : internalBoundary G (initialVertices e i) = ∅ := by
      ext v
      simp [all]
    rw [empty, card_empty]
    exact Nat.zero_le _

/-- Kinnersley's vertex-separation equivalence, with the exact additive convention. -/
theorem width_iff_internal_boundary (G : SimpleGraph V) (w : ℕ) :
    HasPathwidthAtMost G w ↔
      ∃ e : Layout V, ∀ i, (internalBoundary G (initialVertices e i)).card ≤ w :=
  ⟨layout_from_bags G w, fun ⟨e, h⟩ => boundary_prefix_steps G e h⟩


/-- The external and internal boundaries of complementary vertex sets agree. -/
theorem boundary_eq_internal_compl (G : SimpleGraph V) (S : Finset V) :
    boundary G S = internalBoundary G Sᶜ := by
  classical
  ext v
  simp only [boundary, mem_filter, mem_univ, true_and, mem_internalBoundary, mem_compl,
    not_not, and_congr_right_iff]
  intro _
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

private theorem reverse_initialVertices (e : Layout V) (i : ℕ) :
    initialVertices (e.trans Fin.revPerm) i =
      (initialVertices e (Fintype.card V - i))ᶜ := by
  ext v
  simp only [mem_prefix, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, mem_compl, not_lt]
  have h := (e v).isLt
  omega

/-- External-boundary form of vertex separation used by the route on the double. -/
theorem width_iff_external_boundary (G : SimpleGraph V) (w : ℕ) :
    HasPathwidthAtMost G w ↔
      ∃ e : Layout V, ∀ i, (boundary G (initialVertices e i)).card ≤ w := by
  rw [width_iff_internal_boundary]
  constructor
  · rintro ⟨e, h⟩
    refine ⟨e.trans Fin.revPerm, fun i => ?_⟩
    rw [reverse_initialVertices, boundary_eq_internal_compl, compl_compl]
    exact h _
  · rintro ⟨e, h⟩
    refine ⟨e.trans Fin.revPerm, fun i => ?_⟩
    rw [reverse_initialVertices, ← boundary_eq_internal_compl]
    exact h _

end DoubleTreeMinors
