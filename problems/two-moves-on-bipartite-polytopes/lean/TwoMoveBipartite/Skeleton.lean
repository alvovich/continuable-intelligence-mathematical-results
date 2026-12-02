import TwoMoveBipartite.Disconnected
import TwoMoveBipartite.Threshold

/-! # Transfer the threshold-two criterion to the geometric polytope skeleton -/

namespace TwoMoveBipartite

open Finset Set
open scoped symmDiff

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Every zero-one incidence vector is an actual extreme point of the hull. -/
theorem incidence_extreme {I : Finset V} (hi : Independent G I) :
    incidence I ∈ (independentPolytope G).extremePoints ℝ := by
  refine ⟨incidence_mem_polytope hi, ?_⟩
  intro x hx y hy hxI
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hxI
  funext v
  have eh := congrFun heq v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at eh
  have h0x := polytope_nonnegative hx v
  have h1x := polytope_le_one hx v
  have h0y := polytope_nonnegative hy v
  have h1y := polytope_le_one hy v
  by_cases hv : v ∈ I
  · rw [incidence_apply_mem hv] at eh ⊢
    by_contra ne
    have hlt : x v < 1 := lt_of_le_of_ne h1x ne
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h1y), mul_pos ha (sub_pos.mpr hlt)]
  · rw [incidence_apply_notMem hv] at eh ⊢
    by_contra hn
    have hpos : 0 < x v := lt_of_le_of_ne h0x (Ne.symm hn)
    nlinarith [mul_pos ha hpos, mul_nonneg hb.le h0y]

theorem independentPolytope_vertices :
    (independentPolytope G).extremePoints ℝ =
      Set.range (fun I : {I : Finset V // Independent G I} => incidence I.1) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨I, rfl⟩
  exact incidence_extreme G I.2

abbrev PolytopeVertex := {v // v ∈ (independentPolytope G).extremePoints ℝ}

/-- The graph of one-dimensional exposed faces of the actual independent-set hull. -/
def polytopeSkeleton : SimpleGraph (PolytopeVertex G) where
  Adj x y := x ≠ y ∧ IsExposed ℝ (independentPolytope G) (segment ℝ x.1 y.1)
  symm := ⟨fun x y h => ⟨h.1.symm, segment_symm ℝ x.1 y.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The canonical inclusion of a specified independent set in the actual vertex type. -/
def asVertex (I : {I : Finset V // Independent G I}) : PolytopeVertex G :=
  ⟨incidence I.1, incidence_extreme G I.2⟩

theorem asVertex_injective : Function.Injective (asVertex G) := by
  intro I J eq
  exact Subtype.ext (incidence_injective (congrArg Subtype.val eq))

theorem asVertex_surjective : Function.Surjective (asVertex G) := by
  rintro ⟨x, hx⟩
  rw [independentPolytope_vertices] at hx
  obtain ⟨I, rfl⟩ := hx
  exact ⟨I, rfl⟩

variable [Finite V]

theorem asVertex_adj_iff (I J : {I : Finset V // Independent G I}) :
    (polytopeSkeleton G).Adj (asVertex G I) (asVertex G J) ↔ Move G I.1 J.1 := by
  rw [← polytopeEdge_iff_connected_difference I.2 J.2]
  constructor
  · exact fun h => ⟨fun e => h.1 (congrArg (asVertex G) (Subtype.ext e)), h.2⟩
  · exact fun h => ⟨fun e => h.1 (congrArg Subtype.val (asVertex_injective G e)), h.2⟩

section ShortWalk
variable {X : Type*} {K : SimpleGraph X} {x y : X}

/-- A walk of length at most two has only the zero, one, and two edge alternatives. -/
theorem _root_.SimpleGraph.exists_walk_length_le_two :
    (∃ p : K.Walk x y, p.length ≤ 2) ↔ x = y ∨ K.Adj x y ∨ ∃ z, K.Adj x z ∧ K.Adj y z := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h p =>
      cases p with
      | nil => exact Or.inr (Or.inl h)
      | cons h' p =>
        cases p with
        | nil => exact Or.inr (Or.inr ⟨_, h, h'.symm⟩)
        | cons hh p =>
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
  · rintro (rfl | h | ⟨z, hx, hy⟩)
    · exact ⟨.nil, Nat.zero_le _⟩
    · exact ⟨.cons h .nil, Nat.le_succ _⟩
    · exact ⟨.cons hx (.cons hy.symm .nil), le_rfl⟩

end ShortWalk

/-- The original combinatorial threshold is exactly geometric short-walk existence. -/
theorem polytope_walk_two_iff {I J : {I : Finset V // Independent G I}} :
    (∃ p : (polytopeSkeleton G).Walk (asVertex G I) (asVertex G J), p.length ≤ 2) ↔
      WithinTwo (Independent G) G I.1 J.1 := by
  rw [SimpleGraph.exists_walk_length_le_two, WithinTwo]
  constructor
  · rintro (h | h | ⟨Z, hi, hj⟩)
    · exact Or.inl (congrArg Subtype.val (asVertex_injective G h))
    · exact Or.inr (Or.inl ((asVertex_adj_iff G I J).mp h))
    · obtain ⟨Z, rfl⟩ := asVertex_surjective G Z
      exact Or.inr (Or.inr ⟨Z.1, Z.2, (asVertex_adj_iff G I Z).mp hi,
        (asVertex_adj_iff G J Z).mp hj⟩)
  · rintro (h | h | ⟨Z, hz, hi, hj⟩)
    · exact Or.inl (congrArg (asVertex G) (Subtype.ext h))
    · exact Or.inr (Or.inl ((asVertex_adj_iff G I J).mpr h))
    · exact Or.inr (Or.inr ⟨asVertex G ⟨Z, hz⟩, (asVertex_adj_iff G I ⟨Z, hz⟩).mpr hi,
        (asVertex_adj_iff G J ⟨Z, hz⟩).mpr hj⟩)

end TwoMoveBipartite
