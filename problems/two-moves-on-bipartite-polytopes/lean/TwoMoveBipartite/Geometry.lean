import TwoMoveBipartite.Model
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # The independent-set polytope on the original incidence vectors -/

namespace TwoMoveBipartite

open Finset Set
open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- The actual zero-one point of the ambient coordinate space. -/
def incidence (I : Finset V) : V → ℝ := fun v => if v ∈ I then 1 else 0

theorem incidence_apply_mem {I : Finset V} {v : V} (h : v ∈ I) : incidence I v = 1 :=
  if_pos h

theorem incidence_apply_notMem {I : Finset V} {v : V} (h : v ∉ I) : incidence I v = 0 :=
  if_neg h

theorem incidence_injective : Function.Injective (incidence : Finset V → V → ℝ) := by
  intro I J h
  ext v
  have e := congrFun h v
  by_cases hi : v ∈ I <;> by_cases hj : v ∈ J <;> simp_all [incidence]

/-- The convex hull of the independent-set incidence vectors. -/
def independentPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ (Set.range fun I : {I : Finset V // Independent G I} => incidence I.1)

theorem incidence_mem_polytope {G : SimpleGraph V} {I : Finset V} (h : Independent G I) :
    incidence I ∈ independentPolytope G :=
  subset_convexHull ℝ _ ⟨⟨I, h⟩, rfl⟩

theorem convex_independentPolytope (G : SimpleGraph V) : Convex ℝ (independentPolytope G) :=
  convex_convexHull ℝ _

/-- A one-dimensional face of the actual polytope, on the two distinct incidence vertices. -/
def PolytopeEdge (G : SimpleGraph V) (I J : Finset V) : Prop :=
  I ≠ J ∧ IsExposed ℝ (independentPolytope G) (segment ℝ (incidence I) (incidence J))

/-- A coordinate evaluation as a continuous linear form. -/
def coordinate (v : V) : (V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj v

omit [DecidableEq V] in
@[simp]
theorem coordinate_apply (v : V) (x : V → ℝ) : coordinate v x = x v := rfl

theorem bound_on_polytope {G : SimpleGraph V} (l : (V → ℝ) →L[ℝ] ℝ) (b : ℝ)
    (h : ∀ I : Finset V, Independent G I → l (incidence I) ≤ b)
    {x : V → ℝ} (hx : x ∈ independentPolytope G) :
    l x ≤ b := by
  apply (convexHull_min (s := Set.range fun I : {I : Finset V // Independent G I} =>
    incidence I.1) (t := {z | l z ≤ b}) ?_ (convex_halfSpace_le l.toLinearMap.isLinear b)) hx
  rintro _ ⟨I, rfl⟩
  exact h _ I.2

theorem polytope_nonnegative {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ independentPolytope G)
    (v : V) : 0 ≤ x v := by
  have h := bound_on_polytope (-coordinate v) 0 (G := G) (by
    intro I _
    by_cases h : v ∈ I <;> simp [incidence, h]) hx
  simpa only [neg_apply, coordinate_apply, neg_nonpos] using h

theorem polytope_le_one {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ independentPolytope G)
    (v : V) : x v ≤ 1 := by
  exact bound_on_polytope (coordinate v) 1 (by
    intro I _
    by_cases h : v ∈ I <;> simp [incidence, h]) hx

theorem independent_incidence_at_least_one {G : SimpleGraph V} {I J : Finset V}
    (hi : Independent G I) (hj : Independent G J)
    {u v : V} (hu : u ∈ I ∆ J) (hv : v ∈ I ∆ J) (e : G.Adj u v) :
    incidence I u + incidence I v = 1 ∧ incidence J u + incidence J v = 1 := by
  rcases mem_symmDiff.mp hu with hiu | hju <;> rcases mem_symmDiff.mp hv with hiv | hjv
  · exact (hi hiu.1 hiv.1 e).elim
  · simp only [incidence, if_pos hiu.1, if_neg hjv.2, if_neg hiu.2, if_pos hjv.1,
      add_zero, zero_add, and_self]
  · simp only [incidence, if_pos hiv.1, if_neg hju.2, if_neg hiv.2, if_pos hju.1,
      add_zero, zero_add, and_self]
  · exact (hj hju.1 hjv.1 e).elim

theorem polytope_adj_sum_le_one {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ independentPolytope G) {u v : V} (e : G.Adj u v) :
    x u + x v ≤ 1 := by
  have hs (I : Finset V) (hI : Independent G I) :
      (coordinate u + coordinate v) (incidence I) ≤ 1 := by
    by_cases hu : u ∈ I
    · have hv : v ∉ I := fun hv => hI hu hv e
      simp [incidence, hu, hv]
    · by_cases hv : v ∈ I <;> simp [incidence, hu, hv]
  simpa only [add_apply, coordinate_apply] using
    bound_on_polytope (coordinate u + coordinate v) 1 hs hx

omit [DecidableEq V] in
/-- Simultaneous equality in a valid supporting linear inequality is exposed. -/
theorem linear_eq_exposed {P : Set (V → ℝ)} (l : (V → ℝ) →L[ℝ] ℝ) (b : ℝ)
    (bounded : ∀ x ∈ P, l x ≤ b) :
    IsExposed ℝ P {x | x ∈ P ∧ l x = b} := by
  rintro ⟨anchor, ha, he⟩
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨hP, hx⟩
    exact ⟨hP, fun y hy => hx ▸ bounded y hy⟩
  · rintro ⟨hx, sup⟩
    exact ⟨hx, le_antisymm (bounded x hx) (he ▸ sup anchor ha)⟩

end TwoMoveBipartite
