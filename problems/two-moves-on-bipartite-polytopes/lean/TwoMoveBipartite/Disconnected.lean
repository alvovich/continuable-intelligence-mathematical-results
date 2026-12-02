import TwoMoveBipartite.ExposedSegment
import TwoMoveBipartite.Components

/-! # Disconnected support cannot be an edge of the actual convex hull -/

namespace TwoMoveBipartite

open Finset Set
open scoped symmDiff

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def replaceOn (C I J : Finset V) : Finset V := (I \ C) ∪ (J ∩ C)

private theorem mem_replaceOn {C I J : Finset V} {v : V} :
    v ∈ replaceOn C I J ↔ if v ∈ C then v ∈ J else v ∈ I := by
  by_cases h : v ∈ C <;> simp [replaceOn, h]

private theorem independent_replaceOn {I J C : Finset V} (hi : Independent G I)
    (hj : Independent G J)
    (closed : ∀ ⦃a b⦄, a ∈ C → b ∈ I ∆ J → G.Adj a b → b ∈ C) :
    Independent G (replaceOn C I J) := by
  intro a b ha hb e
  rw [mem_replaceOn] at ha hb
  have no_cross {u v : V} (hu : u ∈ C) (hv : v ∉ C) (huj : u ∈ J) (hvi : v ∈ I)
      (e : G.Adj u v) : False := by
    have hui : u ∉ I := fun hin => hi hin hvi e
    have hvj : v ∉ J := fun hin => hj huj hin e
    exact hv (closed hu (mem_symmDiff.mpr (Or.inl ⟨hvi, hvj⟩)) e)
  by_cases hca : a ∈ C <;> by_cases hcb : b ∈ C
  · rw [if_pos hca] at ha
    rw [if_pos hcb] at hb
    exact hj ha hb e
  · rw [if_pos hca] at ha
    rw [if_neg hcb] at hb
    exact no_cross hca hcb ha hb e
  · rw [if_neg hca] at ha
    rw [if_pos hcb] at hb
    exact no_cross hcb hca hb ha e.symm
  · rw [if_neg hca] at ha
    rw [if_neg hcb] at hb
    exact hi ha hb e

private theorem incidence_add_of_replaceOn (C I J : Finset V) :
    incidence I + incidence J = incidence (replaceOn C I J) + incidence (replaceOn C J I) := by
  funext v
  by_cases hv : v ∈ C
  · simp only [Pi.add_apply, incidence, mem_replaceOn, if_pos hv, add_comm]
  · simp only [Pi.add_apply, incidence, mem_replaceOn, if_neg hv]

private theorem replaceOn_ne_of_inside {I J C : Finset V} {v : V} (hv : v ∈ C)
    (hd : v ∈ I ∆ J) : replaceOn C I J ≠ I := by
  intro eq
  have hmem : v ∈ I ↔ v ∈ J :=
    (show v ∈ I ↔ v ∈ replaceOn C I J by rw [eq]).trans (by rw [mem_replaceOn, if_pos hv])
  rcases mem_symmDiff.mp hd with h | h
  · exact h.2 (hmem.mp h.1)
  · exact h.2 (hmem.mpr h.1)

private theorem replaceOn_ne_of_outside {I J C : Finset V} {v : V} (hv : v ∉ C)
    (hd : v ∈ I ∆ J) : replaceOn C I J ≠ J := by
  intro eq
  have hmem : v ∈ J ↔ v ∈ I :=
    (show v ∈ J ↔ v ∈ replaceOn C I J by rw [eq]).trans (by rw [mem_replaceOn, if_neg hv])
  rcases mem_symmDiff.mp hd with h | h
  · exact h.2 (hmem.mpr h.1)
  · exact h.2 (hmem.mp h.1)

theorem incidence_in_segment_only_endpoints {I J K : Finset V} (hne : I ≠ J)
    (hm : incidence K ∈ segment ℝ (incidence I) (incidence J)) : K = I ∨ K = J := by
  obtain ⟨a, b, _, _, hab, he⟩ := hm
  obtain ⟨v, hv⟩ := (symmDiff_nonempty.mpr hne)
  have weights : a = 0 ∨ b = 0 := by
    have h := congrFun he v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rcases mem_symmDiff.mp hv with h₀ | h₀ <;>
      by_cases hk : v ∈ K <;> simp [incidence, h₀.1, h₀.2, hk] at h <;>
      (first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
  rcases weights with ha | hb
  · have hb : b = 1 := by linarith
    exact Or.inr (incidence_injective (by
      simpa only [ha, hb, zero_smul, one_smul, zero_add] using he.symm))
  · have ha : a = 1 := by linarith
    exact Or.inl (incidence_injective (by
      simpa only [ha, hb, zero_smul, one_smul, add_zero] using he.symm))

/-- A disconnected difference fails even the defining extremeness of a polytope face. -/
theorem nonextreme_of_disconnected_difference {I J : Finset V} (hi : Independent G I)
    (hj : Independent G J) (hne : I ≠ J) (disconnected : ¬ Move G I J) :
    ¬ IsExtreme ℝ (independentPolytope G) (segment ℝ (incidence I) (incidence J)) := by
  intro extremal
  let D := I ∆ J
  obtain ⟨a, ha⟩ := symmDiff_nonempty.mpr hne
  let C := component G D a
  have aC : a ∈ C := mem_component.mpr (Within.refl ha)
  have have_other : ¬ D ⊆ C := by
    intro h
    exact disconnected ⟨a, ha, fun v hv => mem_component.mp (h hv)⟩
  obtain ⟨b, hb, nb⟩ := Finset.not_subset.mp have_other
  let K := replaceOn C I J
  let L := replaceOn C J I
  have closed {u v : V} (hu : u ∈ C) (hv : v ∈ I ∆ J) (e : G.Adj u v) : v ∈ C :=
    component_closed hu hv e
  have hk : Independent G K := independent_replaceOn hi hj (fun _ _ hu hv e => closed hu hv e)
  have hl : Independent G L := independent_replaceOn hj hi (fun _ _ hu hv e =>
    closed hu (symmDiff_comm J I ▸ hv) e)
  let mid : V → ℝ := (1 / 2 : ℝ) • incidence I + (1 / 2 : ℝ) • incidence J
  have mid_on_segment : mid ∈ segment ℝ (incidence I) (incidence J) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have mid_between_others : mid ∈ openSegment ℝ (incidence K) (incidence L) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    change (1 / 2 : ℝ) • incidence K + (1 / 2 : ℝ) • incidence L = mid
    rw [← smul_add, ← incidence_add_of_replaceOn C I J, smul_add]
  have K_on_segment := extremal.left_mem_of_mem_openSegment
    (incidence_mem_polytope hk) (incidence_mem_polytope hl) mid_on_segment mid_between_others
  exact (incidence_in_segment_only_endpoints hne K_on_segment).elim
    (replaceOn_ne_of_inside aC ha) (replaceOn_ne_of_outside nb hb)

variable [Finite V]

/-- Actual geometric edge adjacency of independent-set incidence vectors. -/
theorem polytopeEdge_iff_connected_difference {I J : Finset V} (hi : Independent G I)
    (hj : Independent G J) : PolytopeEdge G I J ↔ Move G I J := by
  constructor
  · rintro ⟨hne, exposed⟩
    by_contra discon
    exact nonextreme_of_disconnected_difference hi hj hne discon exposed.isExtreme
  · exact edge_of_connected_difference hi hj

end TwoMoveBipartite
