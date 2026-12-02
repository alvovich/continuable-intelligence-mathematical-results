import ExactAtomicMasses.ContinuousMomentFiber

/-! # Removing atoms outside the actual minimal moment face preserves the exact fiber -/

open Set

namespace ExactAtomicMasses

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem filter_to_face_preserves_fiber (S : Set (E × F)) {L : Set E}
    (hL : Convex ℝ L) (hf : IsExtreme ℝ (Prod.fst '' convexHull ℝ S) L)
    {y : E} (hy : y ∈ L) :
    fiber (convexHull ℝ (S ∩ Prod.fst ⁻¹' L)) y = fiber (convexHull ℝ S) y := by
  let T := convexHull ℝ S
  let T' := T ∩ Prod.fst ⁻¹' L
  have hT' : Convex ℝ T' :=
    (convex_convexHull ℝ S).inter (hL.linear_preimage (LinearMap.fst ℝ E F))
  have hF : IsExtreme ℝ T T' := by
    refine ⟨inter_subset_left, ?_⟩
    intro a ha b hb z hz hzseg
    refine ⟨ha, hf.left_mem_of_mem_openSegment ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hz.2 ?_⟩
    obtain ⟨r, t, hr, ht, he, rfl⟩ := hzseg
    exact ⟨r, t, hr, ht, he, rfl⟩
  have h := face_eq_hull_atoms hT' hF
  have hS : S ∩ T' = S ∩ Prod.fst ⁻¹' L := by
    ext a
    constructor
    · rintro ⟨ha, _, hla⟩
      exact ⟨ha, hla⟩
    · rintro ⟨ha, hla⟩
      exact ⟨ha, subset_convexHull ℝ S ha, hla⟩
  rw [hS] at h
  rw [h]
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

end ExactAtomicMasses
