import ExactAtomicMasses.CompactFiber
import ExactAtomicMasses.MinimalFace

/-! # The lifted fiber on the actual minimal face of continuous moment atoms -/

namespace ExactAtomicMasses

open Set
open scoped Topology

variable {E F X U : Type*}

private theorem liftedProjection [Zero F] (x₀ : X) (m : X × U → E) (w : U → F) (L : Set E) :
    Prod.fst '' (((fun par : X × U => (m par, (0 : F))) '' {par | par.1 ≠ x₀ ∧ m par ∈ L}) ∪
      ((fun u => (m (x₀,u), w u)) '' {u | m (x₀,u) ∈ L})) = range m ∩ L := by
  ext y
  constructor
  · rintro ⟨p, (hp | hp), rfl⟩
    · obtain ⟨p, hpL, rfl⟩ := hp
      exact ⟨⟨p, rfl⟩, hpL.2⟩
    · obtain ⟨u, huL, rfl⟩ := hp
      exact ⟨⟨(x₀,u), rfl⟩, huL⟩
  · rintro ⟨⟨⟨x,u⟩, rfl⟩, hL⟩
    by_cases hx : x = x₀
    · subst x
      exact ⟨(m (x₀,u), w u), Or.inr ⟨u, hL, rfl⟩, rfl⟩
    · exact ⟨(m (x,u), 0), Or.inl ⟨(x,u), ⟨hx,hL⟩, rfl⟩, rfl⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The relative-ball and compactness inputs of the lifted closure identity are
derived for the actual minimal face of the compact continuous moment hull. -/
theorem minimalFace_fiber_closure [TopologicalSpace X] [TopologicalSpace U]
    [CompactSpace X] [CompactSpace U] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (x₀ : X) (m : X × U → E) (w : U → F) (hm : Continuous m) (hw : Continuous w)
    (y : E) (hy : y ∈ convexHull ℝ (range m)) :
    let L := faceAt (convexHull ℝ (range m)) y
    let A := (fun par : X × U => (m par, (0 : F))) '' {par | par.1 ≠ x₀ ∧ m par ∈ L}
    let B := (fun u => (m (x₀,u), w u)) '' {u | m (x₀,u) ∈ L}
    Prod.fst '' convexHull ℝ (A ∪ B) = L ∧
    closure (fiber (convexHull ℝ (A ∪ B)) y) =
      fiber (convexHull ℝ (closure A ∪ B)) y := by
  intro L A B
  have hK : Convex ℝ (convexHull ℝ (range m)) := convex_convexHull ℝ _
  have compactK : IsCompact (convexHull ℝ (range m)) :=
    CompactMixtures.compact_convexHull _ (isCompact_range hm)
  have fstImage : Prod.fst '' convexHull ℝ (A ∪ B) = L := by
    change (LinearMap.fst ℝ E F) '' convexHull ℝ (A ∪ B) = L
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (Prod.fst '' (A ∪ B)) = L
    rw [show Prod.fst '' (A ∪ B) = range m ∩ L from liftedProjection x₀ m w L]
    exact face_eq_hull_atoms (convex_faceAt hK hy) (faceAt_isExtreme hK)
  refine ⟨fstImage, ?_⟩
  apply closure_fiber_of_continuous_atoms x₀ m w hm hw (isClosed_faceAt hK compactK.isClosed hy)
  change y ∈ intrinsicInterior ℝ (Prod.fst '' convexHull ℝ (A ∪ B))
  rw [fstImage]
  exact mem_intrinsicInterior_faceAt hK hy

end ExactAtomicMasses
