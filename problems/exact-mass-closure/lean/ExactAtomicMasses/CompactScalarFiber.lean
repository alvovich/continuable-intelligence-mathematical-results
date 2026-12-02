import ExactAtomicMasses.ContinuousMomentFiber
import ExactAtomicMasses.ScalarFiber

/-! # Scalar lifted mass fibers for compact continuous moment data -/

namespace ExactAtomicMasses

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Classical in
/-- For scalar data the compact continuous atom model has a closed exact lifted mass fiber. -/
theorem compact_scalar_moment_fiber_isClosed (x₀ : X) (m : X → E) (hm : Continuous m)
    (w : ℝ) (hw : 0 ≤ w) (y : E) (hy : y ∈ convexHull ℝ (range m)) :
    let L := faceAt (convexHull ℝ (range m)) y
    let A := (fun x => (m x, (0 : ℝ))) '' {x | x ≠ x₀ ∧ m x ∈ L}
    let B := if m x₀ ∈ L then ({(m x₀, w)} : Set (E × ℝ)) else ∅
    IsClosed (fiber (convexHull ℝ (A ∪ B)) y) := by
  classical
  intro L A B
  have closedL : IsClosed L :=
    isClosed_faceAt (convex_convexHull ℝ _)
      (CompactMixtures.compact_convexHull _ (isCompact_range hm)).isClosed hy
  have intY : y ∈ intrinsicInterior ℝ L :=
    mem_intrinsicInterior_faceAt (convex_convexHull ℝ _) hy
  by_cases hs : m x₀ ∈ L
  · have eqB : B = {(m x₀, w)} := if_pos hs
    rw [eqB]
    have hAlimit : closure A ⊆ insert (m x₀, 0) A := by
      let K := (fun x => (m x, (0 : ℝ))) '' (m ⁻¹' L)
      have hK : IsCompact K := (closedL.preimage hm).isCompact.image (hm.prodMk continuous_const)
      intro p hp
      have hpK : p ∈ K :=
        closure_minimal (image_mono (fun _ hx => hx.2)) hK.isClosed hp
      obtain ⟨x, hx, rfl⟩ := hpK
      by_cases hx0 : x = x₀
      · subst x
        exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨x, ⟨hx0, hx⟩, rfl⟩
    have hoff : ∀ p ∈ A, p.2 = 0 := by rintro _ ⟨x, _, rfl⟩; rfl
    let m' : X × Unit → E := fun p => m p.1
    have hrange : range m' = range m := by
      ext z
      constructor
      · rintro ⟨⟨x, u⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(x, ()), rfl⟩
    have h := minimalFace_fiber_closure x₀ m' (fun _ => w)
      (hm.comp continuous_fst) continuous_const y (hrange.symm ▸ hy)
    dsimp only at h
    rw [hrange] at h
    have Aeq : ((fun par : X × Unit => (m' par, (0 : ℝ))) ''
        {par | par.1 ≠ x₀ ∧ m' par ∈ L}) = A := by
      ext p
      constructor
      · rintro ⟨⟨x, u⟩, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x, ()), hx, rfl⟩
    have Beq : ((fun u : Unit => (m' (x₀, u), w)) ''
        {u | m' (x₀, u) ∈ L}) = {(m x₀, w)} := by
      ext p
      constructor
      · rintro ⟨u, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨(), hs, rfl⟩
    let A' : Set (E × ℝ) := (fun par : X × Unit => (m' par, (0 : ℝ))) ''
      {par | par.1 ≠ x₀ ∧ m' par ∈ L}
    let B' : Set (E × ℝ) := (fun u : Unit => (m' (x₀, u), w)) ''
      {u | m' (x₀, u) ∈ L}
    change Prod.fst '' convexHull ℝ (A' ∪ B') = L ∧
      closure (fiber (convexHull ℝ (A' ∪ B')) y) =
        fiber (convexHull ℝ (closure A' ∪ B')) y at h
    rw [show A' = A from Aeq, show B' = {(m x₀, w)} from Beq] at h
    exact closed_scalar_fiber_of_single_added_zero A (m x₀) y w hw hoff hAlimit
      (h.1.symm ▸ closedL) (h.1.symm ▸ intY) h.2
  · have eqB : B = ∅ := if_neg hs
    rw [eqB, union_empty]
    have hoff : A ⊆ {p | p.2 = (0 : ℝ)} := by
      rintro _ ⟨x, _, rfl⟩
      rfl
    have hzero : Convex ℝ {p : E × ℝ | p.2 = 0} := by
      intro p hp q hq a b ha hb hab
      change a * p.2 + b * q.2 = 0
      rw [show p.2 = 0 from hp, show q.2 = 0 from hq, mul_zero, mul_zero, add_zero]
    have sub : fiber (convexHull ℝ A) y ⊆ {(0 : ℝ)} := by
      intro z hz
      exact convexHull_min hoff hzero (show (y, z) ∈ convexHull ℝ A from hz)
    exact (subsingleton_singleton.anti sub).isClosed

end ExactAtomicMasses
