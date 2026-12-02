import ExactAtomicMasses.MeasuredLift
import ExactAtomicMasses.FaceFiber

/-! # Minimal-face closure for actual compact continuous matrix moments -/

open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n J : Type*} [Fintype n]

local notation "Mat" => Matrix n n ℂ
abbrev UnitVec (n : Type*) [Fintype n] := {u : n → ℂ // IsUnitVector u}

instance : CompactSpace (UnitVec n) := by
  apply isCompact_iff_compactSpace.mp
  have box : IsCompact {u : n → ℂ | ∀ i, u i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have closed : IsClosed {u : n → ℂ | IsUnitVector u} :=
    isClosed_eq (by fun_prop : Continuous (fun u : n → ℂ => ∑ i, ‖u i‖ ^ 2)) continuous_const
  apply box.of_isClosed_subset closed
  intro u hu i
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  rw [show (∑ j, ‖u j‖ ^ 2) = 1 from hu] at h
  nlinarith [norm_nonneg (u i)]

noncomputable def matrixMomentAtom (H : J → X → Mat) (j₀ : J) (p : X × UnitVec n) : J → ℝ :=
  (normalLift (H j₀ p.1) (fun j => H j p.1) false (outer p.2.val)).1

noncomputable def matrixWeightAtom (H : J → X → Mat) (j₀ : J) (p : X × UnitVec n) : Mat :=
  (normalLift (H j₀ p.1) (fun j => H j p.1) true (outer p.2.val)).2

private theorem continuous_outer_unit : Continuous (fun u : UnitVec n => outer u.val) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun u : UnitVec n => u.val i * star (u.val j))
  exact ((continuous_apply i).comp continuous_subtype_val).mul
    (continuous_star.comp ((continuous_apply j).comp continuous_subtype_val))

private theorem continuous_tracePair {Y : Type*} [TopologicalSpace Y] {A B : Y → Mat}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun y => pair (A y) (B y)) := by
  change Continuous (fun y => ((A y * B y).trace).re)
  fun_prop

theorem continuous_matrixMomentAtom [TopologicalSpace X] [DecidableEq n]
    (H : J → X → Mat) (j₀ : J)
    (hH : ∀ j, Continuous (H j)) {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x) :
    Continuous (matrixMomentAtom H j₀) := by
  apply continuous_pi
  intro j
  have hcont (j : J) :
      Continuous (fun p : X × UnitVec n => pair (H j p.1) (outer p.2.val)) :=
    continuous_tracePair ((hH j).comp continuous_fst)
      (continuous_outer_unit.comp continuous_snd)
  change Continuous (fun p : X × UnitVec n => (pair (H j₀ p.1) (outer p.2.val))⁻¹ *
    pair (H j p.1) (outer p.2.val))
  exact ((hcont j₀).inv₀ (fun p => (pair_outer_positive hε (he p.1) p.2.property).ne')).mul
    (hcont j)

private theorem continuous_matrixWeightAtom [TopologicalSpace X] [DecidableEq n]
    (H : J → X → Mat) (j₀ : J)
    (hH : ∀ j, Continuous (H j)) {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x) :
    Continuous (matrixWeightAtom H j₀) := by
  have hO : Continuous (fun p : X × UnitVec n => outer p.2.val) :=
    continuous_outer_unit.comp continuous_snd
  have ht := continuous_tracePair ((hH j₀).comp continuous_fst) hO
  change Continuous (fun p : X × UnitVec n => (pair (H j₀ p.1) (outer p.2.val))⁻¹ • outer p.2.val)
  exact (ht.inv₀ (fun p => (pair_outer_positive hε (he p.1) p.2.property).ne')).smul hO

private theorem moment_image_liftedAtoms (H : J → X → Mat) (j₀ : J) (x₀ : X) :
    Prod.fst '' liftedAtoms H j₀ x₀ = range (matrixMomentAtom H j₀) := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, rfl⟩

open scoped Classical in
private theorem filter_liftedAtoms (H : J → X → Mat) (j₀ : J) (x₀ : X) (L : Set (J → ℝ)) :
    liftedAtoms H j₀ x₀ ∩ Prod.fst ⁻¹' L =
      ((fun p : X × UnitVec n => (matrixMomentAtom H j₀ p, (0 : Mat))) ''
        {p | p.1 ≠ x₀ ∧ matrixMomentAtom H j₀ p ∈ L}) ∪
      ((fun u : UnitVec n => (matrixMomentAtom H j₀ (x₀, u), matrixWeightAtom H j₀ (x₀, u))) ''
        {u | matrixMomentAtom H j₀ (x₀, u) ∈ L}) := by
  ext a
  constructor
  · rintro ⟨⟨⟨x, u⟩, rfl⟩, hL⟩
    by_cases hx : x = x₀
    · subst x
      exact Or.inr ⟨u, hL, by simp [markedLift, matrixMomentAtom, matrixWeightAtom, normalLift,
        liftedValue]⟩
    · exact Or.inl ⟨(x, u), ⟨hx, hL⟩, by simp [markedLift, matrixMomentAtom, normalLift,
        liftedValue, hx]⟩
  · rintro (⟨⟨x, u⟩, ⟨hx, hL⟩, rfl⟩ | ⟨u, hL, rfl⟩)
    · exact ⟨⟨(x, u), by simp [markedLift, matrixMomentAtom, normalLift, liftedValue, hx]⟩, hL⟩
    · exact ⟨⟨(x₀, u), by simp [markedLift, matrixMomentAtom, matrixWeightAtom, normalLift,
        liftedValue]⟩, hL⟩

/-- Exact and closed marked mass fibers for the original compact continuous matrix tests. -/
theorem exact_measured_moment_fiber_closure
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq n] [Nonempty n] [Fintype J]
    (H : J → X → Mat) (j₀ : J) (x₀ : X)
    (hH : ∀ j, Continuous (H j)) {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x)
    {y : J → ℝ} (hpos : 0 < y j₀) (hrep : (MeasuredMass H y x₀).Nonempty) :
    let z := (y j₀)⁻¹ • y
    let m := matrixMomentAtom H j₀
    let w := fun u : UnitVec n => matrixWeightAtom H j₀ (x₀, u)
    let L := faceAt (convexHull ℝ (range m)) z
    let A := (fun p : X × UnitVec n => (m p, (0 : Mat))) '' {p | p.1 ≠ x₀ ∧ m p ∈ L}
    let B := (fun u : UnitVec n => (m (x₀, u), w u)) '' {u | m (x₀, u) ∈ L}
    let M := (fun A : Mat => (y j₀)⁻¹ • A) '' MeasuredMass H y x₀
    M = fiber (convexHull ℝ (A ∪ B)) z ∧
      closure M = fiber (convexHull ℝ (closure A ∪ B)) z := by
  classical
  intro z m w L A B M
  let S := liftedAtoms H j₀ x₀
  have hproj : Prod.fst '' convexHull ℝ S = convexHull ℝ (range m) := by
    change (LinearMap.fst ℝ (J → ℝ) Mat) '' convexHull ℝ S = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (Prod.fst '' S) = _
    rw [show Prod.fst '' S = range m from moment_image_liftedAtoms H j₀ x₀]
  obtain ⟨D, hD⟩ := hrep
  have hz : z ∈ convexHull ℝ (range m) := by
    rw [← hproj]
    exact ⟨_, (measuredMass_iff_liftedAtoms H j₀ x₀ hε he hpos D).mp hD, rfl⟩
  have hL : Convex ℝ L := convex_faceAt (convex_convexHull ℝ _) hz
  have hfilter := filter_to_face_preserves_fiber S hL
    (hproj.symm ▸ (faceAt_isExtreme (convex_convexHull ℝ (range m)) (y := z)))
    (mem_faceAt_self hz)
  rw [show S ∩ Prod.fst ⁻¹' L = A ∪ B from filter_liftedAtoms H j₀ x₀ L] at hfilter
  have hM : M = fiber (convexHull ℝ S) z := by
    ext N
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact (measuredMass_iff_liftedAtoms H j₀ x₀ hε he hpos D).mp hD
    · intro hN
      refine ⟨y j₀ • N, (measuredMass_iff_liftedAtoms H j₀ x₀ hε he hpos _).mpr ?_, ?_⟩
      · have hm : (z, N) ∈ convexHull ℝ S := hN
        simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hm
      · simp [smul_smul, inv_mul_cancel₀ hpos.ne']
  rw [hM, ← hfilter]
  refine ⟨rfl, ?_⟩
  have hm : Continuous m := continuous_matrixMomentAtom H j₀ hH hε he
  have hw : Continuous w := (continuous_matrixWeightAtom H j₀ hH hε he).comp
    (continuous_const.prodMk continuous_id)
  exact (minimalFace_fiber_closure x₀ m w hm hw z hz).2

/-- Off-point limits already generated by actual off-point atoms preserve the exact fiber. -/
theorem normalized_measuredMass_isClosed_of_substitution
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq n] [Nonempty n] [Fintype J]
    (H : J → X → Mat) (j₀ : J) (x₀ : X)
    (hH : ∀ j, Continuous (H j)) {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x)
    {y : J → ℝ} (hpos : 0 < y j₀) (hrep : (MeasuredMass H y x₀).Nonempty) :
    let z := (y j₀)⁻¹ • y
    let m := matrixMomentAtom H j₀
    let L := faceAt (convexHull ℝ (range m)) z
    let A := (fun p : X × UnitVec n => (m p, (0 : Mat))) '' {p | p.1 ≠ x₀ ∧ m p ∈ L}
    closure A ⊆ convexHull ℝ A →
      IsClosed ((fun U : Mat => (y j₀)⁻¹ • U) '' MeasuredMass H y x₀) := by
  intro z m L A hsub
  have h := exact_measured_moment_fiber_closure H j₀ x₀ hH hε he hpos hrep
  apply closure_eq_iff_isClosed.mp
  rw [h.2, hull_union_closure_eq (hsub.trans (convexHull_mono subset_union_left)), ← h.1]

end ExactAtomicMasses
