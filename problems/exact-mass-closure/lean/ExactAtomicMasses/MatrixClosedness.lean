import ExactAtomicMasses.CompactMatrixLift
import ExactAtomicMasses.ZeroMass

/-! # Closedness criteria on the original positive matrix measures -/

open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n J : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype n] [DecidableEq n]
  [Nonempty n] [Finite J]

local notation "Mat" => Matrix n n ℂ

/-- An isolated marked site has a closed exact matrix mass set. -/
theorem measuredMass_isClosed_of_isolated
    (H : J → X → Mat) (j₀ : J) (x₀ : X)
    (hH : ∀ j, Continuous (H j)) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x) (y : J → ℝ)
    (hiso : IsOpen ({x₀} : Set X)) : IsClosed (MeasuredMass H y x₀) := by
  classical
  let := Fintype.ofFinite J
  by_cases hne : (MeasuredMass H y x₀).Nonempty
  · obtain ⟨D, W, hW, hWD⟩ := hne
    have h0 := matrix_measure_nonneg_and_zero_normalization H j₀ hε he hW
    by_cases ht : y j₀ = 0
    · have hsub : MeasuredMass H y x₀ ⊆ {(0 : Mat)} := by
        rintro _ ⟨μ, hμ, rfl⟩
        have h := (matrix_measure_nonneg_and_zero_normalization H j₀ hε he hμ).2 ht
        simp [h]
      exact (subsingleton_singleton.anti hsub).isClosed
    have hc := h0.1.lt_of_ne (Ne.symm ht)
    let z := (y j₀)⁻¹ • y
    let m := matrixMomentAtom H j₀
    let L := faceAt (convexHull ℝ (range m)) z
    let P : Set (X × UnitVec n) := {p | p.1 ≠ x₀ ∧ m p ∈ L}
    let A := (fun p : X × UnitVec n => (m p, (0 : Mat))) '' P
    have hm : Continuous m := continuous_matrixMomentAtom H j₀ hH hε he
    have hK := CompactMixtures.compact_convexHull _ (isCompact_range hm)
    have hz : z ∈ convexHull ℝ (range m) := by
      have hit := (measuredMass_iff_liftedAtoms H j₀ x₀ hε he hc D).mp ⟨W, hW, hWD⟩
      let π := LinearMap.fst ℝ (J → ℝ) Mat
      have hp : liftedAtoms H j₀ x₀ ⊆ π ⁻¹' convexHull ℝ (range m) := by
        rintro a ⟨p, rfl⟩
        exact subset_convexHull ℝ _ (mem_range_self p)
      exact convexHull_min hp ((convex_convexHull ℝ (range m)).linear_preimage π) hit
    have hL : IsClosed L := isClosed_faceAt (convex_convexHull ℝ _) hK.isClosed hz
    have hP : IsClosed P :=
      (hiso.isClosed_compl.preimage continuous_fst).inter (hL.preimage hm)
    have hA : IsClosed A := (hP.isCompact.image (hm.prodMk
      (continuous_const : Continuous (fun _ : X × UnitVec n => (0 : Mat))))).isClosed
    let M := (fun A : Mat => (y j₀)⁻¹ • A) '' MeasuredMass H y x₀
    obtain ⟨hM, hcM⟩ := exact_measured_moment_fiber_closure H j₀ x₀ hH hε he hc
      ⟨D, W, hW, hWD⟩
    change closure M = _ at hcM
    change M = _ at hM
    have hClosed : IsClosed M := by
      apply closure_eq_iff_isClosed.mp
      rw [hcM, hA.closure_eq, ← hM]
    have hie : Function.Injective (fun A : Mat => (y j₀)⁻¹ • A) := by
      intro U V h
      have h' := congrArg (fun A : Mat => y j₀ • A) h
      simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using h'
    have hcont : Continuous (fun A : Mat => (y j₀)⁻¹ • A) := by
      change Continuous ((y j₀)⁻¹ • (id : Mat → Mat))
      exact continuous_id.const_smul _
    have hpre := hClosed.preimage hcont
    rwa [show (fun A : Mat => (y j₀)⁻¹ • A) ⁻¹' M = MeasuredMass H y x₀
      from hie.preimage_image _] at hpre
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isClosed_empty

end ExactAtomicMasses
