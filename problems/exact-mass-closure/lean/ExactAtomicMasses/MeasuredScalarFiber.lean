import ExactAtomicMasses.CompactMatrixLift
import ExactAtomicMasses.CompactScalarFiber
import ExactAtomicMasses.ZeroMass

/-! # Compact continuous scalar exact masses are closed -/

open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

private abbrev ScalarMass := Matrix (Fin 1) (Fin 1) ℂ

private theorem scalar_outer_eq_one (u : UnitVec (Fin 1)) : outer u.val = (1 : ScalarMass) := by
  ext i j
  fin_cases i
  fin_cases j
  have h := u.property
  change (∑ i : Fin 1, ‖u.val i‖ ^ 2) = 1 at h
  rw [Fin.sum_univ_one, Complex.sq_norm] at h
  simp only [outer, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj]
  simpa using h

private theorem scalar_trace_injective_on_hermitian {A B : ScalarMass} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : PositiveMatrixMeasure.realTrace A =
        PositiveMatrixMeasure.realTrace B) : A = B := by
  ext i j
  fin_cases i
  fin_cases j
  change A 0 0 = B 0 0
  rw [← hA.coe_re_apply_self (0 : Fin 1), ← hB.coe_re_apply_self (0 : Fin 1)]
  congr 1
  simpa [PositiveMatrixMeasure.realTrace, Matrix.trace, Fin.sum_univ_one] using h

private theorem trace_fiber_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set (E × ScalarMass)) (y : E) :
    PositiveMatrixMeasure.realTrace '' fiber (convexHull ℝ S) y =
      fiber (convexHull ℝ ((fun p : E × ScalarMass =>
        (p.1, PositiveMatrixMeasure.realTrace p.2)) '' S)) y := by
  let L := (LinearMap.id : E →ₗ[ℝ] E).prodMap
    (PositiveMatrixMeasure.realTrace : ScalarMass →L[ℝ] ℝ).toLinearMap
  change PositiveMatrixMeasure.realTrace '' fiber (convexHull ℝ S) y =
    fiber (convexHull ℝ (L '' S)) y
  rw [← LinearMap.image_convexHull]
  ext z
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨(y, M), hM, rfl⟩
  · rintro ⟨⟨p, M⟩, hM, eq⟩
    have hp := congrArg Prod.fst eq
    have hz := congrArg Prod.snd eq
    change p = y at hp
    subst p
    exact ⟨M, hM, hz⟩

variable {X J : Type*}

open scoped Classical in
private theorem trace_atoms_scalar_image (H : J → X → ScalarMass) (j₀ : J) (x₀ : X)
    (u₀ : UnitVec (Fin 1)) (L : Set (J → ℝ)) :
    let m := fun p : X × UnitVec (Fin 1) => matrixMomentAtom H j₀ p
    let w := fun u : UnitVec (Fin 1) => matrixWeightAtom H j₀ (x₀, u)
    let A := (fun p : X × UnitVec (Fin 1) => (m p, (0 : ScalarMass))) ''
      {p | p.1 ≠ x₀ ∧ m p ∈ L}
    let B := (fun u : UnitVec (Fin 1) => (m (x₀, u), w u)) ''
      {u | m (x₀, u) ∈ L}
    let g := fun x => m (x, u₀)
    let v := PositiveMatrixMeasure.realTrace (w u₀)
    ((fun p : (J → ℝ) × ScalarMass => (p.1, PositiveMatrixMeasure.realTrace p.2)) ''
      (A ∪ B)) =
      ((fun x => (g x, (0 : ℝ))) '' {x | x ≠ x₀ ∧ g x ∈ L}) ∪
        (if g x₀ ∈ L then {(g x₀, v)} else ∅) := by
  intro m w A B g v
  have hg (x : X) (u : UnitVec (Fin 1)) : m (x, u) = g x := by
    dsimp only [m, g, matrixMomentAtom]
    rw [scalar_outer_eq_one u, scalar_outer_eq_one u₀]
  have hw (u : UnitVec (Fin 1)) : w u = w u₀ := by
    dsimp only [w, matrixWeightAtom]
    rw [scalar_outer_eq_one u, scalar_outer_eq_one u₀]
  ext p
  constructor
  · rintro ⟨_, hp, rfl⟩
    rcases hp with ⟨⟨x, u⟩, ⟨hx, hL⟩, rfl⟩ | ⟨u, hL, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, hg x u ▸ hL⟩, by simp [hg]⟩
    · have h : g x₀ ∈ L := hg x₀ u ▸ hL
      exact Or.inr (by simp [h, hg, hw, v])
  · rintro (⟨x, ⟨hx, hl⟩, rfl⟩ | hp)
    · exact ⟨_, Or.inl ⟨(x, u₀), ⟨hx, hl⟩, rfl⟩, by simp [g]⟩
    · split at hp
      · obtain rfl := mem_singleton_iff.mp hp
        exact ⟨_, Or.inr ⟨u₀, ‹g x₀ ∈ L›, rfl⟩, rfl⟩
      · exact False.elim (notMem_empty _ hp)

set_option maxHeartbeats 1000000 in
-- The matrix norm and lifted-fiber instances require additional elaboration.
/-- The exact singleton-mass set is closed for scalar compact continuous data. -/
theorem scalar_measuredMass_isClosed [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Finite J]
    (H : J → X → ScalarMass) (j₀ : J) (x₀ : X)
    (hH : ∀ j, Continuous (H j)) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ x, ε • (1 : ScalarMass) ≤ H j₀ x) (y : J → ℝ) :
    IsClosed (MeasuredMass H y x₀) := by
  classical
  let := Fintype.ofFinite J
  by_cases hne : (MeasuredMass H y x₀).Nonempty
  · have hpossible := hne
    obtain ⟨_, W, hW, _⟩ := hpossible
    have h0 := matrix_measure_nonneg_and_zero_normalization H j₀ hε he hW
    by_cases ht : y j₀ = 0
    · have hsub : MeasuredMass H y x₀ ⊆ {(0 : ScalarMass)} := by
        rintro _ ⟨μ, hμ, rfl⟩
        have h := (matrix_measure_nonneg_and_zero_normalization H j₀ hε he hμ).2 ht
        simp [h]
      exact (subsingleton_singleton.anti hsub).isClosed
    have hc := h0.1.lt_of_ne (Ne.symm ht)
    let z := (y j₀)⁻¹ • y
    let M := (fun A : ScalarMass => (y j₀)⁻¹ • A) '' MeasuredMass H y x₀
    let u₀ : UnitVec (Fin 1) := ⟨fun _ => 1, by simp [IsUnitVector]⟩
    let m := fun p : X × UnitVec (Fin 1) => matrixMomentAtom H j₀ p
    let g := fun x => m (x, u₀)
    have hmg : range m = range g := by
      ext a
      constructor
      · rintro ⟨⟨x, u⟩, rfl⟩
        refine ⟨x, ?_⟩
        dsimp only [m, g, matrixMomentAtom]
        rw [scalar_outer_eq_one u, scalar_outer_eq_one u₀]
      · rintro ⟨x, rfl⟩
        exact ⟨(x, u₀), rfl⟩
    obtain ⟨D, hD⟩ := hne
    have hz : z ∈ convexHull ℝ (range g) := by
      have hP (p) (hp : p ∈ liftedAtoms H j₀ x₀) : p.1 ∈ range m := by
        obtain ⟨w, rfl⟩ := hp
        exact ⟨w, rfl⟩
      rw [← hmg]
      have h := (measuredMass_iff_liftedAtoms H j₀ x₀ hε he hc D).mp hD
      let π := LinearMap.fst ℝ (J → ℝ) ScalarMass
      have hs : liftedAtoms H j₀ x₀ ⊆ π ⁻¹' convexHull ℝ (range m) :=
        fun p hp => subset_convexHull ℝ _ (hP p hp)
      exact convexHull_min hs ((convex_convexHull ℝ (range m)).linear_preimage π) h
    have hm := (exact_measured_moment_fiber_closure H j₀ x₀ hH hε he hc ⟨D, hD⟩).1
    have hs : IsClosed (PositiveMatrixMeasure.realTrace '' M) := by
      change IsClosed (PositiveMatrixMeasure.realTrace ''
        ((fun A : ScalarMass => (y j₀)⁻¹ • A) '' MeasuredMass H y x₀))
      rw [hm, trace_fiber_image]
      rw [trace_atoms_scalar_image H j₀ x₀ u₀]
      change IsClosed (fiber (convexHull ℝ
        (((fun x => (g x, (0 : ℝ))) ''
          {x | x ≠ x₀ ∧ g x ∈ faceAt (convexHull ℝ (range m)) z}) ∪
          (if g x₀ ∈ faceAt (convexHull ℝ (range m)) z then
            {(g x₀, PositiveMatrixMeasure.realTrace (matrixWeightAtom H j₀ (x₀, u₀)))}
          else ∅))) z)
      rw [hmg]
      apply compact_scalar_moment_fiber_isClosed
      · exact (continuous_matrixMomentAtom H j₀ hH hε he).comp
          (continuous_id.prodMk continuous_const)
      · change 0 ≤ PositiveMatrixMeasure.realTrace
          ((pair (H j₀ x₀) (outer u₀.val))⁻¹ • outer u₀.val)
        rw [map_smul, smul_eq_mul, scalar_outer_eq_one u₀]
        have h₁ : PositiveMatrixMeasure.realTrace (1 : ScalarMass) = 1 := by
          simp [PositiveMatrixMeasure.realTrace, Matrix.trace]
        rw [h₁, mul_one]
        exact inv_nonneg.mpr (by simpa only [scalar_outer_eq_one u₀] using
          (pair_outer_positive hε (he x₀) u₀.property).le)
      · exact hz
    have hherm : IsClosed {A : ScalarMass | A.IsHermitian} :=
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    have hM : M = {A : ScalarMass | A.IsHermitian} ∩
        PositiveMatrixMeasure.realTrace ⁻¹' (PositiveMatrixMeasure.realTrace '' M) := by
      ext A
      constructor
      · rintro ⟨D, ⟨μ, hμ, rfl⟩, rfl⟩
        have hμp := hμ.choose
        have p := (hμp {x₀} (measurableSet_singleton x₀)).smul (inv_nonneg.mpr hc.le)
        exact ⟨p.isHermitian, mem_image_of_mem _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩⟩
      · rintro ⟨hA, B, hB, heq⟩
        have hBh : B.IsHermitian := by
          obtain ⟨D, ⟨μ, hμ, rfl⟩, rfl⟩ := hB
          obtain ⟨hp, _⟩ := hμ
          exact ((hp {x₀} (measurableSet_singleton x₀)).smul (inv_nonneg.mpr hc.le)).isHermitian
        rwa [← scalar_trace_injective_on_hermitian hBh hA heq]
    have hclosed : IsClosed M := hM.symm ▸ hherm.inter
      (hs.preimage PositiveMatrixMeasure.realTrace.continuous)
    have hie : Function.Injective (fun A : ScalarMass => (y j₀)⁻¹ • A) := by
      intro A B heq
      have h := congrArg (fun A : ScalarMass => y j₀ • A) heq
      simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using h
    have hcmap : Continuous (fun A : ScalarMass => (y j₀)⁻¹ • A) := by
      change Continuous ((y j₀)⁻¹ • (id : ScalarMass → ScalarMass))
      exact continuous_id.const_smul _
    have hpre := hclosed.preimage hcmap
    rwa [show (fun A : ScalarMass => (y j₀)⁻¹ • A) ⁻¹' M = MeasuredMass H y x₀
      from hie.preimage_image _] at hpre
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isClosed_empty

end ExactAtomicMasses
