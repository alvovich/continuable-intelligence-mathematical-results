import ExactAtomicMasses.NormalizedAtoms
import ExactAtomicMasses.NormalizedMeasure
import ExactAtomicMasses.ConvexBarycenter
import OrderConvexMasses.MeasuredMasses

/-! # Actual vector measures yield the exact marked convex hull -/

open Matrix Set MeasureTheory
open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n J : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype n] [DecidableEq n] [Nonempty n] [Finite J]

local notation "Mat" => Matrix n n ℂ

open scoped Classical in
noncomputable def markedLift (H : J → X → Mat) (j₀ : J) (x₀ : X)
    (x : X) (M : Mat) : (J → ℝ) × Mat :=
  normalLift (H j₀ x) (fun j => H j x) (decide (x = x₀)) M

noncomputable def liftedAtoms (H : J → X → Mat) (j₀ : J) (x₀ : X) :
    Set ((J → ℝ) × Mat) :=
  range fun par : X × {u : n → ℂ // IsUnitVector u} =>
    markedLift H j₀ x₀ par.1 (outer par.2.val)

/-- Exact mass at the marked point is retained by the actual convex hull, including limits
where off-point atoms approach the marked point. -/
theorem scaled_exactMass_mem_convexHull (H : J → X → Mat) (j₀ : J) (x₀ : X)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x)
    {y : J → ℝ} (hy : 0 < y j₀) {W : VectorMeasure X Mat}
    (hW : RepresentsMeasured H y W) :
    ((y j₀)⁻¹ • y, (y j₀)⁻¹ • W {x₀}) ∈ convexHull ℝ (liftedAtoms H j₀ x₀) := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨hpos, g, hg, hWg, hgy⟩ := hW
  let ν := matrixTraceMeasure W hpos
  obtain ⟨f, hf, hWf, hfpos⟩ := exists_positive_matrix_density W hpos
  have heq := Integrable.ae_eq_of_withDensityᵥ_eq hg hf (hWg.trans hWf.symm)
  have htest (j : J) : Integrable (traceTest (H j) f) ν ∧
      (∫ x, traceTest (H j) f x ∂ν) = y j := by
    have huv : traceTest (H j) g =ᵐ[ν] traceTest (H j) f := by
      filter_upwards [heq] with x hx
      simp only [traceTest, hx]
    exact ⟨(integrable_congr huv).mp (hgy j).1, (integral_congr_ae huv).symm.trans (hgy j).2⟩
  let a := traceTest (H j₀) f
  have hapos : ∀ᵐ x ∂ν, 0 < a x := by
    filter_upwards [hfpos] with x hx
    have hν : pair (1 : Mat) (f x) = 1 := by
      simpa [pair, PositiveMatrixMeasure.realTrace] using hx.2
    have h := positive_test_lower_bound (he x) hx.1
    rw [hν, mul_one] at h
    exact hε.trans_le h
  let G : X → (J → ℝ) × Mat :=
    fun x => (fun j => traceTest (H j) f x, Set.indicator {x₀} f x)
  have hG : Integrable G ν :=
    (Integrable.of_eval (fun j => (htest j).1)).prodMk (hf.indicator (measurableSet_singleton x₀))
  have hGint : (∫ x, G x ∂ν) = (y, W {x₀}) := by
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (J → ℝ) Mat) (∫ x, G x ∂ν) = y
      rw [← ContinuousLinearMap.integral_comp_comm _ hG]
      funext j
      change (∫ x, (fun i => traceTest (H i) f x) ∂ν) j = y j
      rw [eval_integral (fun i => (htest i).1), (htest j).2]
    · change (ContinuousLinearMap.snd ℝ (J → ℝ) Mat) (∫ x, G x ∂ν) = W {x₀}
      rw [← ContinuousLinearMap.integral_comp_comm _ hG]
      change (∫ x, Set.indicator {x₀} f x ∂ν) = W {x₀}
      rw [integral_indicator (measurableSet_singleton _),
        ← withDensityᵥ_apply hf (measurableSet_singleton _), hWf]
  obtain ⟨μ, hμ, hac, hI, hR⟩ :=
    exists_normalizing_probability (htest j₀).1 hapos hy (htest j₀).2 hG
  have hactual (x : X) : (a x)⁻¹ • G x = markedLift H j₀ x₀ x (f x) := by
    congr 1
    apply Prod.ext
    · rfl
    · by_cases hx : x = x₀ <;> simp [G, liftedValue, hx]
  have hm : ∀ᵐ x ∂μ, (a x)⁻¹ • G x ∈ convexHull ℝ (liftedAtoms H j₀ x₀) := by
    apply hac.ae_le
    filter_upwards [hfpos, hapos] with x hx hax
    rw [hactual]
    apply convexHull_mono _ (normalLift_mem_localAtomHull (fun j => H j x)
      (decide (x = x₀)) hε (he x) hx.1 hax)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(x, ⟨u, hu⟩), rfl⟩
  let := hμ
  have hp := integral_mem_convex_of_ae hI (convex_convexHull ℝ _) hm
  rw [hR, hGint] at hp
  exact hp

/-- Pairs of realizable moments and their actual marked matrix mass. -/
def momentMassPairs (H : J → X → Mat) (x₀ : X) : Set ((J → ℝ) × Mat) :=
  {p | ∃ W : VectorMeasure X Mat, RepresentsMeasured H p.1 W ∧ W {x₀} = p.2}

omit [MeasurableSingletonClass X] [Nonempty n] [Finite J] in
theorem convex_momentMassPairs (H : J → X → Mat) (x₀ : X) :
    Convex ℝ (momentMassPairs H x₀) := by
  intro p hp q hq a b ha hb _
  obtain ⟨P, hP, hPs⟩ := hp
  obtain ⟨Q, hQ, hQs⟩ := hq
  refine ⟨a • P + b • Q, ?_, ?_⟩
  · exact representsMeasured_add (representsMeasured_smul hP ha) (representsMeasured_smul hQ hb)
  · change a • P {x₀} + b • Q {x₀} = a • p.2 + b • q.2
    rw [hPs, hQs]

omit [Nonempty n] [Finite J] in
/-- A convex combination of actual atoms gives a positive representing matrix measure
with the indicated full matrix at the marked point. -/
theorem convexHull_liftedAtoms_subset_momentMassPairs (H : J → X → Mat) (j₀ : J) (x₀ : X)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x) :
    convexHull ℝ (liftedAtoms H j₀ x₀) ⊆ momentMassPairs H x₀ := by
  classical
  apply convexHull_min _ (convex_momentMassPairs H x₀)
  rintro _ ⟨⟨x, u⟩, rfl⟩
  let t := pair (H j₀ x) (outer u.val)
  have ht : 0 < t := pair_outer_positive hε (he x) u.property
  let A := t⁻¹ • outer u.val
  have hA : 0 ≤ A := smul_nonneg (inv_nonneg.mpr ht.le) (outer_nonneg u.val)
  refine ⟨VectorMeasure.dirac x A, ?_, ?_⟩
  · have heq : (markedLift H j₀ x₀ x (outer u.val)).1 = fun j => pair (H j x) A := by
      funext j
      change t⁻¹ * pair (H j x) (outer u.val) = _
      rw [show A = t⁻¹ • outer u.val from rfl, pair_smul]
    rw [heq]
    exact representsMeasured_atom H x hA
  · by_cases h : x = x₀
    · subst x
      rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton x₀) (mem_singleton _)]
      simp only [markedLift, normalLift, decide_true, Prod.smul_snd, liftedValue, if_true]
      rfl
    · rw [VectorMeasure.dirac_apply_of_notMem (by simpa only [mem_singleton_iff] using h)]
      simp [markedLift, normalLift, liftedValue, h]

/-- Exact equality of the probability-normalized marked moment fiber on the actual atoms. -/
theorem measuredMass_iff_liftedAtoms (H : J → X → Mat) (j₀ : J) (x₀ : X) {ε : ℝ}
    (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x) {y : J → ℝ} (hy : 0 < y j₀)
    (A : Mat) :
    A ∈ MeasuredMass H y x₀ ↔
      ((y j₀)⁻¹ • y, (y j₀)⁻¹ • A) ∈ convexHull ℝ (liftedAtoms H j₀ x₀) := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact scaled_exactMass_mem_convexHull H j₀ x₀ hε he hy hW
  · intro h
    obtain ⟨W, hW, hA⟩ := convexHull_liftedAtoms_subset_momentMassPairs H j₀ x₀ hε he h
    refine ⟨(y j₀) • W, ?_, ?_⟩
    · have h := representsMeasured_smul hW hy.le
      simpa only [smul_smul, mul_inv_cancel₀ hy.ne', one_smul] using h
    · change y j₀ • W {x₀} = A
      change W {x₀} = (y j₀)⁻¹ • A at hA
      rw [hA, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]

end ExactAtomicMasses
