import LowRankFiltering.GaussianClosure
import LowRankFiltering.CommonNoise

/-! # Gaussianity is preserved by the actual deterministic Wiener and path integrals -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {ι : Type*} (X : ι → Lp ℝ 2 P)

noncomputable def gaussianSourceSpan : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (range X)).topologicalClosure

theorem mem_gaussianSourceSpan (i : ι) : X i ∈ gaussianSourceSpan X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))

private theorem gaussian_finite_source_sum
    (hG : IsGaussianProcess (fun i => (X i : Ω → ℝ)) P)
    (I : Finset ι) (a : I → ℝ) :
    HasGaussianLaw ((∑ i : I, a i • X i.val : Lp ℝ 2 P) : Ω → ℝ) P := by
  classical
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : I, a i • ContinuousLinearMap.proj i
  apply ((hG.hasGaussianLaw I).map L).congr
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : I => a i • X i.val),
    ae_all_iff.mpr (fun i : I => Lp.coeFn_smul (a i) (X i.val))] with ω hsum hs
  change L (fun i : I => X i.val ω) = (∑ i : I, a i • X i.val : Lp ℝ 2 P) ω
  rw [hsum,Finset.sum_apply]
  unfold L
  simp only [_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,hs,Pi.smul_apply]

theorem gaussianSourceSpan_law [IsProbabilityMeasure P]
    (hG : IsGaussianProcess (fun i => (X i : Ω → ℝ)) P)
    (hM : ∀ i, ∫ ω, X i ω ∂P = 0) {x : Lp ℝ 2 P} (hx : x ∈ gaussianSourceSpan X) :
    P.map (x : Ω → ℝ) = gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
  classical
  let S : Set (Lp ℝ 2 P) := {x | P.map (x : Ω → ℝ) = gaussianReal 0 (‖x‖^2).toNNReal}
  have hS : IsClosed S := isClosed_centeredGaussian
  have hsubset : (Submodule.span ℝ (range X) : Set (Lp ℝ 2 P)) ⊆ S := by
    intro z hz
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
    rw [← ha]
    change a.sum (fun i c => c • X i) ∈ S
    rw [Finsupp.sum,← Finset.sum_coe_sort]
    let I := a.support
    have hSum := gaussian_finite_source_sum X hG I (fun i => a i.val)
    apply centeredGaussian_of_gaussian hSum
    rw [integral_congr_ae (Lp.coeFn_finsetSum Finset.univ (fun i : I => a i.val • X i.val))]
    simp_rw [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum]
    · have h (i : I) : (∫ ω, (a i.val • X i.val : Lp ℝ 2 P) ω ∂P) = 0 := by
        rw [integral_congr_ae (Lp.coeFn_smul (a i.val) (X i.val))]
        change (∫ ω, a i.val * X i.val ω ∂P) = 0
        rw [MeasureTheory.integral_const_mul,hM,mul_zero]
      simp [h]
    · intro i _
      exact (Lp.memLp (a i.val • X i.val)).integrable (by norm_num)
  exact (closure_minimal hsubset hS) hx

theorem wienerIntegral_mem_closedSubmodule (U : Submodule ℝ (Lp ℝ 2 P))
    (hU : IsClosed (U : Set (Lp ℝ 2 P)))
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ s : Horizon T, brownianLp hB (brownianTime s) ∈ U)
    (f : Lp ℝ 2 (timeMeasure T)) : wienerIntegral hB hT f ∈ U := by
  let L := (wienerIntegral hB hT).toContinuousLinearMap
  have hp : pulseSpan T ≤ U.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change wienerIntegral hB hT (clockPulse s) ∈ U
    rw [wienerIntegral_pulse]
    exact h s
  exact (pulseSpan_dense hT).induction_on f (hU.preimage L.continuous)
    (fun z => hp z.property)

theorem intervalIntegral_mem_closedSubmodule (U : Submodule ℝ (Lp ℝ 2 P))
    (hU : IsClosed (U : Set (Lp ℝ 2 P))) {f : ℝ → Lp ℝ 2 P} {a b : ℝ}
    (hInt : IntervalIntegrable f volume a b) (hf : ∀ r ∈ uIcc a b, f r ∈ U) :
    (∫ r in a..b, f r) ∈ U := by
  suffices h : (∫ r in a..b, f r) ∈ Uᗮᗮ by
    simpa [Submodule.orthogonal_orthogonal_eq_closure,hU.closure_eq] using h
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  change (innerSL ℝ z) (∫ r in a..b, f r) = 0
  rw [← (innerSL ℝ z).intervalIntegral_comp_comm hInt]
  have he : (∫ r in a..b, (innerSL ℝ z) (f r)) = ∫ _ in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    change ⟪z,f r⟫_ℝ = 0
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hz _ (hf r hr)
  rw [he,intervalIntegral.integral_zero]

end LowRankFiltering
