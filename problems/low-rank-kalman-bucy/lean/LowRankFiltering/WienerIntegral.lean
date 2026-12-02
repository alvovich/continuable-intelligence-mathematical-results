import LowRankFiltering.WienerEmbedding
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Deterministic Wiener integration over all square-integrable time kernels -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral
open scoped InnerProductSpace ENNReal NNReal ProbabilityTheory Topology

private theorem pulseSpan_orthogonal {T : ℝ} (hT : 0 ≤ T) : (pulseSpan T)ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have hInt : IntegrableOn (fun t => f t) (Icc 0 T) :=
    (Lp.memLp f).integrable (by norm_num)
  have hInt' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hInt
  have hPrimitive (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ x in 0..s, f x) = 0 := by
    have hS : clockPulse (⟨s,hs⟩ : Horizon T) ∈ pulseSpan T :=
      Submodule.subset_span ⟨⟨s,hs⟩,rfl⟩
    have hs' := (Submodule.mem_orthogonal _ _).mp hf _ hS
    rw [clockPulse, L2.inner_indicatorConstLp_one] at hs'
    change (∫ x in Icc 0 s, f x ∂volume.restrict (Icc 0 T)) = 0 at hs'
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl hs.2),
      integral_Icc_eq_integral_Ioc, ← integral_of_le hs.1] at hs'
    exact hs'
  have hDeriv := hInt'.ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hDeriv
  have hZero : ∀ᵐ x ∂volume.restrict (Ioo 0 T), f x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hDeriv] with x hx hx'
    have hi := hx ⟨hx'.1.le,hx'.2.le⟩ 0 ⟨le_rfl,hT⟩
    have hneigh : (0 : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => ∫ t in 0..y, f t) := by
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
      exact (hPrimitive y ⟨hy.1.le,hy.2.le⟩).symm
    exact (hi.congr_of_eventuallyEq hneigh).unique (hasDerivAt_const x (0 : ℝ))
  apply Lp.ext
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))] at hZero
  filter_upwards [hZero, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeMeasure T)] with x hx hz
  exact hx.trans hz.symm

theorem pulseSpan_dense {T : ℝ} (hT : 0 ≤ T) :
    DenseRange (pulseSpan T).subtypeL := by
  change DenseRange (fun x : pulseSpan T => (x : Lp ℝ 2 (timeMeasure T)))
  have hr : Set.range (fun x : pulseSpan T => (x : Lp ℝ 2 (timeMeasure T))) =
      (pulseSpan T : Set (Lp ℝ 2 (timeMeasure T))) := Subtype.range_coe
  rw [DenseRange, hr, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, pulseSpan_orthogonal hT,
    Submodule.bot_orthogonal_eq_top]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)

/-- The actual Brownian source induces the unique deterministic Wiener isometry on all of L². -/
theorem exists_wienerIntegral {T : ℝ} (hT : 0 ≤ T) :
    ∃ I : Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ s : Horizon T, I (clockPulse s) = brownianLp hB (brownianTime s) := by
  obtain ⟨E,hE,_⟩ := exists_wienerStepEmbedding hB T
  let S := (pulseSpan T).subtypeL
  let L := E.toContinuousLinearMap.extend S
  have hDense : DenseRange S := pulseSpan_dense hT
  have hIso : IsUniformInducing S := isometry_subtype_coe.isUniformInducing
  have hExt (x : pulseSpan T) : L (S x) = E x :=
    E.toContinuousLinearMap.extend_eq hDense hIso x
  have hNorm (x : Lp ℝ 2 (timeMeasure T)) : ‖L x‖ = ‖x‖ := by
    refine hDense.induction_on x (isClosed_eq L.continuous.norm continuous_norm) ?_
    intro a
    rw [hExt, E.norm_map]
    rfl
  let I : Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P :=
    { toLinearMap := L.toLinearMap, norm_map' := hNorm }
  exact ⟨I, fun s => (hExt (pulseInSpan s)).trans (hE s)⟩

noncomputable def wienerIntegral {T : ℝ} (hT : 0 ≤ T) :
    Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (exists_wienerIntegral hB hT).choose

theorem wienerIntegral_pulse {T : ℝ} (hT : 0 ≤ T) (s : Horizon T) :
    wienerIntegral hB hT (clockPulse s) = brownianLp hB (brownianTime s) :=
  (exists_wienerIntegral hB hT).choose_spec s

theorem wienerIntegral_isometry {T : ℝ} (hT : 0 ≤ T) (f g : Lp ℝ 2 (timeMeasure T)) :
    ⟪wienerIntegral hB hT f, wienerIntegral hB hT g⟫_ℝ = ∫ x, f x * g x ∂timeMeasure T := by
  rw [LinearIsometry.inner_map_map, L2.inner_def]
  simp only [Real.inner_apply]

end LowRankFiltering
