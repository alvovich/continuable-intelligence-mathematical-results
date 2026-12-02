import LowRankFiltering.GramEmbedding
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Brownian motion defines the isometry for deterministic initial-interval steps -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set
open scoped InnerProductSpace ENNReal NNReal ProbabilityTheory Topology

abbrev Horizon (T : ℝ) := Set.Icc (0 : ℝ) T
noncomputable abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)

noncomputable def clockPulse {T : ℝ} (s : Horizon T) : Lp ℝ 2 (timeMeasure T) :=
  indicatorConstLp 2 measurableSet_Icc (measure_ne_top _ (Icc 0 (s : ℝ))) 1

private theorem clockPulse_pairing {T : ℝ} (s t : Horizon T) :
    ⟪clockPulse s, clockPulse t⟫_ℝ = min (s : ℝ) (t : ℝ) := by
  rw [clockPulse, clockPulse, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  have hst : Icc 0 (s : ℝ) ∩ Icc 0 (t : ℝ) = Icc 0 (min (s : ℝ) (t : ℝ)) := by
    ext u
    simp only [mem_inter_iff, mem_Icc, le_min_iff]
    tauto
  rw [hst, measureReal_def, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl ((min_le_left _ _).trans s.property.2)),
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min s.property.1 t.property.1)]

abbrev brownianTime {T : ℝ} (s : Horizon T) : ℝ≥0 := ⟨s.val, s.property.1⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)

include hB in
private theorem brownianMemLp (t : ℝ≥0) : MemLp (B t) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

noncomputable def brownianLp (t : ℝ≥0) : Lp ℝ 2 P := (brownianMemLp hB t).toLp (B t)

theorem brownianLp_inner (s t : ℝ≥0) :
    ⟪brownianLp hB s, brownianLp hB t⟫_ℝ = ((min s t : ℝ≥0) : ℝ) := by
  calc
    _ = ∫ ω, B s ω * B t ω ∂P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (brownianMemLp hB s),
        MemLp.coeFn_toLp (brownianMemLp hB t)] with x hx hy
      change ⟪brownianLp hB s x, brownianLp hB t x⟫_ℝ = _
      rw [show brownianLp hB s x = B s x from hx, show brownianLp hB t x = B t x from hy,
        real_inner_comm, Real.inner_apply, mul_comm]
    _ = cov[B s, B t; P] := by rw [covariance,hB.integral_eval,hB.integral_eval]; simp
    _ = _ := hB.covariance_eval s t

noncomputable def pulseSpan (T : ℝ) : Submodule ℝ (Lp ℝ 2 (timeMeasure T)) :=
  Submodule.span ℝ (range (@clockPulse T))

noncomputable def pulseInSpan {T : ℝ} (s : Horizon T) : pulseSpan T :=
  ⟨clockPulse s, Submodule.subset_span (mem_range_self s)⟩

/-- The actual Brownian random variables uniquely determine the isometric integral on finite
linear combinations of interval steps. -/
theorem exists_wienerStepEmbedding (T : ℝ) :
    ∃! I : pulseSpan T →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ s : Horizon T, I (pulseInSpan s) = brownianLp hB (brownianTime s) := by
  apply LowRankFiltering.GramEmbedding.exists_unique_embedding
  · apply (Submodule.span_range_subtype_eq_top_iff _ _).mpr
    rfl
  · intro s t
    change ⟪clockPulse s, clockPulse t⟫_ℝ = _
    rw [clockPulse_pairing, brownianLp_inner]
    rfl

end LowRankFiltering
