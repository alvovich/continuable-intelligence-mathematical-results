import LowRankFiltering.KalmanBucyCovariance

/-! # Covariance under deterministic centering and initial estimates -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter
open scoped ProbabilityTheory ENNReal NNReal Topology

variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}

@[instance_reducible] def rawObservationHistory (y : ι → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (y i) (inferInstance : MeasurableSpace ℝ)

omit m₀ in
private theorem comap_translate (y : Ω → ℝ) (a : ℝ) :
    MeasurableSpace.comap (fun ω => y ω + a) (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.comap y (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · have h : @Measurable Ω ℝ (MeasurableSpace.comap y inferInstance) inferInstance y :=
      Measurable.of_comap_le le_rfl
    exact (h.add measurable_const).comap_le
  · have h : @Measurable Ω ℝ
        (MeasurableSpace.comap (fun ω => y ω + a) inferInstance)
        inferInstance (fun ω => y ω + a) :=
      Measurable.of_comap_le le_rfl
    have h' : @Measurable Ω ℝ
        (MeasurableSpace.comap (fun ω => y ω + a) inferInstance) inferInstance y := by
      simpa only [Pi.sub_def,add_sub_cancel_right] using h.sub (measurable_const (a := a))
    exact h'.comap_le

omit m₀ in
theorem rawObservationHistory_translate (y : ι → Ω → ℝ) (a : ι → ℝ) :
    rawObservationHistory (fun i ω => y i ω + a i) = rawObservationHistory y := by
  simp only [rawObservationHistory,comap_translate]

theorem conditionalResidual_translate [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (x : Ω → ℝ) (hx : Integrable x P) (a : ℝ) :
    (fun ω => x ω + a - P[fun ω => x ω + a | m] ω) =ᵐ[P]
      (fun ω => x ω - P[x | m] ω) := by
  have h := condExp_add hx (integrable_const a) m
  rw [condExp_const hm a] at h
  filter_upwards [h] with ω h'
  change P[fun ω => x ω + a | m] ω = P[x | m] ω + a at h'
  rw [h']
  ring

theorem covariance_eq_of_ae_eq {x x' y y' : Ω → ℝ}
    (hx : x =ᵐ[P] x') (hy : y =ᵐ[P] y') :
    covariance x y P = covariance x' y' P := by
  rw [covariance,covariance,integral_congr_ae hx,integral_congr_ae hy]
  apply integral_congr_ae
  filter_upwards [hx,hy] with ω h₁ h₂
  rw [h₁,h₂]

/-- Centering the Gaussian process subtracts deterministic means from the observation and state.
The actual conditional error covariance is invariant under these two translations. -/
theorem optimalErrorCovariance_translate [IsFiniteMeasure P]
    (y : ι → Ω → ℝ) (hObs : rawObservationHistory y ≤ m₀)
    (x z : Ω → ℝ) (hx : Integrable x P) (hz : Integrable z P)
    (a : ι → ℝ) (b c : ℝ) :
    let m' := rawObservationHistory (fun i ω => y i ω + a i)
    let m := rawObservationHistory y
    covariance (fun ω => x ω + b - P[fun ω => x ω + b | m'] ω)
      (fun ω => z ω + c - P[fun ω => z ω + c | m'] ω) P =
    covariance (fun ω => x ω - P[x | m] ω)
      (fun ω => z ω - P[z | m] ω) P := by
  dsimp only
  rw [rawObservationHistory_translate]
  exact covariance_eq_of_ae_eq
    (conditionalResidual_translate hObs x hx b)
    (conditionalResidual_translate hObs z hz c)

theorem implementedErrorCovariance_translate [IsProbabilityMeasure P]
    (x z : Ω → ℝ) (hx : Integrable x P) (hz : Integrable z P) (a b : ℝ) :
    covariance (fun ω => x ω + a) (fun ω => z ω + b) P = covariance x z P := by
  rw [covariance_add_const_left hx, covariance_add_const_right hz]

end LowRankFiltering
