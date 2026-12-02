import WignerDilation.OperatorProofs.PencilWordVariance
import WignerDilation.OperatorProofs.PencilWordLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory Equiv
open scoped BigOperators ENNReal Topology

theorem ae_tendsto_zero_of_square_deviation_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℂ) (C : ℝ)
    (hInt : ∀ N, Integrable (fun ω ↦ ‖X N ω‖ ^ 2) μ)
    (hB : ∀ N, (∫ ω, ‖X N ω‖ ^ 2 ∂μ) ≤ C * (((N : ℝ) + 1)⁻¹) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ X N ω) atTop (𝓝 0) := by
  have hEvent (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ‖X N ω‖ < ε := by
    let s (N : ℕ) := {ω | ε ≤ ‖X N ω‖}
    let upper (N : ℕ) := C / ε ^ 2 * (((N : ℝ) + 1)⁻¹) ^ 2
    have hMeasure (N : ℕ) : μ (s N) ≤ ENNReal.ofReal (upper N) := by
      have hSub : s N ⊆ {ω | ε ^ 2 ≤ ‖X N ω‖ ^ 2} :=
        fun _ h ↦ pow_le_pow_left₀ hε.le h 2
      have hh : ε ^ 2 * μ.real (s N) ≤ C * (((N : ℝ) + 1)⁻¹) ^ 2 := by
        apply (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (sq_nonneg ε)).trans
        exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hInt N) (ε ^ 2)).trans (hB N)
      have hReal : μ.real (s N) ≤ upper N := by
        unfold upper
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε 2), mul_comm]
        exact hh
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hReal)
    have hSummable : Summable upper := by
      have hi : Summable (fun N : ℕ ↦ (((N : ℝ) + 1) ^ 2)⁻¹) := by
        exact (by simpa only [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)))
      simpa [upper, inv_pow] using hi.mul_left (C / ε ^ 2)
    have hFinite : (∑' N, μ (s N)) ≠ ∞ :=
      ne_top_of_le_ne_top hSummable.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hMeasure)
    filter_upwards [MeasureTheory.ae_eventually_notMem hFinite] with ω hω
    exact hω.mono fun _ h ↦ lt_of_not_ge h
  have hSeq : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ N in atTop, ‖X N ω‖ < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k ↦ hEvent _ (by positivity)
  filter_upwards [hSeq] with ω hω
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  simpa only [dist_zero_right] using (hω k).mono fun _ h ↦ h.trans hk

/-- The actual normalized traces of any fixed even Gaussian word converge almost
surely to their maximal colored Wick count. No independence across dimensions is needed. -/
theorem ae_tendsto_normalizedTrace_coloredWord
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m p : ℕ} (hm : m + 1 = 2 * p)
    (g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ)
    (hI : ∀ N, iIndepFun (g N) μ) (hg : ∀ N j, HasLaw (g N j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ normalizedGUEWord (fun j ↦ g N j ω) c)
      atTop (𝓝 (maximalColoredWickCount p c)) := by
  let X (N : ℕ) (ω : Ω) := normalizedGUEWord (fun j ↦ g N j ω) c
  let E (N : ℕ) := ∫ ω, X N ω ∂μ
  let C : ℝ := Nat.card {a : Perm (Fin (m + 1) ⊕ Fin (m + 1)) // IsWickPair a}
  have hFluc (N : ℕ) :=
    normalizedGUEWord_square_fluctuation (Nat.succ_pos N) hm (g N) (hI N) (hg N) c
  have hCenter : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ X N ω - E N) atTop (𝓝 0) := by
    exact ae_tendsto_zero_of_square_deviation_bound (fun N ω ↦ X N ω - E N) C
      (fun N ↦ (hFluc N).1) (fun N ↦ by simpa only [Nat.cast_succ] using (hFluc N).2)
  have hE : Tendsto E atTop (𝓝 (maximalColoredWickCount p c)) :=
    tendsto_expected_normalizedTrace_coloredWord hm g hI hg c
  filter_upwards [hCenter] with ω hω
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using hω.add hE

end WignerDilation.OperatorProofs
