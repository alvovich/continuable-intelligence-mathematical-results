import WignerDilation.OperatorProofs.LogarithmicPowers
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Transfer a logarithmic positive trace bound to an almost-sure upper edge -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measure_edge_tail {X Z : Ω → ℝ} {p : ℕ} {u B n : ℝ}
    (hu : 0 < u) (hX : ∀ ω, 0 ≤ X ω) (hZ : Integrable Z μ)
    (hdom : ∀ ω, X ω ^ p ≤ Z ω)
    (hM : ∫ ω, Z ω ∂μ ≤ 2 * n * B ^ p) :
    μ {ω | u ≤ X ω} ≤ ENNReal.ofReal (2 * n * (B / u) ^ p) := by
  have hsmall : {ω | u ≤ X ω} ⊆ {ω | u ^ p ≤ Z ω} :=
    fun ω hw => (pow_le_pow_left₀ hu.le hw p).trans (hdom ω)
  have hpos : 0 < u ^ p := pow_pos hu p
  have hbound := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (pow_nonneg (hX ω) p).trans (hdom ω)) hZ (u ^ p)).trans hM
  have hmon : μ.real {ω | u ≤ X ω} ≤ μ.real {ω | u ^ p ≤ Z ω} :=
    measureReal_mono hsmall
  have hreal : μ.real {ω | u ≤ X ω} ≤ 2 * n * (B / u) ^ p := by
    calc
      _ ≤ (2 * n * B ^ p) / u ^ p := (le_div_iff₀ hpos).mpr (by
        rw [mul_comm (μ.real _)]
        exact (mul_le_mul_of_nonneg_left hmon hpos.le).trans hbound)
      _ = _ := by rw [div_pow, mul_div_assoc]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem shifted_inv_square_summable :
    Summable (fun N : ℕ => 2 * (((N : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun N : ℕ => (((N : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 (by decide))
  exact h.mul_left 2

/-- A fixed dimension factor in the trace bound preserves the summable upper-edge estimate. -/
theorem ae_eventually_trace_moment_upper_edge_scaled
    (X : ℕ → Ω → ℝ) (Z : ℕ → ℕ → Ω → ℝ) {B A K : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hK : 0 < K) (m : ℕ)
    (hX : ∀ N ω, 0 ≤ X N ω) (hZ : ∀ N p, Integrable (Z N p) μ)
    (hdom : ∀ N p ω, (X N ω) ^ p ≤ Z N p ω)
    (hmom : ∀ N p : ℕ, 0 < p → A * (2 * (p : ℝ) + 1) ^ m / ((N : ℝ) + 1) ≤ 1 / 2 →
      (∫ ω, Z N p ω ∂μ) ≤ 2 * (K * ((N : ℝ) + 1)) * B ^ p) :
    ∀ᵐ ω ∂μ, ∀ u > B, ∀ᶠ N : ℕ in atTop, X N ω < u := by
  have particular {u : ℝ} (hu : B < u) : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, X N ω < u := by
    have hu0 := hB.trans hu
    let r := B / u
    have hr0 : 0 < r := div_pos hB hu0
    have hr1 : r < 1 := (div_lt_one hu0).mpr hu
    let c := 3 / (-Real.log r)
    have hc : 0 < c := div_pos (by norm_num) (neg_pos.mpr (Real.log_neg hr0 hr1))
    have h : ∀ᶠ N : ℕ in atTop, μ {ω | u ≤ X N ω} ≤
        ENNReal.ofReal (2 * K * (((N : ℝ) + 1) ^ 2)⁻¹) := by
      filter_upwards [eventually_logPower_budget hc hA m] with N hN
      let p := logPower c N
      let n : ℝ := (N : ℝ) + 1
      have hn : 0 < n := by dsimp [n]; positivity
      apply (measure_edge_tail hu0 (hX N) (hZ N p) (hdom N p)
        (hmom N p (logPower_pos c N) hN)).trans
      apply ENNReal.ofReal_le_ofReal
      have hrp : r ^ p ≤ (n ^ 3)⁻¹ := logPower_ratio_bound hr0 hr1 N
      change 2 * (K * n) * r ^ p ≤ 2 * K * (n ^ 2)⁻¹
      apply (mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ 2 * (K * n))).trans_eq
      field_simp
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h
    let s (N : ℕ) : Set Ω := if N₀ ≤ N then {ω | u ≤ X N ω} else ∅
    let e (N : ℕ) : ℝ≥0 := (2 * K * (((N : ℝ) + 1) ^ 2)⁻¹).toNNReal
    have he (N : ℕ) : (e N : ℝ) = 2 * K * (((N : ℝ) + 1) ^ 2)⁻¹ :=
      Real.coe_toNNReal _ (by positivity)
    have heSum : (∑' N, (e N : ℝ≥0∞)) ≠ ∞ := by
      rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, show (fun N => (e N : ℝ)) =
        (fun N : ℕ => 2 * K * (((N : ℝ) + 1) ^ 2)⁻¹) from funext he]
      simpa only [← mul_assoc, mul_comm K 2] using shifted_inv_square_summable.mul_left K
    have hs (N : ℕ) : μ (s N) ≤ ↑(e N) := by
      by_cases hn : N₀ ≤ N
      · rw [show s N = {ω | u ≤ X N ω} from if_pos hn, ← ENNReal.ofReal_coe_nnreal, he N]
        exact hN₀ N hn
      · simp [s, hn]
    filter_upwards [MeasureTheory.ae_eventually_notMem
      (ne_top_of_le_ne_top heSum (ENNReal.tsum_le_tsum hs))] with ω hω
    filter_upwards [hω, Filter.eventually_ge_atTop N₀] with N hnot hkN
    simpa only [s, if_pos hkN, Set.mem_ofPred_eq, not_le] using hnot
  have hcount : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
      X N ω < B + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => particular (lt_add_of_pos_right _ (by positivity))
  filter_upwards [hcount] with ω hω
  intro u hu
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hu)
  exact (hω k).mono fun N h => h.trans (by linarith)

/-- A polynomial range for the trace moments suffices for the actual almost-sure upper edge. -/
theorem ae_eventually_trace_moment_upper_edge
    (X : ℕ → Ω → ℝ) (Z : ℕ → ℕ → Ω → ℝ) {B A : ℝ} (hB : 0 < B) (hA : 0 < A) (m : ℕ)
    (hX : ∀ N ω, 0 ≤ X N ω) (hZ : ∀ N p, Integrable (Z N p) μ)
    (hdom : ∀ N p ω, (X N ω) ^ p ≤ Z N p ω)
    (hmom : ∀ N p : ℕ, 0 < p → A * (2 * (p : ℝ) + 1) ^ m / ((N : ℝ) + 1) ≤ 1 / 2 →
      (∫ ω, Z N p ω ∂μ) ≤ 2 * ((N : ℝ) + 1) * B ^ p) :
    ∀ᵐ ω ∂μ, ∀ u > B, ∀ᶠ N : ℕ in atTop, X N ω < u := by
  apply ae_eventually_trace_moment_upper_edge_scaled X Z hB hA (show 0 < (1 : ℝ) by norm_num)
    m hX hZ hdom
  simpa only [one_mul] using hmom

end WignerDilation.OperatorProofs
