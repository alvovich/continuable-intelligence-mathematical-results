import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-! # Logarithmic moment powers and summable trace envelopes -/

namespace WignerDilation.OperatorProofs

open Filter
open scoped Topology

/-- A positive integer moment power proportional to the logarithm of the matrix size. -/
noncomputable def logPower (c : ℝ) (N : ℕ) : ℕ :=
  ⌈c * Real.log ((N : ℝ) + 1)⌉₊ + 1

theorem logPower_pos (c : ℝ) (N : ℕ) : 0 < logPower c N :=
  Nat.succ_pos _

private theorem shifted_size_ge_one (N : ℕ) : 1 ≤ (N : ℝ) + 1 :=
  le_add_of_nonneg_left (Nat.cast_nonneg N)

private theorem shifted_size_tendsto :
    Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private theorem logPower_le (c : ℝ) (hc : 0 < c) (N : ℕ) :
    (logPower c N : ℝ) ≤ c * Real.log ((N : ℝ) + 1) + 2 := by
  have hnon : 0 ≤ c * Real.log ((N : ℝ) + 1) :=
    mul_nonneg hc.le (Real.log_nonneg (shifted_size_ge_one N))
  have hu := Nat.ceil_lt_add_one hnon
  unfold logPower
  push_cast
  linarith

/-- Every fixed polynomial in the logarithmic degree is eventually below half the size. -/
theorem eventually_logPower_budget {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, A * (2 * (logPower c N : ℝ) + 1) ^ m / ((N : ℝ) + 1) ≤ 1 / 2 := by
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp shifted_size_tendsto
  let M : ℝ := A * (2 * c + 5) ^ m
  have hM : 0 < M := by dsimp [M]; positivity
  have step : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ m‖ ≤ (1 / (2 * M)) * ‖id x‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := m)).bound (by positivity)
  filter_upwards [hlog.eventually_ge_atTop 1, shifted_size_tendsto.eventually step] with N hN hbound
  have hL := logPower_le c hc N
  have hinner : 2 * (logPower c N : ℝ) + 1 ≤ (2 * c + 5) * Real.log ((N : ℝ) + 1) := by
    nlinarith only [hL, hN]
  have hcast : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlognon := Real.log_nonneg (shifted_size_ge_one N)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (logPower c N : ℝ) + 1) hinner m
  have hupper : Real.log ((N : ℝ) + 1) ^ m ≤ (1 / (2 * M)) * ((N : ℝ) + 1) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlognon _),
      abs_of_nonneg hcast.le] using hbound
  apply (div_le_iff₀ hcast).mpr
  have hcoeff : M * (1 / (2 * M)) = 1 / 2 := by field_simp
  calc
    A * (2 * (logPower c N : ℝ) + 1) ^ m ≤
        A * (((2 * c + 5) * Real.log ((N : ℝ) + 1)) ^ m) :=
      mul_le_mul_of_nonneg_left hpow hA.le
    _ = M * (Real.log ((N : ℝ) + 1) ^ m) := by rw [mul_pow, ← mul_assoc]
    _ ≤ M * ((1 / (2 * M)) * ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hupper hM.le
    _ = (1 / 2) * ((N : ℝ) + 1) := by rw [← mul_assoc, hcoeff]

/-- The moment-to-threshold ratio decays as the inverse cube of the size. -/
theorem logPower_ratio_bound {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (N : ℕ) :
    r ^ logPower (3 / (-Real.log r)) N ≤ (((N : ℝ) + 1) ^ 3)⁻¹ := by
  let c := 3 / (-Real.log r)
  have hneg : Real.log r < 0 := Real.log_neg hr hr₁
  have hc : 0 < c := div_pos (by norm_num) (neg_pos.mpr hneg)
  have hx : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpow : c * Real.log ((N : ℝ) + 1) ≤ (logPower c N : ℝ) := by
    have h := Nat.le_ceil (c * Real.log ((N : ℝ) + 1))
    unfold logPower
    push_cast
    linarith
  have heq : Real.log r * (c * Real.log ((N : ℝ) + 1)) =
      Real.log ((N : ℝ) + 1) * (-3 : ℝ) := by
    dsimp [c]
    calc
      _ = (3 * Real.log ((N : ℝ) + 1)) * (Real.log r / -Real.log r) := by ring
      _ = _ := by rw [div_neg, div_self hneg.ne]; ring
  change r ^ logPower c N ≤ _
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr, ← Real.rpow_natCast, ← Real.rpow_neg hx.le,
    Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  change Real.log r * (logPower c N : ℝ) ≤ Real.log ((N : ℝ) + 1) * (-3 : ℝ)
  rw [← heq]
  exact mul_le_mul_of_nonpos_left hpow hneg.le

end WignerDilation.OperatorProofs
