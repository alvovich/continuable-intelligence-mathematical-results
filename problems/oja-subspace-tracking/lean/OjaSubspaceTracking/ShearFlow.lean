import OjaSubspaceTracking.Examples
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OjaSubspaceTracking

open Real Set MeasureTheory
open scoped Interval

noncomputable section

/-- Physical slope from an arbitrary initial line and a continuous shear. -/
def shearSlope (a : ℝ → ℝ) (ε t₀ w₀ t : ℝ) : ℝ :=
  Real.exp (-((t - t₀) / ε)) *
    (w₀ + ε⁻¹ * ∫ s in t₀..t, Real.exp ((s - t₀) / ε) * a s)

@[simp] theorem shearSlope_initial (a : ℝ → ℝ) (ε t₀ w₀ : ℝ) :
    shearSlope a ε t₀ w₀ t₀ = w₀ := by
  simp [shearSlope]

/-- The explicit physical slope solves the exact scalar equation. -/
theorem shearSlope_equation {a : ℝ → ℝ} (ha : Continuous a) {ε : ℝ}
    (t₀ w₀ t : ℝ) : HasDerivAt (shearSlope a ε t₀ w₀) ((a t - shearSlope a ε t₀ w₀ t) / ε) t := by
  let h (s : ℝ) := Real.exp ((s - t₀) / ε) * a s
  have hh : Continuous h := by
    dsimp [h]
    fun_prop
  have hd₁ := (((hasDerivAt_id t).sub_const t₀).div_const ε).neg.exp
  have hd₂ : HasDerivAt (fun s ↦ ∫ u in t₀..s, h u) (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable t₀ t)
      hh.stronglyMeasurable.stronglyMeasurableAtFilter (hh.continuousAt)
  have hd := hd₁.mul ((hd₂.const_mul ε⁻¹).const_add w₀)
  change HasDerivAt (shearSlope a ε t₀ w₀) _ t at hd
  convert hd using 1
  dsimp [shearSlope, h]
  have hExp : Real.exp (-((t - t₀) / ε)) * Real.exp ((t - t₀) / ε) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [one_div]
  rw [show Real.exp (-((t - t₀) / ε)) *
      (ε⁻¹ * (Real.exp ((t - t₀) / ε) * a t)) = a t / ε by
    rw [show Real.exp (-((t - t₀) / ε)) *
        (ε⁻¹ * (Real.exp ((t - t₀) / ε) * a t)) =
        Real.exp (-((t - t₀) / ε)) * Real.exp ((t - t₀) / ε) * (a t * ε⁻¹) by ring,
      hExp, one_mul, div_eq_mul_inv]
  ]
  ring

/-- The physical residual satisfies the exact graph-coordinate equation of a moving shear. -/
theorem shearSlope_residual_equation {a : ℝ → ℝ} (ha : Continuous a) {ε : ℝ}
    (t₀ w₀ : ℝ) {t da : ℝ} (had : HasDerivAt a da t) :
    HasDerivAt (fun s ↦ shearSlope a ε t₀ w₀ s - a s)
      (-((shearSlope a ε t₀ w₀ t - a t) / ε) - da) t := by
  have h := (shearSlope_equation ha (ε := ε) t₀ w₀ t).sub had
  rw [show (a t - shearSlope a ε t₀ w₀ t) / ε - da =
    -((shearSlope a ε t₀ w₀ t - a t) / ε) - da by ring] at h
  exact h

theorem kernel_integral {ε : ℝ} (hε : ε ≠ 0) (t u v : ℝ) :
    ∫ s in u..v, Real.exp ((s - t) / ε) =
      ε * (Real.exp ((v - t) / ε) - Real.exp ((u - t) / ε)) := by
  have hd (s : ℝ) : HasDerivAt (fun x ↦ ε * Real.exp ((x - t) / ε))
      (Real.exp ((s - t) / ε)) s := by
    have h := (((hasDerivAt_id s).sub_const t).div_const ε).exp.const_mul ε
    change HasDerivAt _ (ε * (Real.exp ((s - t) / ε) * (1 / ε))) s at h
    rw [show ε * (Real.exp ((s - t) / ε) * (1 / ε)) =
      Real.exp ((s - t) / ε) by field_simp] at h
    exact h
  have hc : Continuous (fun s : ℝ ↦ Real.exp ((s - t) / ε)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable u v)]
  ring

/-- The integrating-factor formula in physical units for an arbitrary continuous shear. -/
theorem shearSlope_kernel (a : ℝ → ℝ) (ε t₀ w₀ t : ℝ) :
    shearSlope a ε t₀ w₀ t = Real.exp ((t₀ - t) / ε) * w₀ +
      ε⁻¹ * ∫ s in t₀..t, Real.exp ((s - t) / ε) * a s := by
  have hexp : -((t - t₀) / ε) = (t₀ - t) / ε := by ring
  rw [shearSlope, hexp, mul_add, ← mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem abs_kernel_tail_le (a : ℝ → ℝ) (ha : Continuous a)
    (b : ℝ) (hb : ∀ s, |a s| ≤ b) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {u v : ℝ} (huv : u ≤ v) :
    |∫ s in u..v, Real.exp ((s - t) / ε) * a s| ≤
      b * (ε * (Real.exp ((v - t) / ε) - Real.exp ((u - t) / ε))) := by
  have hk : Continuous (fun s : ℝ ↦ Real.exp ((s - t) / ε)) := by fun_prop
  refine (intervalIntegral.abs_integral_le_integral_abs huv).trans ?_
  rw [← kernel_integral hε.ne' t u v, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on huv ((hk.mul ha).abs.intervalIntegrable u v)
    ((hk.const_mul b).intervalIntegrable u v)
  intro s _
  dsimp only [Pi.mul_apply]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb s) (Real.exp_nonneg _)

/-- The sinusoidal case tracks at the exact rate and forcing bound in the note. -/
theorem sinusoidal_shear_tracking {ε t₀ t : ℝ} (hε : 0 < ε) (ht : t₀ ≤ t) (w₀ : ℝ) :
    |shearSlope Real.sin ε t₀ w₀ t - Real.sin t| ≤
      Real.exp (-(t - t₀) / ε) * |w₀ - Real.sin t₀| +
        ε * (1 - Real.exp (-(t - t₀) / ε)) := by
  let z (s : ℝ) := shearSlope Real.sin ε t₀ w₀ s - Real.sin s
  let b (s : ℝ) := Real.exp ((s - t₀) / ε)
  have hd (s : ℝ) : HasDerivAt (fun s ↦ b s * z s) (-(b s * Real.cos s)) s := by
    have h₁ := (((hasDerivAt_id s).sub_const t₀).div_const ε).exp
    have h₂ := shearSlope_residual_equation Real.continuous_sin (ε := ε) t₀ w₀
      (Real.hasDerivAt_sin s)
    have h := h₁.mul h₂
    change HasDerivAt (fun u ↦ b u * z u)
      (b s * (1 / ε) * z s + b s * (-(z s / ε) - Real.cos s)) s at h
    convert h using 1
    ring
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((hb.mul Real.continuous_cos).neg.intervalIntegrable t₀ t)
  have hInit : b t₀ * z t₀ = w₀ - Real.sin t₀ := by simp [b, z]
  rw [hInit, intervalIntegral.integral_neg] at hI
  have he (s : ℝ) : Real.exp ((t₀ - t) / ε) * b s = Real.exp ((s - t) / ε) := by
    change Real.exp ((t₀ - t) / ε) * Real.exp ((s - t₀) / ε) = _
    rw [← Real.exp_add]
    congr 1
    ring
  have hz : z t = Real.exp ((t₀ - t) / ε) * (w₀ - Real.sin t₀) -
      ∫ s in t₀..t, Real.exp ((s - t) / ε) * Real.cos s := by
    have hf : Real.exp ((t₀ - t) / ε) * (∫ s in t₀..t, b s * Real.cos s) =
        ∫ s in t₀..t, Real.exp ((s - t) / ε) * Real.cos s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← mul_assoc, he]
    rw [← hf, ← mul_sub, show w₀ - Real.sin t₀ - (∫ s in t₀..t, b s * Real.cos s) = b t * z t by
      linarith, ← mul_assoc, he, sub_self, zero_div, Real.exp_zero, one_mul]
  change |z t| ≤ _
  rw [hz, show -(t - t₀) / ε = (t₀ - t) / ε by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  apply add_le_add_right
  simpa only [one_mul, sub_self, zero_div, Real.exp_zero] using
    abs_kernel_tail_le Real.cos Real.continuous_cos 1 Real.abs_cos_le_one hε t ht

end

end OjaSubspaceTracking
