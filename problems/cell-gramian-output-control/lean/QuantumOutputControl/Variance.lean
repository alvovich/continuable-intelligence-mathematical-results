import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open intervalIntegral
open scoped Interval

namespace QuantumOutputControl

noncomputable def cellAverage (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, f t) / (b - a)

theorem centered_integral (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : Continuous f) :
    (∫ t in a..b, f t - cellAverage f a b) = 0 := by
  rw [integral_sub (hf.intervalIntegrable a b) (continuous_const.intervalIntegrable _ _),
    integral_const, smul_eq_mul, cellAverage]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem square_about_center (f : ℝ → ℝ) (a b c : ℝ) (hf : Continuous f) :
    (∫ t in a..b, (f t - c)^2) =
      (∫ t in a..b, (f t)^2) - 2 * c * (∫ t in a..b, f t) + (b - a) * c^2 := by
  have hsq : Continuous fun t => (f t)^2 := hf.pow 2
  have hlin : Continuous fun t => 2 * c * f t := continuous_const.mul hf
  have hint (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable g MeasureTheory.volume a b := hg.intervalIntegrable a b
  calc
    _ = ∫ t in a..b, (f t)^2 - 2 * c * f t + c^2 := by
      apply integral_congr
      intro t _
      ring
    _ = _ := by
      have hadd := integral_add (hint _ (hsq.sub hlin)) (hint _ (continuous_const (y := c^2)))
      have hsub := integral_sub (hint _ hsq) (hint _ hlin)
      simp only [Pi.sub_apply] at hadd hsub
      rw [hadd, hsub, integral_const_mul, integral_const, smul_eq_mul]

theorem cell_variance_identity (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : Continuous f) :
    (∫ t in a..b, (f t)^2) - (b-a) * (cellAverage f a b)^2 =
      ∫ t in a..b, (f t - cellAverage f a b)^2 := by
  rw [square_about_center f a b _ hf, cellAverage]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem cell_variance_le_center (f : ℝ → ℝ) (a b c : ℝ) (hab : a < b) (hf : Continuous f) :
    (∫ t in a..b, (f t - cellAverage f a b)^2) ≤ ∫ t in a..b, (f t - c)^2 := by
  have havg : (b-a) * cellAverage f a b = ∫ t in a..b, f t := by
    rw [cellAverage]
    field_simp [sub_ne_zero.mpr hab.ne']
  have hnon : 0 ≤ (b-a) * (c - cellAverage f a b)^2 := by positivity
  rw [← cell_variance_identity f a b hab hf, square_about_center f a b c hf, ← havg]
  linarith only [show (b-a) * (c - cellAverage f a b)^2 =
      (b-a)*c^2 - 2*c*((b-a)*cellAverage f a b) + (b-a)*(cellAverage f a b)^2 by ring, hnon]

theorem midpoint_square_integral (a b : ℝ) :
    (∫ t in a..b, (t - (a+b)/2)^2) = (b-a)^3 / 12 := by
  rw [square_about_center (fun t : ℝ => t) a b ((a+b)/2) continuous_id]
  rw [integral_pow, integral_id]
  norm_num
  ring

theorem cell_variance_mesh_bound (f : ℝ → ℝ) (a b L : ℝ) (hab : a < b)
    (hf : Continuous f)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f s - f t| ≤ L * |s - t|) :
    (∫ t in a..b, (f t)^2) - (b-a) * (cellAverage f a b)^2 ≤ L^2 * (b-a)^3/12 := by
  rw [cell_variance_identity f a b hab hf]
  have hx : Continuous fun t => t - (a+b)/2 := continuous_id.sub continuous_const
  have hy : Continuous fun t => (f t - f ((a+b)/2))^2 := (hf.sub continuous_const).pow 2
  calc
    _ ≤ ∫ t in a..b, (f t - f ((a+b)/2))^2 :=
      cell_variance_le_center f a b _ hab hf
    _ ≤ ∫ t in a..b, L^2 * (t - (a+b)/2)^2 := by
      apply integral_mono_on hab.le (hy.intervalIntegrable a b)
        ((continuous_const.mul (hx.pow 2)).intervalIntegrable a b)
      intro t ht
      have hm : (a+b)/2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
      have h := hLip t ht ((a+b)/2) hm
      have hs : |f t - f ((a+b)/2)| ^ 2 ≤ (L * |t - (a+b)/2|)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [mul_pow, sq_abs] using hs
    _ = _ := by rw [integral_const_mul, midpoint_square_integral]; ring

end QuantumOutputControl
