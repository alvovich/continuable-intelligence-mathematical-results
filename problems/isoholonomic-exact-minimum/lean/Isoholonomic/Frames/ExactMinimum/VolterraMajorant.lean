import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Scalar integration identity for the iterates of the Volterra operator. -/

namespace Isoholonomic.VolterraMajorant

open MeasureTheory Set
open scoped Interval

/-- Integrating an integrable majorant against a power of its primitive. -/
theorem integral_primitive_pow {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) (k : ℕ) :
    (∫ s in 0..t, (∫ v in 0..s, f v) ^ k * f s) =
      (∫ s in 0..t, f s) ^ (k + 1) / (k + 1 : ℕ) := by
  let J : ℝ → ℝ := fun x => ∫ s in 0..x, f s
  have hJ : AbsolutelyContinuousOnInterval J 0 t :=
    hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hpow (m : ℕ) : AbsolutelyContinuousOnInterval (fun x => J x ^ (m + 1)) 0 t := by
    induction m with
    | zero => simpa only [Nat.zero_add, pow_one] using hJ
    | succ m ih =>
        have heq : (fun x => J x ^ (m.succ + 1)) = ((fun x => J x ^ (m + 1)) * J) := by
          funext x
          exact pow_succ (J x) (m + 1)
        rw [heq]
        exact ih.mul hJ
  have hderiv : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 t →
      deriv (fun s => J s ^ (k + 1)) x = (k + 1 : ℕ) * (J x ^ k * f x) := by
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxt
    have hxi : x ∈ Set.uIcc 0 t := uIoc_subset_uIcc hxt
    have hxJ : HasDerivAt J (f x) x := hx hxi 0 left_mem_uIcc
    change deriv (J ^ (k + 1)) x = _
    rw [(hxJ.pow (k + 1)).deriv]
    push_cast
    ring
  have hFTC := (hpow k).integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_const_mul] at hFTC
  have hzero : J 0 = 0 := by simp [J]
  rw [hzero, zero_pow (Nat.succ_ne_zero k), sub_zero] at hFTC
  apply (eq_div_iff (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)).mpr
  change (∫ s in 0..t, J s ^ k * f s) * _ = J t ^ (k + 1)
  rwa [mul_comm]

end Isoholonomic.VolterraMajorant

#print axioms Isoholonomic.VolterraMajorant.integral_primitive_pow
