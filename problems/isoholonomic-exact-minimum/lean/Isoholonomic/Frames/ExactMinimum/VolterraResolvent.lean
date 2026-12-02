import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Isoholonomic.Frames.ExactMinimum.VolterraOperator
import Isoholonomic.Frames.ExactMinimum.VolterraMajorant

/-!
# Factorial majorization and the Volterra resolvent
-/

noncomputable section

namespace Isoholonomic.VolterraResolvent

section FactorialSeries

variable {B : Type*} [NormedRing B] [CompleteSpace B]

/-- A factorial majorant makes the power series absolutely summable. -/
theorem summable_powers_of_factorial_bound (V : B) (c : ℝ)
    (h : ∀ k : ℕ, ‖V ^ k‖ ≤ c ^ k / (k.factorial : ℝ)) :
    Summable (fun k : ℕ => V ^ k) := by
  exact Summable.of_norm_bounded_eventually (Real.summable_pow_div_factorial c)
    (Filter.Eventually.of_forall h)

/-- The geometric resolvent is a two-sided inverse under a factorial majorant. -/
def unit_one_sub_of_factorial_bound (V : B) (c : ℝ)
    (h : ∀ k : ℕ, ‖V ^ k‖ ≤ c ^ k / (k.factorial : ℝ)) : Bˣ where
  val := 1 - V
  inv := ∑' k : ℕ, V ^ k
  val_inv := (summable_powers_of_factorial_bound V c h).one_sub_mul_tsum_pow
  inv_val := (summable_powers_of_factorial_bound V c h).tsum_pow_mul_one_sub

end FactorialSeries

section Volterra

open MeasureTheory Set VolterraOperator
open scoped ENNReal Interval

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- Accumulated control norm from zero to the indicated time. -/
def controlMass (u : Lp A 1 (volume : Measure ℝ)) (t : ℝ) : ℝ :=
  ∫ s in 0..t, ‖u s‖

omit [NormedAlgebra ℝ A] in
theorem controlMass_nonneg (u : Lp A 1 (volume : Measure ℝ)) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ controlMass u t :=
  intervalIntegral.integral_nonneg_of_forall ht (fun _ => norm_nonneg _)

omit [NormedAlgebra ℝ A] in
theorem controlMass_le_norm (u : Lp A 1 (volume : Measure ℝ)) {t : ℝ}
    (ht : 0 ≤ t) : controlMass u t ≤ ‖u‖ := by
  have hu := (L1.integrable_coeFn u).norm
  have hL1 : ‖u‖ = ∫ s, ‖u s‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (L1.integrable_coeFn u).aestronglyMeasurable]
  rw [controlMass, intervalIntegral.integral_of_le ht, hL1]
  exact setIntegral_le_integral hu (Filter.Eventually.of_forall fun _ => norm_nonneg _)

omit [NormedAlgebra ℝ A] in
theorem continuous_controlMass (u : Lp A 1 (volume : Measure ℝ)) :
    Continuous (controlMass u) :=
  intervalIntegral.continuous_primitive (fun _ _ => (L1.integrable_coeFn
    u).norm.intervalIntegrable) 0

/-- Pointwise factorial bound with the accumulated norm at the actual evaluation time. -/
theorem norm_pow_apply_pointwise (u : Lp A 1 (volume : Measure ℝ)) (Q : C(Time, A))
    (k : ℕ) (t : Time) :
    ‖((volterra u) ^ k) Q t‖ ≤ ‖Q‖ * controlMass u t.val ^ k / (k.factorial : ℝ) := by
  induction k generalizing t with
  | zero => simpa using Q.norm_coe_le_norm t
  | succ k ih =>
      let R := ((volterra u) ^ k) Q
      have hR : ((volterra u) ^ (k + 1)) Q = volterra u R := by
        rw [pow_succ']
        rfl
      rw [hR, volterra_apply]
      let c : ℝ := ‖Q‖ / (k.factorial : ℝ)
      have hu : Integrable (fun s : ℝ => ‖u s‖) := (L1.integrable_coeFn u).norm
      have hmaj : IntervalIntegrable (fun s : ℝ => c * controlMass u s ^ k * ‖u s‖)
          volume 0 t.val :=
        hu.intervalIntegrable.continuousOn_mul
          ((continuous_const.mul ((continuous_controlMass u).pow k)).continuousOn)
      calc
        ‖∫ s in 0..t.val, VolterraOperator.extend R s * u s‖
          ≤ ∫ s in 0..t.val, ‖VolterraOperator.extend R s * u s‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.property.1
        _ ≤ ∫ s in 0..t.val, c * controlMass u s ^ k * ‖u s‖ := by
          apply intervalIntegral.integral_mono_on t.property.1
            (integrable_product R u).norm.intervalIntegrable hmaj
          intro s hs
          have hst : s ∈ Time := ⟨hs.1, hs.2.trans t.property.2⟩
          have hi := ih (⟨s, hst⟩ : Time)
          have hRnorm : ‖VolterraOperator.extend R s‖ ≤ ‖Q‖ * controlMass u s ^ k / (k.factorial
            : ℝ) := by
            rw [VolterraOperator.extend, Set.projIcc_of_mem _ hst]
            exact hi
          calc
            ‖VolterraOperator.extend R s * u s‖ ≤ ‖VolterraOperator.extend R s‖ * ‖u s‖ :=
              norm_mul_le _ _
            _ ≤ (‖Q‖ * controlMass u s ^ k / (k.factorial : ℝ)) * ‖u s‖ :=
              mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _)
            _ = c * controlMass u s ^ k * ‖u s‖ := by dsimp [c]; ring
        _ = ‖Q‖ * controlMass u t.val ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          simp_rw [mul_assoc c]
          rw [intervalIntegral.integral_const_mul]
          have hprimitive := VolterraMajorant.integral_primitive_pow
            (hu.intervalIntegrable (a := 0) (b := t.val)) k
          change c * (∫ s in 0..t.val, (∫ v in 0..s, ‖u v‖) ^ k * ‖u s‖) = _
          rw [hprimitive]
          change (‖Q‖ / (k.factorial : ℝ)) *
            (controlMass u t.val ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) = _
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring

/-- Operator-norm factorial bound for the iterates. -/
theorem norm_volterra_pow_le (u : Lp A 1 (volume : Measure ℝ)) (k : ℕ) :
    ‖(volterra u) ^ k‖ ≤ ‖u‖ ^ k / (k.factorial : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Q
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  refine (norm_pow_apply_pointwise u Q k t).trans ?_
  have hpow : controlMass u t.val ^ k ≤ ‖u‖ ^ k :=
    pow_le_pow_left₀ (controlMass_nonneg u t.property.1) (controlMass_le_norm u t.property.1) k
  calc
    ‖Q‖ * controlMass u t.val ^ k / (k.factorial : ℝ)
      ≤ ‖Q‖ * ‖u‖ ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity)
    _ = (‖u‖ ^ k / (k.factorial : ℝ)) * ‖Q‖ := by ring

variable [CompleteSpace A]

/-- The Volterra equation has a two-sided resolvent for every integrable control. -/
def volterraUnit (u : Lp A 1 (volume : Measure ℝ)) : (C(Time, A) →L[ℝ] C(Time, A))ˣ :=
  unit_one_sub_of_factorial_bound (volterra u) ‖u‖ (norm_volterra_pow_le u)

@[simp] theorem coe_volterraUnit (u : Lp A 1 (volume : Measure ℝ)) :
    (volterraUnit u : C(Time, A) →L[ℝ] C(Time, A)) = 1 - volterra u :=
  rfl

theorem isUnit_one_sub_volterra (u : Lp A 1 (volume : Measure ℝ)) :
    IsUnit (1 - volterra u) :=
  ⟨volterraUnit u, coe_volterraUnit u⟩

end Volterra

#print axioms summable_powers_of_factorial_bound
#print axioms unit_one_sub_of_factorial_bound
#print axioms norm_pow_apply_pointwise
#print axioms norm_volterra_pow_le
#print axioms isUnit_one_sub_volterra

end Isoholonomic.VolterraResolvent
