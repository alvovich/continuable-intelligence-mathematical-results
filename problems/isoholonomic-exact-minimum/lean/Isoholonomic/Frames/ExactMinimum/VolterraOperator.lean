import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! The bounded Volterra operator for integrable matrix controls. -/

noncomputable section
namespace Isoholonomic.VolterraOperator

open MeasureTheory Set Filter
open scoped ENNReal Interval

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

abbrev Time := Set.Icc (0 : ℝ) 1

def extend (Q : C(Time, A)) (t : ℝ) : A :=
  Q (Set.projIcc 0 1 zero_le_one t)

omit [NormedAlgebra ℝ A] in
theorem continuous_extend (Q : C(Time, A)) : Continuous (extend Q) :=
  Q.continuous.comp continuous_projIcc

omit [NormedAlgebra ℝ A] in
theorem integrable_product (Q : C(Time, A)) (u : Lp A 1 (volume : Measure ℝ)) :
    Integrable (fun s => extend Q s * u s) := by
  have hu := L1.integrable_coeFn u
  refine (hu.norm.const_mul ‖Q‖).mono'
    ((continuous_extend Q).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun s =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (Q.norm_coe_le_norm _) (norm_nonneg _))

def primitive (u : Lp A 1 (volume : Measure ℝ)) (Q : C(Time, A)) : C(Time, A) where
  toFun t := ∫ s in 0..t.val, extend Q s * u s
  continuous_toFun :=
    (intervalIntegral.continuous_primitive (fun _ _ => (integrable_product Q
      u).intervalIntegrable) 0).comp
      continuous_subtype_val

theorem norm_primitive_le (u : Lp A 1 (volume : Measure ℝ)) (Q : C(Time, A)) :
    ‖primitive u Q‖ ≤ ‖u‖ * ‖Q‖ := by
  have hL1 : ‖u‖ = ∫ s, ‖u s‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (L1.integrable_coeFn u).aestronglyMeasurable]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hu := (L1.integrable_coeFn u).norm.const_mul ‖Q‖
  change ‖∫ s in 0..t.val, extend Q s * u s‖ ≤ _
  rw [intervalIntegral.integral_of_le t.property.1]
  calc
    ‖∫ s in Ioc 0 t.val, extend Q s * u s‖
      ≤ ∫ s in Ioc 0 t.val, ‖extend Q s * u s‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 t.val, ‖Q‖ * ‖u s‖ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
      · exact hu.integrableOn
      · exact Filter.Eventually.of_forall fun s =>
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (Q.norm_coe_le_norm _) (norm_nonneg _))
    _ ≤ ∫ s, ‖Q‖ * ‖u s‖ := setIntegral_le_integral hu
      (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖u‖ * ‖Q‖ := by rw [integral_const_mul, ← hL1, mul_comm]

private def primitiveLinear : Lp A 1 (volume : Measure ℝ) →ₗ[ℝ]
    C(Time, A) →ₗ[ℝ] C(Time, A) :=
  LinearMap.mk₂ ℝ primitive
    (fun u v Q => by
      ext t
      have heq : (fun s => extend Q s * (u + v) s) =ᵐ[(volume : Measure ℝ)]
          fun s => extend Q s * u s + extend Q s * v s := by
        filter_upwards [Lp.coeFn_add u v] with s hs
        rw [hs, Pi.add_apply, mul_add]
      simp only [primitive, ContinuousMap.coe_mk, ContinuousMap.add_apply]
      rw [intervalIntegral.integral_congr_ae (heq.mono fun _ hs _ => hs),
        intervalIntegral.integral_add (integrable_product Q u).intervalIntegrable
          (integrable_product Q v).intervalIntegrable])
    (fun c u Q => by
      ext t
      have heq : (fun s => extend Q s * (c • u) s) =ᵐ[(volume : Measure ℝ)]
          fun s => c • (extend Q s * u s) := by
        filter_upwards [Lp.coeFn_smul c u] with s hs
        rw [hs, Pi.smul_apply, mul_smul_comm]
      simp only [primitive, ContinuousMap.coe_mk, ContinuousMap.smul_apply]
      rw [intervalIntegral.integral_congr_ae (heq.mono fun _ hs _ => hs),
        intervalIntegral.integral_smul])
    (fun u Q R => by
      ext t
      simp only [primitive, ContinuousMap.coe_mk, ContinuousMap.add_apply]
      have hadd : ∀ s, extend (Q + R) s * u s =
          extend Q s * u s + extend R s * u s := by
        intro s
        simp [extend, add_mul]
      simp_rw [hadd]
      exact intervalIntegral.integral_add (integrable_product Q u).intervalIntegrable
        (integrable_product R u).intervalIntegrable)
    (fun c u Q => by
      ext t
      simp only [primitive, ContinuousMap.coe_mk, ContinuousMap.smul_apply]
      have hsmul : ∀ s, extend (c • Q) s * u s = c • (extend Q s * u s) := by
        intro s
        simp [extend]
      simp_rw [hsmul]
      exact intervalIntegral.integral_smul c _)

/-- Integration against an \(L^1\) control is a bounded bilinear map
from controls and continuous paths to continuous paths. -/
def volterra : Lp A 1 (volume : Measure ℝ) →L[ℝ] C(Time, A) →L[ℝ] C(Time, A) :=
  primitiveLinear.mkContinuous₂ 1 fun u Q => by
    simpa [primitiveLinear] using norm_primitive_le u Q

theorem volterra_apply (u : Lp A 1 (volume : Measure ℝ)) (Q : C(Time, A)) (t : Time) :
    volterra u Q t = ∫ s in 0..t.val, extend Q s * u s :=
  rfl

theorem norm_volterra_apply_le (u : Lp A 1 (volume : Measure ℝ)) :
    ‖volterra u‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_primitive_le u)

end Isoholonomic.VolterraOperator

#print axioms Isoholonomic.VolterraOperator.volterra_apply
#print axioms Isoholonomic.VolterraOperator.norm_volterra_apply_le
