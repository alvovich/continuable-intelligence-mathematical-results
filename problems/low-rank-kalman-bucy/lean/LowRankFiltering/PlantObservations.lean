import LowRankFiltering.StochasticWitness
import LowRankFiltering.TimeKernelWindows

/-! # The actual state and observation process on a finite horizon -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix intervalIntegral
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W N : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hN : IsPreBrownianReal N P)
variable {T : ℝ} (hT : 0 ≤ T) (X : Fin 3 → Lp ℝ 2 P)

theorem initialLinear_comp (A B : Mat3) (x : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    initialLinear A (initialLinear B x) i = initialLinear (A*B) x i := by
  simp only [initialLinear,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem initialLinear_add (A : Mat3) (x y : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    initialLinear A (fun k => x k + y k) i = initialLinear A x i + initialLinear A y i := by
  simp [initialLinear,smul_add,Finset.sum_add_distrib]

theorem initialLinear_sub (A : Mat3) (x y : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    initialLinear A (fun k => x k - y k) i = initialLinear A x i - initialLinear A y i := by
  simp [initialLinear,smul_sub,Finset.sum_sub_distrib]

theorem initialLinear_one (x : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    initialLinear 1 x i = x i := by
  classical
  simp [initialLinear, Matrix.one_apply,ite_smul]

noncomputable def processCoordinate (t r : ℝ) (i : Fin 3) : ℝ :=
  (witnessTransition t r * input) i 0

@[fun_prop] theorem continuous_processCoordinate (t : ℝ) (i : Fin 3) :
    Continuous (fun r => processCoordinate t r i) := by
  unfold processCoordinate
  fun_prop

noncomputable def plantNoise (t a b : ℝ) (i : Fin 3) : Lp ℝ 2 P :=
  wienerIntegral hW hT (windowKernel hT (fun r => processCoordinate t r i)
    (continuous_processCoordinate t i) a b)

noncomputable def plantState (t : ℝ) (i : Fin 3) : Lp ℝ 2 P :=
  initialLinear (witnessTransition t 0)
    (fun k => X k + plantNoise hW hT 0 0 t k) i

theorem continuousOn_plantState (i : Fin 3) :
    ContinuousOn (fun t => plantState hW hT X t i) (Icc 0 T) := by
  unfold plantState initialLinear
  apply continuousOn_finsetSum
  intro j _
  apply (show Continuous (fun t => witnessTransition t 0 i j) by fun_prop).continuousOn.smul
  apply continuousOn_const.add
  exact (wienerIntegral hW hT).continuous.comp_continuousOn
    (continuousOn_windowKernel hT _ (continuous_processCoordinate 0 j))

theorem plantNoise_add_adjacent (t : ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (i : Fin 3) :
    plantNoise hW hT t a b i + plantNoise hW hT t b c i = plantNoise hW hT t a c i := by
  rw [plantNoise,plantNoise,plantNoise,← map_add,windowKernel_add_adjacent hT hab hbc]

theorem plantNoise_change_frame (s t a b : ℝ) (i : Fin 3) :
    initialLinear (witnessTransition s t) (plantNoise hW hT t a b) i =
      plantNoise hW hT s a b i := by
  have hc (j : Fin 3) : Continuous (fun r => witnessTransition s t i j *
      processCoordinate t r j) := by fun_prop
  have he (r : ℝ) : processCoordinate s r i =
      ∑ j, witnessTransition s t i j * processCoordinate t r j := by
    simp only [processCoordinate,← Matrix.mul_apply,← Matrix.mul_assoc,witnessTransition_comp]
  unfold initialLinear plantNoise
  simp only [← map_smul,← map_sum]
  apply congrArg (wienerIntegral hW hT)
  have hs : (fun r => processCoordinate s r i) =
      (fun r => ∑ j, witnessTransition s t i j * processCoordinate t r j) := funext he
  have hC : Continuous (fun r => ∑ j, witnessTransition s t i j * processCoordinate t r j) :=
    continuous_finsetSum _ (fun j _ => hc j)
  calc
    _ = ∑ j, windowKernel hT _ (hc j) a b := by
      exact Finset.sum_congr rfl (fun j _ =>
        (windowKernel_coe_smul hT a b _ _ (continuous_processCoordinate t j)).symm)
    _ = windowKernel hT _ hC a b :=
      (windowKernel_finset_sum hT a b Finset.univ _ hc hC).symm
    _ = _ := by
      apply Lp.ext
      filter_upwards [windowKernel_coeFn hT _ hC a b,
        windowKernel_coeFn hT _ (continuous_processCoordinate s i) a b] with x hx hy
      rw [hx,hy,hs]

theorem plantState_transport {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin 3) :
    plantState hW hT X s i =
      initialLinear (witnessTransition s t) (plantState hW hT X t) i -
        plantNoise hW hT s s t i := by
  unfold plantState
  rw [initialLinear_comp,witnessTransition_comp]
  have he (j : Fin 3) : X j + plantNoise hW hT 0 0 t j =
      (X j + plantNoise hW hT 0 0 s j) + plantNoise hW hT 0 s t j := by
    rw [add_assoc,plantNoise_add_adjacent hW hT 0 hs hst]
  simp_rw [he,initialLinear_add,plantNoise_change_frame,add_sub_cancel_right]

noncomputable def observationDrift (s : ℝ) : Lp ℝ 2 P :=
  ∑ j, observation 0 j • plantState hW hT X s j

theorem continuousOn_observationDrift : ContinuousOn (observationDrift hW hT X) (Icc 0 T) := by
  unfold observationDrift
  exact continuousOn_finsetSum _ (fun j _ =>
    (continuousOn_const (c := observation 0 j)).smul (continuousOn_plantState hW hT X j))

noncomputable def observedPath (s : ℝ) : Lp ℝ 2 P :=
  (∫ u in 0..s, observationDrift hW hT X u) +
    wienerIntegral hN hT (windowKernel hT (fun _ => 1) continuous_const 0 s)

theorem observedPath_is_source (s : Horizon T) :
    observedPath hW hN hT X s.val =
      (∫ u in 0..s.val, observationDrift hW hT X u) +
        brownianLp hN (brownianTime s) := by
  rw [observedPath,windowKernel_const_clock hT s,wienerIntegral_pulse]

end LowRankFiltering
