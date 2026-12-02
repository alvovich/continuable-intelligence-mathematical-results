import Isoholonomic.Frames.ExactMinimum.AmbientCompletion
import Isoholonomic.Frames.ExactMinimum.MatrixControlFlow

/-! The horizontal-loop energy and the energy of its concrete Hilbert-space control. -/

namespace Isoholonomic.AmbientCompletionL2

open Matrix Set MeasureTheory Filter
open Isoholonomic.AmbientCompletion Isoholonomic.ControlModel Isoholonomic.MatrixControlFlow
open Isoholonomic.VolterraControlPath IsoholonomicDirectMinimizer
open Isoholonomic.Frames.IsoholonomicBridge
open scoped Matrix.Norms.Frobenius unitInterval Interval ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P V : ℝ → Matrix ι ι ℂ} {F D : ℝ → Matrix ι κ ℂ}

omit [DecidableEq ι] in
/-- The concrete Volterra endpoint map has a control for every horizontal
loop, with the same endpoint blocks and exactly the loop's integrated energy. -/
theorem exists_control_of_horizontal_loop (hL : HorizontalLoop P V F D)
    (hcard : Fintype.card κ ≤ Fintype.card ι) :
    let ν := Fin (Fintype.card ι - Fintype.card κ)
    ∃ u : Control κ ν,
      ‖u‖ ^ 2 = (∫ t in 0..1, (1 / 2 : ℝ) * (V t * V t).trace.re) ∧
      (matrixEndpoint 1 u).toBlocks₁₁ = holonomy F ∧
      (matrixEndpoint 1 u).toBlocks₁₂ = 0 ∧ (matrixEndpoint 1 u).toBlocks₂₁ = 0 := by
  dsimp only
  let ν := Fin (Fintype.card ι - Fintype.card κ)
  obtain ⟨Q, x, hQ₀, hxc, _, hQ', hspeed, hend⟩ :=
    exists_horizontal_body_trajectory hL hcard
  let xI : I → Coupling κ ν := fun t => x (t : ℝ)
  have hxI : Continuous xI := hxc.domRestrict
  obtain ⟨M, hM⟩ := (isCompact_range hxI.norm).bddAbove
  have hLp : MemLp xI 2 (volume : Measure I) :=
    MemLp.of_bound hxI.aestronglyMeasurable M
      (Eventually.of_forall fun t => hM ⟨t, rfl⟩)
  let u := hLp.toLp xI
  let L := bodyCLM (κ := κ) (ν := ν)
  have hu : (fun t : I => ambientControl u (t : ℝ)) =ᵐ[(volume : Measure I)]
      fun t : I => body (xI t) := by
    have h₁ := unitIntervalCoupling_ae_on_interval L u
    have h₂ := MemLp.coeFn_toLp hLp
    filter_upwards [h₁, h₂] with t h₁t h₂t
    change ambientControl u (t : ℝ) = L (xI t)
    change ambientControl u (t : ℝ) = L (u t) at h₁t
    exact h₁t.trans (congrArg L h₂t)
  have hu' : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ambientControl u t = body (x t) := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    rw [← unitInterval.measurePreserving_coe.map_eq]
    exact unitInterval.measurableEmbedding_coe.ae_map_iff.mpr hu
  let R := extendedSolution (ambientControl u) 1
  have hR₀ : R 0 = 1 := extendedSolution_initial _ _
  obtain ⟨hAC, hD⟩ := solution_ac_ae (ambientControl u) 1
  have hRc : ContinuousOn (fun t => body (x t)) (Icc (0 : ℝ) 1) :=
    (bodyCLM (κ := κ) (ν := ν)).continuous.comp_continuousOn hxc
  have hR' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i j : κ ⊕ ν) :
      HasDerivWithinAt (fun s => R s i j) ((R t * body (x t)) i j) (Icc 0 1) t := by
    have h := NormalRegularity.hasDerivWithinAt_of_ae_control hAC hD hu' hRc t ht
    exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h i) j
  have hRuni (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      R t ∈ unitary (Ambient κ ν) := by
    have h := solution_right_unitary (ambientControl u) (1 : Ambient κ ν)
      (ambientControl_skew u) (by simp) t (by simpa only [uIcc_of_le zero_le_one] using ht)
    exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩
  have hEq : Q 1 = matrixEndpoint 1 u :=
    (eq_of_unitary_right_equation (fun t => body (x t)) Q R
      (fun t _ => body_skew (x t)) hQ' hR' hRuni (hQ₀.trans hR₀.symm) 1
      (right_mem_Icc.mpr zero_le_one)).trans (extendedSolution_terminal _ _)
  refine ⟨u, ?_, hEq ▸ hend⟩
  rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  calc
    (∫ t : I, ‖u t‖ ^ 2) = ∫ t : I, (1 / 2 : ℝ) * (V (t : ℝ) * V (t : ℝ)).trace.re := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hLp] with t ht
      change u t = xI t at ht
      rw [ht]
      exact hspeed (t : ℝ) t.property
    _ = ∫ t in 0..1, (1 / 2 : ℝ) * (V t * V t).trace.re := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact unitInterval.measurePreserving_coe.integral_comp
        unitInterval.measurableEmbedding_coe (fun t : ℝ => (1 / 2 : ℝ) * (V t * V t).trace.re)

#print axioms exists_control_of_horizontal_loop

end Isoholonomic.AmbientCompletionL2
