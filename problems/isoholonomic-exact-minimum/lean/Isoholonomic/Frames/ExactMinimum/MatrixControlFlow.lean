import Isoholonomic.Frames.ExactMinimum.ControlModel
import Isoholonomic.Frames.ExactMinimum.TerminalTangent
import Isoholonomic.Frames.ExactMinimum.UnitIntervalCoupling
import Isoholonomic.Frames.ExactMinimum.VolterraControlPath

/-! The concrete endpoint map for horizontal matrix controls. -/

namespace Isoholonomic.MatrixControlFlow

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Frobenius ENNReal unitInterval
open Isoholonomic.ControlModel Isoholonomic.TerminalTangent
open Isoholonomic.VolterraControlPath
open IsoholonomicDirectMinimizer

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

abbrev Ambient (κ ν : Type*) := Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ
noncomputable abbrev Control (κ ν : Type*) [Fintype κ] [Fintype ν] :=
  Lp (Coupling κ ν) 2 (volume : Measure I)

noncomputable def ambientControl : Control κ ν →L[ℝ] Lp (Ambient κ ν) 1 (volume : Measure ℝ) :=
  unitIntervalCoupling bodyCLM

omit [DecidableEq κ] [DecidableEq ν] in
theorem ambientControl_skew (u : Control κ ν) :
    ∀ᵐ t : ℝ, t ∈ Set.uIcc 0 1 → star (ambientControl u t) = -ambientControl u t := by
  filter_upwards [unitIntervalCoupling_ae (bodyCLM (κ := κ) (ν := ν)) u] with t ht hI
  have hmem : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hI
  rw [show ambientControl u t = bodyCLM _ from ht.trans (Set.indicator_of_mem hmem _)]
  exact body_skew _

/-- The unitary endpoint of the ambient trajectory. -/
noncomputable def matrixEndpoint (Q₀ : Ambient κ ν) (u : Control κ ν) : Ambient κ ν :=
  endpoint (ambientControl u) Q₀

theorem matrixEndpoint_unitary (Q₀ : Ambient κ ν)
    (hQ₀ : Q₀ ∈ unitary (Ambient κ ν)) (u : Control κ ν) :
    matrixEndpoint Q₀ u ∈ unitary (Ambient κ ν) := by
  have hr := solution_right_unitary (ambientControl u) Q₀ (ambientControl_skew u)
    (Unitary.mem_iff.mp hQ₀).2 1 Set.right_mem_uIcc
  rw [extendedSolution_terminal] at hr
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp hr, hr⟩

/-- The coordinate constraint after translation by the fixed endpoint. -/
noncomputable def terminalMap (Q₀ Qref : Ambient κ ν) (u : Control κ ν) :
    space (κ := κ) (ν := ν) :=
  coordinate (Qrefᴴ * matrixEndpoint Q₀ u)

/-- The derivative of the coordinate constraint in the actual Hilbert control space. -/
noncomputable def terminalDerivative (Q₀ Qref : Ambient κ ν) (u : Control κ ν) :
    Control κ ν →L[ℝ] space (κ := κ) (ν := ν) :=
  coordinate.comp ((ContinuousLinearMap.mul ℝ (Ambient κ ν) Qrefᴴ).comp
    ((endpointDerivative (ambientControl u) Q₀).comp ambientControl))

theorem hasStrictFDerivAt_terminalMap (Q₀ Qref : Ambient κ ν) (u : Control κ ν) :
    HasStrictFDerivAt (terminalMap Q₀ Qref) (terminalDerivative Q₀ Qref u) u := by
  exact coordinate.hasStrictFDerivAt.comp u
    ((ContinuousLinearMap.mul ℝ (Ambient κ ν) Qrefᴴ).hasStrictFDerivAt.comp u
      ((hasStrictFDerivAt_endpoint (ambientControl u) Q₀).comp u ambientControl.hasStrictFDerivAt))

end Isoholonomic.MatrixControlFlow

#print axioms Isoholonomic.MatrixControlFlow.matrixEndpoint_unitary
#print axioms Isoholonomic.MatrixControlFlow.hasStrictFDerivAt_terminalMap
