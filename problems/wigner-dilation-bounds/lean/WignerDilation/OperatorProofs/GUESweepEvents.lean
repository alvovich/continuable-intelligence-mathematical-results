import WignerDilation.OperatorProofs.GUESweep

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

noncomputable section

/-- The two observable bounds in one sweep at a fixed original variance scale. -/
def gueSafeBoundary (N n : ℕ) (a b : ℝ) : Set (GUEBoundary n → ℝ) :=
  {g | |g (gueDiagonalIndex n)| ≤ a * Real.sqrt N ∧
    (∑ p : Fin n × Bool, g (gueEdgeIndex p) ^ 2) ≤ 2 * (N : ℝ) * b ^ 2}

/-- The exact observation map of one Householder sweep. -/
def gueSweepObservation (n : ℕ) (g : Fin (n + 2) × Fin (n + 2) → ℝ) :
    (GUEBoundary (n + 1) → ℝ) × (Fin (n + 1) × Fin (n + 1) → ℝ) :=
  let b : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
  (b, gueSweepTail b (gueTailCoordinates g))

private def gueSafeSweepStep (N : ℕ) (a b : ℝ) : (n : ℕ) →
    Set (Fin n × Fin n → ℝ) → Set (Fin (n + 1) × Fin (n + 1) → ℝ)
  | 0, _ => {g | |g (0, 0)| ≤ a * Real.sqrt N}
  | n + 1, tail => gueSweepObservation n ⁻¹' (gueSafeBoundary N (n + 1) a b ×ˢ tail)

/-- All observed bounds along successive Gaussian sweeps, with the original
dimension `N` retained as the variance scale. -/
def gueSafeSweep (N : ℕ) (a b : ℝ) : (n : ℕ) → Set (Fin n × Fin n → ℝ) :=
  Nat.rec (motive := fun n => Set (Fin n × Fin n → ℝ)) univ (gueSafeSweepStep N a b)

theorem measurableSet_gueSafeBoundary (N n : ℕ) (a b : ℝ) :
    MeasurableSet (gueSafeBoundary N n a b) := by
  have hX : Measurable (fun g : GUEBoundary n → ℝ ↦ |g (gueDiagonalIndex n)|) :=
    (measurable_pi_apply _).abs
  have hY : Measurable (fun g : GUEBoundary n → ℝ ↦
      ∑ p : Fin n × Bool, g (gueEdgeIndex p) ^ 2) := by fun_prop
  exact (measurableSet_le hX measurable_const).inter (measurableSet_le hY measurable_const)

theorem measurableSet_gueSafeSweep (N : ℕ) (a b : ℝ) :
    ∀ n : ℕ, MeasurableSet (gueSafeSweep N a b n)
  | 0 => MeasurableSet.univ
  | 1 => measurableSet_le (measurable_pi_apply (0, 0)).abs measurable_const
  | n + 2 => ((measurableSet_gueSafeBoundary N (n + 1) a b).prod
      (measurableSet_gueSafeSweep N a b (n + 1))).preimage
      (measurePreserving_gueSingleSweep n).measurable

/-- Failure in any of the next sweeps is bounded by the current boundary failure
and the trailing failure, with the latter measured in its exact independent law. -/
theorem measure_gueSafeSweep_compl_succ_le (N n : ℕ) (a b : ℝ) :
    standardGaussianCoordinates (Fin (n + 2) × Fin (n + 2)) (gueSafeSweep N a b (n + 2))ᶜ ≤
      standardGaussianCoordinates (GUEBoundary (n + 1)) (gueSafeBoundary N (n + 1) a b)ᶜ +
      standardGaussianCoordinates (Fin (n + 1) × Fin (n + 1)) (gueSafeSweep N a b (n + 1))ᶜ := by
  let P := standardGaussianCoordinates (GUEBoundary (n + 1))
  let Q := standardGaussianCoordinates (Fin (n + 1) × Fin (n + 1))
  let : IsProbabilityMeasure P := by unfold P standardGaussianCoordinates; infer_instance
  let : IsProbabilityMeasure Q := by unfold Q standardGaussianCoordinates; infer_instance
  let S := gueSafeBoundary N (n + 1) a b
  let T := gueSafeSweep N a b (n + 1)
  have hS : MeasurableSet S := measurableSet_gueSafeBoundary N (n + 1) a b
  have hT : MeasurableSet T := measurableSet_gueSafeSweep N a b (n + 1)
  change standardGaussianCoordinates (Fin (n + 2) × Fin (n + 2))
    (gueSweepObservation n ⁻¹' (S ×ˢ T))ᶜ ≤ P Sᶜ + Q Tᶜ
  have hmp : MeasurePreserving (gueSweepObservation n)
      (standardGaussianCoordinates (Fin (n + 2) × Fin (n + 2))) (P.prod Q) :=
    measurePreserving_gueSingleSweep n
  rw [← Set.preimage_compl, ← Measure.map_apply hmp.measurable (hS.prod hT).compl, hmp.map_eq,
    Set.compl_prod_eq_union]
  exact (measure_union_le _ _).trans_eq (by rw [Measure.prod_prod, Measure.prod_prod]; simp)

end

end WignerDilation.OperatorProofs
