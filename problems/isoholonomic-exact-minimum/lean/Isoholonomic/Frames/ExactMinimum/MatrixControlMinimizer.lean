import Isoholonomic.Frames.ExactMinimum.MatrixControlFlow
import Isoholonomic.Frames.ExactMinimum.UnitIntervalMinimizer

/-! Attainment of the minimum energy for a prescribed first-column endpoint. -/

noncomputable section

namespace Isoholonomic.MatrixControlMinimizer

open Matrix Set MeasureTheory Filter
open Isoholonomic.ControlModel Isoholonomic.MatrixControlFlow
open Isoholonomic.VolterraOperator Isoholonomic.VolterraSolution Isoholonomic.VolterraControlPath
open IsoholonomicDirectMinimizer
open scoped Matrix.Norms.Frobenius unitInterval Interval

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

/-- Terminal matrices whose first columns realize the prescribed gate. -/
def gateEndpoint (Γ : Matrix κ κ ℂ) : Set (Ambient κ ν) :=
  {M | M.toBlocks₁₁ = Γ ∧ M.toBlocks₂₁ = 0}

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
theorem isClosed_gateEndpoint (Γ : Matrix κ κ ℂ) :
    IsClosed (gateEndpoint (ν := ν) Γ) := by
  have h₁ : Continuous (toBlocks₁₁ : Ambient κ ν → Matrix κ κ ℂ) :=
    continuous_matrix fun i j => continuous_apply_apply (Sum.inl i) (Sum.inl j)
  have h₂ : Continuous (toBlocks₂₁ : Ambient κ ν → Matrix ν κ ℂ) :=
    continuous_matrix fun i j => continuous_apply_apply (Sum.inr i) (Sum.inl j)
  exact (isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)

/-- At a unitary endpoint the fixed first columns also force the upper mixed block to vanish. -/
theorem upper_mixed_eq_zero_of_gateEndpoint {Γ : Matrix κ κ ℂ} {M : Ambient κ ν}
    (hM : M ∈ unitary (Ambient κ ν)) (hgate : M ∈ gateEndpoint Γ) :
    M.toBlocks₁₂ = 0 := by
  obtain ⟨h₁₁, h₂₁⟩ := hgate
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hsplit : M = fromBlocks Γ B 0 D := by
    rw [← h₁₁, ← h₂₁]
    exact (fromBlocks_toBlocks M).symm
  have hGram : Mᴴ * M = 1 := (Unitary.mem_iff.mp hM).1
  rw [hsplit, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at hGram
  obtain ⟨hΓ, hB, _, _⟩ := fromBlocks_inj.mp hGram
  simp only [conjTranspose_zero, Matrix.zero_mul, add_zero] at hΓ hB
  change B = 0
  calc
    B = (Γ * Γᴴ) * B := by rw [mul_eq_one_comm.mp hΓ, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, hB, Matrix.mul_zero]

/-- The unitary range is compact in the finite-dimensional ambient matrix space. -/
theorem isCompact_unitary : IsCompact (unitary (Ambient κ ν) : Set (Ambient κ ν)) := by
  have hset : (unitary (Ambient κ ν) : Set (Ambient κ ν)) =
      {M | Mᴴ * M = 1} := by
    ext M
    change M ∈ unitary (Ambient κ ν) ↔ Mᴴ * M = 1
    exact Unitary.mem_iff.trans ⟨And.left, fun h => ⟨h, mul_eq_one_comm.mp h⟩⟩
  have hclosed : IsClosed (unitary (Ambient κ ν) : Set (Ambient κ ν)) := by
    rw [hset]
    exact isClosed_eq (continuous_id.matrix_conjTranspose.mul continuous_id) continuous_const
  let r := Real.sqrt (Fintype.card (κ ⊕ ν))
  apply (isCompact_closedBall (0 : Ambient κ ν) r).of_isClosed_subset hclosed
  intro M hM
  rw [Metric.mem_closedBall, dist_zero_right]
  have hGram : Mᴴ * M = 1 := (Unitary.mem_iff.mp hM).1
  have hnorm : ‖M‖ = Real.sqrt ((Mᴴ * M).trace.re) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Isoholonomic.BlockEnergy.trace_gram_re]
    unfold Isoholonomic.BlockEnergy.hilbertSchmidtSq
    rw [Finset.sum_comm]
    simp_rw [Real.rpow_two]
  rw [hnorm, hGram, Matrix.trace_one, Complex.natCast_re]

omit [DecidableEq κ] [DecidableEq ν] in
/-- The bilinear body evolution in the coordinates used by the direct method. -/
def bodyEvolution : Ambient κ ν →L[ℝ] Coupling κ ν →L[ℝ] Ambient κ ν :=
  ((ContinuousLinearMap.mul ℝ (Ambient κ ν)).precompR (Eₗ := Coupling κ ν)).flip bodyCLM

@[simp] theorem bodyEvolution_apply (Q : Ambient κ ν) (x : Coupling κ ν) :
    bodyEvolution Q x = Q * body x := rfl

local notation "BodyCurve" => @ContinuousMap I (Ambient κ ν) inferInstance
  (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace
    (self := MetricSpace.toPseudoMetricSpace (self := NormedAddCommGroup.toMetricSpace))))

/-- The subtype integral and the ambient Volterra integral agree. -/
theorem integral_body_eq_volterra (Q : BodyCurve) (u : Control κ ν) (t : I) :
    (∫ z in Iic t, bodyEvolution (Q z) (u z)) = volterra (ambientControl u) Q t := by
  let f : ℝ → Ambient κ ν := fun s => VolterraOperator.extend Q s * ambientControl u s
  have h₁ : (∫ z in Iic t, bodyEvolution (Q z) (u z)) = ∫ z in Iic t, f (z : ℝ) := by
    have h := unitIntervalCoupling_ae_on_interval (bodyCLM (κ := κ) (ν := ν)) u
    apply integral_congr_ae
    filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    have hext : VolterraOperator.extend Q (z : ℝ) = Q z := by
      rw [VolterraOperator.extend, projIcc_of_mem _ z.property]
    change ambientControl u (z : ℝ) = body (u z) at hz
    simp only [bodyEvolution_apply, f, hext, hz]
  let s := Icc (0 : ℝ) (t : ℝ)
  have hpre : ((↑) : I → ℝ) ⁻¹' s = Iic t := by
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨z.property.1, hz⟩⟩
  have hsub : s ⊆ (I : Set ℝ) := fun _ hz => ⟨hz.1, hz.2.trans t.property.2⟩
  have h₂ := unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe f s
  rw [hpre, Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub] at h₂
  rw [h₁, h₂, volterra_apply, intervalIntegral.integral_of_le t.property.1]
  exact integral_Icc_eq_integral_Ioc

/-- The integral evolution in the direct method is the unique Volterra trajectory. -/
theorem integralCurve_iff_solution {Q₀ : Ambient κ ν} {Q : BodyCurve} (u : Control κ ν)
    (h₀ : Q 0 = Q₀) :
    IsIntegralCurve bodyEvolution Iic (0 : I) Q u ↔ Q = solution (ambientControl u) Q₀ := by
  constructor
  · intro hQ
    apply eq_resolvent_of_eq_add_volterra
    apply ContinuousMap.ext
    intro t
    simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply] using
      (hQ t).trans (congrArg₂ (· + ·) h₀ (integral_body_eq_volterra Q u t))
  · intro hQ t
    have hsol : Q t = Q₀ + volterra (ambientControl u) Q t := by
      rw [hQ]
      have h := congrArg (fun R : BodyCurve => R t)
        (solution_eq_add_volterra (ambientControl u) Q₀)
      simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply] using h
    exact hsol.trans (congrArg₂ (· + ·) h₀.symm (integral_body_eq_volterra Q u t).symm)

/-- If a gate has one admissible control, its concrete endpoint class has a global
minimum of the squared Hilbert-space control norm. -/
theorem exists_matrix_endpoint_energy_minimizer (Γ : Matrix κ κ ℂ)
    (hne : ∃ u : Control κ ν, matrixEndpoint 1 u ∈ gateEndpoint Γ) :
    ∃ u : Control κ ν, matrixEndpoint 1 u ∈ gateEndpoint Γ ∧
      ∀ v : Control κ ν, matrixEndpoint 1 v ∈ gateEndpoint Γ → ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let S : Set (Ambient κ ν) := unitary (Ambient κ ν)
  let A₀ : Set (Ambient κ ν) := {1}
  let A₁ := gateEndpoint (ν := ν) Γ
  have hc (u : Control κ ν) (hu : matrixEndpoint 1 u ∈ A₁) :
      solution (ambientControl u) 1 ∈ endpointConstraints S A₀ A₁ ∧
      IsIntegralCurve bodyEvolution Iic (0 : I) (solution (ambientControl u) 1) u := by
    have h₀ : solution (ambientControl u) 1 (0 : I) = 1 := solution_initial _ _ _ rfl
    constructor
    · refine ⟨?_, by simpa [A₀] using h₀, hu⟩
      intro t
      change solution (ambientControl u) 1 t ∈ unitary (Ambient κ ν)
      rw [← extendedSolution_eq (ambientControl u) 1 t]
      have h := solution_right_unitary (ambientControl u) (1 : Ambient κ ν)
        (ambientControl_skew u) (by simp) (t : ℝ)
        (by simpa only [uIcc_of_le zero_le_one] using t.property)
      exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩
    · exact (integralCurve_iff_solution u h₀).mpr rfl
  have hNonempty : ∃ Q ∈ endpointConstraints S A₀ A₁, ∃ u : Control κ ν,
      IsIntegralCurve bodyEvolution Iic (0 : I) Q u := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨_, (hc u hu).1, u, (hc u hu).2⟩
  obtain ⟨Q, hQ, u, hu, hmin⟩ := exists_unitInterval_energy_minimizer
    (E := Coupling κ ν) (F := Ambient κ ν) bodyEvolution S A₀ A₁
    isCompact_unitary isClosed_singleton (isClosed_gateEndpoint Γ) hNonempty
  have hQ₀ : Q 0 = 1 := hQ.2.1
  have hEq := (integralCurve_iff_solution u hQ₀).mp hu
  have hgate := hQ.2.2
  rw [hEq] at hgate
  refine ⟨u, hgate, ?_⟩
  intro v hv
  exact hmin (solution (ambientControl v) 1) v (hc v hv).1 (hc v hv).2

#print axioms isClosed_gateEndpoint
#print axioms upper_mixed_eq_zero_of_gateEndpoint
#print axioms isCompact_unitary
#print axioms integral_body_eq_volterra
#print axioms integralCurve_iff_solution
#print axioms exists_matrix_endpoint_energy_minimizer

end Isoholonomic.MatrixControlMinimizer
