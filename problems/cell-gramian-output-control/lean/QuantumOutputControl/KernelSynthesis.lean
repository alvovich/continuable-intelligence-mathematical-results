import QuantumOutputControl.ContinuousRemainder
import QuantumOutputControl.ContinuousLift
import Mathlib.Topology.Order.ProjIcc

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {j m n : Type*} [Fintype j] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The exact continuous kernel on the propagation interval with a constant exterior extension. -/
def terminalReadoutKernel {T : ℝ} (hT : 0 ≤ T) {A : ℝ → Matrix n n ℂ}
    (U : FundamentalSolution A 0 T) (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ)
    (B : j → Matrix n n ℂ) (k : j) (t : ℝ) : EuclideanSpace ℝ m :=
  toLp 2 (fun l ↦ terminalKernel U ψ O B l k (projIcc 0 T hT t))

omit [Fintype j] [Fintype m] [DecidableEq m] in
theorem continuous_terminalReadoutKernel {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ) (B : j → Matrix n n ℂ) (k : j) :
    Continuous (terminalReadoutKernel hT U ψ O B k) := by
  apply (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp
  apply continuous_pi
  intro l
  have h := terminalKernel_continuousOn U ψ O B l k
  rw [uIcc_of_le hT] at h
  exact h.domRestrict.comp continuous_projIcc

private def evaluationCLM (l : m) : EuclideanSpace ℝ m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ x l
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

set_option maxHeartbeats 500000 in
-- The linear readout combines nested finite matrix and Euclidean products.
omit [DecidableEq m] in
/-- Synthesis with the actual unrestricted kernel is exactly the first-order output. -/
theorem unrestrictedFirstOrder_eq_synthesis {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T) (ψ : EuclideanSpace ℂ n)
    (O : m → Matrix n n ℂ) (B : j → Matrix n n ℂ) (v : ℝ → EuclideanSpace ℝ j)
    (hv : Continuous v) :
    unrestrictedFirstOrder U ψ O B v =
      ∑ k, ∫ t in 0..T, (v t k) • terminalReadoutKernel hT U ψ O B k t := by
  apply (WithLp.equiv 2 (m → ℝ)).injective
  funext l
  let L := firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T)
  let V := relativeCoefficient U (continuousControlHamiltonian B v)
  let K := terminalReadoutKernel hT U ψ O B
  let P := evaluationCLM l
  have hVi : IntervalIntegrable (fun t ↦ (-Complex.I) • V t) volume 0 T :=
    (relativeCoefficient_integrable U
      ((continuousControlHamiltonian_continuous B v hv).intervalIntegrable _ _)).smul (-Complex.I)
  change L (∫ t in 0..T, (-Complex.I) • V t) = P (∑ k, ∫ t in 0..T, v t k • K k t)
  rw [← L.intervalIntegral_comp_comm hVi, map_sum]
  have hKi (k : j) : IntervalIntegrable (fun t ↦ v t k • K k t) volume 0 T :=
    (((PiLp.continuous_apply 2 (fun _ : j ↦ ℝ) k).comp hv).smul
      (continuous_terminalReadoutKernel hT U ψ O B k)).intervalIntegrable _ _
  have hpoint (t : ℝ) (ht : t ∈ uIcc 0 T) :
      L ((-Complex.I) • V t) = ∑ k, P (v t k • K k t) := by
    change L ((-Complex.I) • (U.inv t * continuousControlHamiltonian B v t * U.sol t)) = _
    rw [continuousControlHamiltonian, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    let d : ℝ := v t k
    let X := U.inv t * B k * U.sol t
    have hShift : (-Complex.I) • (d • X) = d • ((-Complex.I) • X) := smul_comm _ _ _
    change L ((-Complex.I) • (d • X)) = P (d • K k t)
    have ht' : t ∈ Icc 0 T := by rwa [uIcc_of_le hT] at ht
    have heq : L ((-Complex.I) • X) = P (K k t) := by
      change L ((-Complex.I) • (U.inv t * B k * U.sol t)) =
        terminalKernel U ψ O B l k (projIcc 0 T hT t)
      rw [projIcc_of_mem hT ht']
      rfl
    exact (congrArg L hShift).trans ((map_smul L d _).trans
      ((congrArg (d • ·) heq).trans (map_smul P d _).symm))
  calc
    _ = ∫ t in 0..T, ∑ k, P (v t k • K k t) := intervalIntegral.integral_congr hpoint
    _ = ∑ k, ∫ t in 0..T, P (v t k • K k t) := intervalIntegral.integral_finsetSum
      (fun k _ ↦ by
        exact ((P.continuous.comp
          (((PiLp.continuous_apply 2 (fun _ : j ↦ ℝ) k).comp hv).smul
            (continuous_terminalReadoutKernel hT U ψ O B k)))).intervalIntegrable _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact P.intervalIntegral_comp_comm (hKi k)

end

end QuantumOutputControl
