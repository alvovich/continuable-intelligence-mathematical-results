import QuantumOutputControl.PhysicalEndpoint
import QuantumOutputControl.Reachability

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {ι j n m : Type*} [Fintype ι] [Fintype j] [Fintype n] [DecidableEq n] [Fintype m]

/-- The actual first-order kernel in the interaction picture. -/
def terminalKernel {T : ℝ} {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ) (B : j → Matrix n n ℂ)
    (l : m) (k : j) (t : ℝ) : ℝ :=
  firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T)
    ((-Complex.I) • relativeCoefficient U (fun _ ↦ B k) t)

omit [Fintype j] [Fintype m] in
theorem terminalKernel_continuousOn {T : ℝ} {A : ℝ → Matrix n n ℂ}
    (U : FundamentalSolution A 0 T) (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ)
    (B : j → Matrix n n ℂ) (l : m) (k : j) :
    ContinuousOn (terminalKernel U ψ O B l k) (uIcc 0 T) := by
  unfold terminalKernel relativeCoefficient
  have hb : ContinuousOn (fun t ↦ U.inv t * B k * U.sol t) (uIcc 0 T) :=
    (U.inv_absCont.continuousOn.mul_const (B k)).mul U.sol_absCont.continuousOn
  exact (firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T)).continuous.comp_continuousOn
    (hb.const_smul (-Complex.I))

/-- Cell averages in the exact physical derivative. -/
def terminalCellAverage {T : ℝ} {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (G : ControlGrid ι T) (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ)
    (B : j → Matrix n n ℂ) (l : m) (p : ι × j) : ℝ :=
  (∫ t in G.left p.1..G.right p.1, terminalKernel U ψ O B l p.2 t) / G.length p.1

omit [Fintype m] in
/-- The actual first-order integrated readout is the exact cell matrix applied to the
orthonormal control coordinates. -/
theorem first_order_integrated_eq_cellMatrix
    {T : ℝ} (hT : 0 ≤ T) {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (G : ControlGrid ι T) (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ)
    (B : j → Matrix n n ℂ) (x : EuclideanSpace ℝ (ι × j)) :
    toLp 2 (fun l ↦ firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T)
      (cellLinearIncrement U G B x)) =
    (toLp 2 ((cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B))
      *ᵥ x.ofLp) : EuclideanSpace ℝ m) := by
  apply (WithLp.equiv 2 (m → ℝ)).injective
  funext l
  let L := firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T)
  let V := relativeCoefficient U (cellHamiltonian G B x)
  let f (p : ι × j) (t : ℝ) := (x p / Real.sqrt (G.length p.1)) * terminalKernel U ψ O B l p.2 t
  have hV : IntervalIntegrable (fun t ↦ (-Complex.I) • V t) volume 0 T :=
    (relativeCoefficient_integrable U (cellHamiltonian_integrable G hT B x)).smul (-Complex.I)
  have hf (p : ι × j) : IntervalIntegrable ((G.cell p.1).indicator (f p)) volume 0 T := by
    have hk : IntervalIntegrable (f p) volume 0 T :=
      ((terminalKernel_continuousOn U ψ O B l p.2).const_mul _).intervalIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hk.1.indicator measurableSet_Ioc
  have hpoint (t : ℝ) :
      L ((-Complex.I) • V t) = ∑ p : ι × j, (G.cell p.1).indicator (f p) t := by
    change L ((-Complex.I) • (U.inv t * cellHamiltonian G B x t * U.sol t)) = _
    rw [cellHamiltonian, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : t ∈ G.cell p.1
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      change L ((-Complex.I) • (U.inv t * ((x p / Real.sqrt (G.length p.1)) • B p.2) * U.sol t)) = _
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, map_smul]
      rfl
    · rw [indicator_of_notMem hp, indicator_of_notMem hp,
        Matrix.mul_zero, Matrix.zero_mul, smul_zero, map_zero]
  change L (∫ t in 0..T, (-Complex.I) • V t) = _
  rw [← L.intervalIntegral_comp_comm hV]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun p _ ↦ hf p)]
  change (∑ p : ι × j, ∫ t in 0..T, (G.cell p.1).indicator (f p) t) =
    ∑ p : ι × j, Real.sqrt (G.length p.1) * terminalCellAverage U G ψ O B l p * x p
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_cell_indicator G hT]
  dsimp [f, terminalCellAverage]
  rw [intervalIntegral.integral_const_mul]
  have hp := G.length_pos p.1
  have hS := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  field_simp
  rw [he]
  ring

end

end QuantumOutputControl
