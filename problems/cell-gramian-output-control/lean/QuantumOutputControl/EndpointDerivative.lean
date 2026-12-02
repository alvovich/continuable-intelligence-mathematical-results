import QuantumOutputControl.FixedCellReachability
import Mathlib.Analysis.Asymptotics.Lemmas

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval _root_.Topology

noncomputable section

variable {ι j m n : Type*} [Fintype ι] [Fintype j]
  [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype j] [Fintype m] in
/-- The commutator expression of the exact physical endpoint kernel. -/
theorem terminalKernel_eq_commutator {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (hA : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t)
    (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    (l : m) (k : j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let V := (U.sol t)ᴴ * B k * U.sol t
    let D := (U.sol T)ᴴ * O l * U.sol T
    terminalKernel U ψ O B l k t =
      stateExpectation ψ (Complex.I • (V * D - D * V)) := by
  let V := (U.sol t)ᴴ * B k * U.sol t
  have hV : Vᴴ = V := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB,
      Matrix.mul_assoc]
  unfold terminalKernel relativeCoefficient
  rw [fundamental_inverse_eq_conjTranspose hT U hA ht, firstOrderReadout_apply]
  change stateExpectation ψ (((-Complex.I) • V)ᴴ * _ + _ * ((-Complex.I) • V)) = _
  rw [Matrix.conjTranspose_smul, hV, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, neg_smul, sub_eq_add_neg]

/-- The orthonormal-coordinate dynamical derivative. -/
def cellDerivativeCLM (K : Matrix m (ι × j) ℝ) :
    EuclideanSpace ℝ (ι × j) →L[ℝ] EuclideanSpace ℝ m :=
  by
    classical
    exact (Matrix.toEuclideanLin K).toContinuousLinearMap

theorem cellDerivativeCLM_apply (K : Matrix m (ι × j) ℝ)
    (x : EuclideanSpace ℝ (ι × j)) :
    cellDerivativeCLM K x = toLp 2 (K.mulVec (ofLp x)) :=
  by
    classical
    exact Matrix.toLpLin_toLp 2 2 K (ofLp x)

/-- The physical finite-cell endpoint is Fréchet-differentiable at the nominal input with
the exact cell-average derivative, derived from the physical quadratic estimate. -/
theorem physical_endpoint_hasFDerivAt
    {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t)
    (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ) :
    HasFDerivAt
      (fun x ↦ actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T))
      (cellDerivativeCLM (cellMatrix (fun p ↦ G.length p.1)
        (terminalCellAverage U G ψ O B))) 0 := by
  let F (x : EuclideanSpace ℝ (ι × j)) :=
    actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T)
  let J := cellDerivativeCLM (cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B))
  let C := cellRemainderConstant T O B
  have hb (x : EuclideanSpace ℝ (ι × j)) : ‖F x - J x‖ ≤ C * ‖x‖ ^ 2 := by
    change ‖F x - cellDerivativeCLM _ x‖ ≤ _
    rw [cellDerivativeCLM_apply, ← first_order_integrated_eq_cellMatrix hT U G ψ O B x]
    exact physical_endpoint_quadratic hT G B hB hA hAskew U ψ hψ O x
  have h0 : F 0 = 0 := by
    have h := hb 0
    simp only [map_zero, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hO : (fun x ↦ F x - J x) =O[𝓝 0] (fun x ↦ ‖x‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg ‖x‖)] using hb x)
  have ho := hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  change HasFDerivAt F J 0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, h0, sub_zero] using ho

end

end QuantumOutputControl
