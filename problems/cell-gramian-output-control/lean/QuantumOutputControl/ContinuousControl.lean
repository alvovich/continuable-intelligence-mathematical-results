import QuantumOutputControl.EndpointDerivative
import QuantumOutputControl.Variance

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {j m n : Type*} [Fintype j] [Fintype m] [Fintype n] [DecidableEq n]

/-- The selected-channel Hamiltonian of an unrestricted continuous perturbation. -/
def continuousControlHamiltonian (B : j → Matrix n n ℂ)
    (v : ℝ → EuclideanSpace ℝ j) (t : ℝ) : Matrix n n ℂ :=
  ∑ k, (v t k) • B k

omit [Fintype n] [DecidableEq n] in
theorem continuousControlHamiltonian_continuous (B : j → Matrix n n ℂ)
    (v : ℝ → EuclideanSpace ℝ j) (hv : Continuous v) :
    Continuous (continuousControlHamiltonian B v) := by
  apply continuous_finsetSum
  intro k _
  exact (((PiLp.continuous_apply 2 (fun _ : j ↦ ℝ) k).comp hv).smul continuous_const)

omit [Fintype n] [DecidableEq n] in
theorem continuousControlHamiltonian_hermitian
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k) (v : ℝ → EuclideanSpace ℝ j) (t : ℝ) :
    (continuousControlHamiltonian B v t)ᴴ = continuousControlHamiltonian B v t := by
  simp only [continuousControlHamiltonian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, hB]

omit [Fintype n] [DecidableEq n] in
theorem continuousControlHamiltonian_sub (B : j → Matrix n n ℂ)
    (u v : ℝ → EuclideanSpace ℝ j) (t : ℝ) :
    continuousControlHamiltonian B (fun s ↦ u s - v s) t =
      continuousControlHamiltonian B u t - continuousControlHamiltonian B v t := by
  simp only [continuousControlHamiltonian, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Same sharp input-energy coefficient as in the fixed-cell theorem, for the unrestricted lift. -/
theorem continuousControl_mass_sq_bound {T : ℝ} (hT : 0 < T)
    (B : j → Matrix n n ℂ) (v : ℝ → EuclideanSpace ℝ j) (hv : Continuous v) :
    (∫ t in 0..T, ‖continuousControlHamiltonian B v t‖) ^ 2 ≤
      T * (∑ k, ‖B k‖ ^ 2) * (∫ t in 0..T, ‖v t‖ ^ 2) := by
  let f (t : ℝ) := ‖v t‖
  let S : ℝ := ∑ k, ‖B k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hf : Continuous f := hv.norm
  have hH : Continuous (continuousControlHamiltonian B v) :=
    continuousControlHamiltonian_continuous B v hv
  have hs (t : ℝ) : ‖continuousControlHamiltonian B v t‖ ≤ Real.sqrt S * f t := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k ↦ |v t k|) (fun k ↦ ‖B k‖)
    rw [show (∑ k, |v t k| ^ 2) = ‖v t‖ ^ 2 by
      simp only [EuclideanSpace.real_norm_sq_eq, sq_abs], Real.sqrt_sq (norm_nonneg _)] at hc
    simpa only [S, f, mul_comm] using hc
  have hi : (∫ t in 0..T, ‖continuousControlHamiltonian B v t‖) ≤
      Real.sqrt S * (∫ t in 0..T, f t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT.le (hH.norm.intervalIntegrable _ _)
      ((hf.const_mul _).intervalIntegrable _ _) fun t _ ↦ hs t
  have hg : 0 ≤ ∫ t in 0..T, ‖continuousControlHamiltonian B v t‖ :=
    intervalIntegral.integral_nonneg_of_forall hT.le fun _ ↦ norm_nonneg _
  have hAvg := cell_variance_identity f 0 T hT hf
  have hVar : 0 ≤ ∫ t in 0..T, (f t - cellAverage f 0 T) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT.le fun _ ↦ sq_nonneg _
  rw [← hAvg, sub_zero, cellAverage, sub_zero, div_pow] at hVar
  have hInt : (∫ t in 0..T, f t) ^ 2 ≤ T * (∫ t in 0..T, (f t) ^ 2) := by
    have he : T * ((∫ t in 0..T, f t) ^ 2 / T ^ 2) =
        (∫ t in 0..T, f t) ^ 2 / T := by field_simp
    rw [he] at hVar
    exact (div_le_iff₀ hT).mp (sub_nonneg.mp hVar) |>.trans_eq (mul_comm _ _)
  have hSq := pow_le_pow_left₀ hg hi 2
  rw [mul_pow, Real.sq_sqrt hS] at hSq
  exact hSq.trans ((mul_le_mul_of_nonneg_left hInt hS).trans_eq (by ring))

/-- Actual Schrödinger evolution driven by the unrestricted continuous lift. -/
def continuousControlEvolution {T : ℝ} (hT : 0 ≤ T)
    (B : j → Matrix n n ℂ) (A : ℝ → Matrix n n ℂ) (hA : IntervalIntegrable A volume 0 T)
    (v : ℝ → EuclideanSpace ℝ j) (hv : Continuous v) :
    FundamentalSolution (fun t ↦ A t + Complex.I • continuousControlHamiltonian B v t) 0 T :=
  Classical.choice (exists_fundamentalSolution hT (hA.add
    (((continuousControlHamiltonian_continuous B v hv).intervalIntegrable _ _).smul Complex.I)))

end

end QuantumOutputControl
