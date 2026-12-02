import LowRankFiltering.HorizonFrame
import LowRankFiltering.GaussianInitial
import LowRankFiltering.LiteralGramians

/-! # The implemented stochastic witness has the claimed actual divergence -/

namespace LowRankFiltering

open Matrix Set ProbabilityTheory MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ProbabilityTheory NNReal Topology

noncomputable def implementedGain (t : ℝ) : Column := reducedGain (reducedSolution t)
noncomputable def implementedDrift (t : ℝ) : Mat3 := errorDrift (plant t) observation
  (implementedGain t)

@[fun_prop] theorem continuous_implementedGain : Continuous implementedGain := by
  let z (t : ℝ) := Real.exp (-2 * Real.sqrt 2 * t)
  have hz : Continuous z := by unfold z; fun_prop
  have hden (t : ℝ) : 1 + z t ≠ 0 := ne_of_gt (by unfold z; positivity)
  have hquot : Continuous (fun t => (1 - z t) / (1 + z t)) :=
    (continuous_const.sub hz).div (continuous_const.add hz) hden
  change Continuous (fun t => (1 + Real.sqrt 2 * ((1 - z t) / (1 + z t))) • dominant)
  exact (continuous_const.add (continuous_const.mul hquot)).smul continuous_const

theorem continuous_implementedDrift : Continuous implementedDrift := by
  unfold implementedDrift errorDrift plant
  fun_prop

private theorem mode_variance_interval (V : ℝ → Mat3) (g : ℝ → ℝ) {T : ℝ}
    (hV : ∀ t ∈ Icc 0 T, EntryDerivative V
      (actualCovarianceRhs (plant t) (input * inputᵀ) observation (reducedGain (g t)) (V t)) t)
    (h₀ : V 0 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    5 * Real.exp (2*t) ≤ modeVariance V t := by
  let f (s : ℝ) := Real.exp (-2*s) * modeVariance V s
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt f
        (Real.exp (-2*s) * (2 * Real.cos (4*s) + Real.sin (4*s)) ^ 2) s := by
    have hg := (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).mul
      (mode_variance_derivative V s (g s) (hV s hs))
    apply hg.congr_deriv
    change Real.exp (-2*s) * (-2 * 1) * modeVariance V s +
      Real.exp (-2*s) * (2 * modeVariance V s + (2 * Real.cos (4*s) + Real.sin (4*s))^2) = _
    ring
  have hf : ContinuousOn f (Icc 0 T) :=
    fun s hs => (hD s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hf
    · intro s hs
      exact (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hD s (interior_subset hs)).deriv]
      positivity
  have hf0 : f 0 = 5 := by simp [f,mode_variance_at_zero V h₀]
  have h1 : 5 ≤ f t := hf0 ▸ hmono ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  calc
    _ ≤ f t * Real.exp (2*t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by
      dsimp only [f]
      rw [mul_right_comm, ← Real.exp_add, show -2*t + 2*t = 0 by ring, Real.exp_zero, one_mul]

private theorem modeVariance_norm_bound (V : ℝ → Mat3) (t : ℝ) :
    modeVariance V t ≤ 5 * ‖V t‖ := by
  let u := rotation t * unstableMode
  have hgram : uᵀ * u = unstableModeᵀ * unstableMode := by
    simp only [u, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation t)ᵀ,
      rotation_transpose_mul, Matrix.one_mul]
  have ha : uᴴ = uᵀ := by ext; rfl
  have hu : ‖u‖ * ‖u‖ = 5 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,ha,hgram]
    have he : unstableModeᵀ * unstableMode = Matrix.diagonal (fun _ : Fin 1 => (5 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simpa using unstable_mode_initial_variance
    rw [he, Matrix.l2_opNorm_diagonal, pi_norm_const]
    norm_num
  have h := (Matrix.l2_opNorm_mul (uᵀ * V t) u).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul uᵀ (V t)) (norm_nonneg _))
  have hrect : ‖uᵀ‖ = ‖u‖ := by rw [← ha, Matrix.l2_opNorm_conjTranspose]
  rw [hrect, mul_right_comm, hu] at h
  refine le_trans ?_ h
  let Z := uᵀ * V t * u
  have he : Z = Matrix.diagonal (fun _ : Fin 1 => Z 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  change Z 0 0 ≤ ‖Z‖
  conv_rhs => rw [he]
  rw [Matrix.l2_opNorm_diagonal,pi_norm_const,Real.norm_eq_abs]
  exact le_abs_self _

set_option maxHeartbeats 1700000 in
-- Bind the actual Gaussian law and independent standard sources into the original covariance.
theorem stochastic_witness_actual_divergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W N : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (hN : IsPreBrownianReal N P)
    {X₀ : Ω → StateSpace} (hLaw : HasLaw X₀ (multivariateGaussian 0 (1 : Mat3)) P)
    (hXW : ∀ s, X₀ ⟂ᵢ[P] W s) (hXN : ∀ s, X₀ ⟂ᵢ[P] N s)
    (hWN : ∀ s t, W s ⟂ᵢ[P] N t) {T : ℝ} (hT : 0 ≤ T) :
    ∃ F : HorizonFrame implementedDrift T, ∃ V : ℝ → Mat3,
      (∀ t (ht : t ∈ Icc 0 T),
        V t = lpCovariance (stochasticErrorAt hW hN F.forward F.backward (fun _ => input)
          implementedGain (gaussianInitialLp hLaw) F.backwardContinuous continuous_const
          continuous_implementedGain ht.1)) ∧ V 0 = 1 ∧
      (∀ t ∈ Icc 0 T, EntryDerivative V (actualCovarianceRhs (plant t) (input * inputᵀ)
        observation (implementedGain t) (V t)) t) ∧
      ∀ t ∈ Icc 0 T, Real.exp (2*t) ≤ ‖V t‖ := by
  obtain ⟨F⟩ := exists_horizonFrame implementedDrift continuous_implementedDrift hT
  let Q (s : ℝ) := input * inputᵀ + implementedGain s * (implementedGain s)ᵀ
  let V := covarianceConvolution F.forward F.backward Q 1
  have hQ : Continuous Q := by unfold Q; fun_prop
  have h0 : V 0 = 1 :=
    covarianceConvolution_initial F.forward F.backward Q 1 F.forwardZero
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) :
      EntryDerivative V (actualCovarianceRhs (plant t) (input * inputᵀ)
        observation (implementedGain t) (V t)) t := by
    simpa only [V,implementedDrift,actualCovarianceRhs,Q,add_assoc] using
      covarianceConvolution_derivative F.forward F.backward implementedDrift Q 1
        F.backwardContinuous hQ t (F.derivative t ht) (F.inverse t ht)
  refine ⟨F,V,?_,h0,hE,?_⟩
  · intro t ht
    symm
    exact stochasticErrorAt_covariance hW hN F.forward F.backward (fun _ => input)
      implementedGain (gaussianInitialLp hLaw) 1 F.backwardContinuous continuous_const
      continuous_implementedGain (gaussianInitial_centered hLaw) (gaussianInitial_covariance hLaw)
      ht.1 (gaussianInitial_noise_orthogonal hLaw hW hXW ht.1)
      (gaussianInitial_noise_orthogonal hLaw hN hXN ht.1) (fun s r => hWN _ _)
  · intro t ht
    have h := mode_variance_interval V reducedSolution hE h0 ht
    exact le_of_mul_le_mul_left (h.trans (modeVariance_norm_bound V t)) (by norm_num)

end LowRankFiltering
