import LowRankFiltering.WienerCovariance
import LowRankFiltering.Covariance

/-! # Literal covariance of the linear Gaussian error convolution -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix
open scoped InnerProductSpace ENNReal NNReal ProbabilityTheory Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B V : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hV : IsPreBrownianReal V P)
variable {T : ℝ} (hT : 0 ≤ T)
variable {n : Type*} [Fintype n]

noncomputable def initialLinear (M : Matrix n n ℝ) (X : n → Lp ℝ 2 P) (i : n) : Lp ℝ 2 P :=
  ∑ j, M i j • X j

/-- The real linear Gaussian error is the initial drift term and the two actual Wiener integrals. -/
noncomputable def mildLinearError (M : Matrix n n ℝ) (X : n → Lp ℝ 2 P)
    (g k : n → Lp ℝ 2 (timeMeasure T)) (i : n) : Lp ℝ 2 P :=
  initialLinear M X i + wienerIntegral hB hT (g i) - wienerIntegral hV hT (k i)

noncomputable def lpCovariance (X : n → Lp ℝ 2 P) : Matrix n n ℝ :=
  fun i j => covariance (X i) (X j) P

theorem covariance_eq_inner_of_centered (X Y : Lp ℝ 2 P) (hX : ∫ x, X x ∂P = 0)
    (hY : ∫ x, Y x ∂P = 0) : covariance X Y P = ⟪X,Y⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp X) (Lp.memLp Y), L2.inner_def,hX,hY]
  simp only [Real.inner_apply, Pi.mul_apply, zero_mul, sub_zero]

omit [IsProbabilityMeasure P] in
private theorem initialLinear_covariance (M : Matrix n n ℝ) (X : n → Lp ℝ 2 P)
    (V₀ : Matrix n n ℝ) (hX : ∀ i j, ⟪X i, X j⟫_ℝ = V₀ i j) (i j : n) :
    ⟪initialLinear M X i,initialLinear M X j⟫_ℝ = (M * V₀ * Mᵀ) i j := by
  simp only [initialLinear,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    hX, Matrix.mul_apply,Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The observed standard noises and independent initial state give the covariance of the
literal stochastic convolution. No stochastic covariance evolution is assumed. -/
theorem mildLinearError_covariance
    (M : Matrix n n ℝ) (X : n → Lp ℝ 2 P) (V₀ : Matrix n n ℝ)
    (hXcenter : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hXcov : ∀ i j, ⟪X i, X j⟫_ℝ = V₀ i j)
    (hXB : ∀ i s, ⟪X i, brownianLp hB (brownianTime (T := T) s)⟫_ℝ = 0)
    (hXV : ∀ i s, ⟪X i, brownianLp hV (brownianTime (T := T) s)⟫_ℝ = 0)
    (hBV : ∀ s t : Horizon T, B (brownianTime s) ⟂ᵢ[P] V (brownianTime t))
    (g k : n → Lp ℝ 2 (timeMeasure T)) (i j : n) :
    lpCovariance (mildLinearError hB hV hT M X g k) i j = (M * V₀ * Mᵀ) i j +
      (∫ r, g i r * g j r ∂timeMeasure T) + (∫ r, k i r * k j r ∂timeMeasure T) := by
  let U := initialLinear M X
  let G (i : n) := wienerIntegral hB hT (g i)
  let K (i : n) := wienerIntegral hV hT (k i)
  have hUB (a b : n) : ⟪U a,G b⟫_ℝ = 0 := by
    simp only [U, G, initialLinear, sum_inner, real_inner_smul_left]
    apply Finset.sum_eq_zero
    intro l _
    rw [wienerIntegral_orthogonal_of_pulses hB hT (X l) (hXB l),mul_zero]
  have hUV (a b : n) : ⟪U a,K b⟫_ℝ = 0 := by
    simp only [U, K, initialLinear, sum_inner, real_inner_smul_left]
    apply Finset.sum_eq_zero
    intro l _
    rw [wienerIntegral_orthogonal_of_pulses hV hT (X l) (hXV l),mul_zero]
  have hBV' (a b : n) : ⟪G a,K b⟫_ℝ = 0 :=
    wienerIntegral_independent_noises hB hT hV hBV (g a) (k b)
  have hBU (a b : n) : ⟪G a,U b⟫_ℝ = 0 := by rw [real_inner_comm,hUB]
  have hVU (a b : n) : ⟪K a,U b⟫_ℝ = 0 := by rw [real_inner_comm,hUV]
  have hVB (a b : n) : ⟪K a,G b⟫_ℝ = 0 := by rw [real_inner_comm,hBV']
  let E : n → Lp ℝ 2 P := fun i => U i + G i - K i
  have hU (a : n) : ∫ ω, U a ω ∂P = 0 := by
    change ∫ ω, (∑ l, M a l • X l) ω ∂P = 0
    have hrow : ∀ᵐ ω ∂P, (∑ l, M a l • X l) ω = ∑ l, M a l * X l ω := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun l => M a l • X l),
        ae_all_iff.mpr (fun l => Lp.coeFn_smul (M a l) (X l))] with ω hsum h
      rw [hsum,Finset.sum_apply]
      exact Finset.sum_congr rfl (fun l _ => h l)
    rw [integral_congr_ae hrow, integral_finsetSum]
    · simp [integral_const_mul, hXcenter]
    · intro l _
      exact ((Lp.memLp (X l)).integrable (by norm_num)).const_mul _
  have hE (a : n) : ∫ ω, E a ω ∂P = 0 := by
    have hAE : E a =ᵐ[P] fun ω => U a ω + G a ω - K a ω := by
      exact (Lp.coeFn_sub (U a + G a) (K a)).trans
        ((Lp.coeFn_add (U a) (G a)).mono fun x hx => by simp only [Pi.add_apply,Pi.sub_apply,hx])
    rw [integral_congr_ae hAE, integral_sub, integral_add,
      hU, show (∫ x, G a x ∂P) = 0 from wienerIntegral_centered hB hT _,
      show (∫ x, K a x ∂P) = 0 from wienerIntegral_centered hV hT _]
    · norm_num
    · exact (Lp.memLp (U a)).integrable (by norm_num)
    · exact (Lp.memLp (G a)).integrable (by norm_num)
    · exact ((Lp.memLp (U a)).integrable (by norm_num)).add
        ((Lp.memLp (G a)).integrable (by norm_num))
    · exact (Lp.memLp (K a)).integrable (by norm_num)
  change covariance (E i) (E j) P = _
  rw [covariance_eq_inner_of_centered (E i) (E j) (hE i) (hE j)]
  change ⟪U i + G i - K i,U j + G j - K j⟫_ℝ = _
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,hUB,hUV,hBU,hVU,hBV',
    hVB,sub_zero,add_zero,zero_add,zero_sub,sub_neg_eq_add]
  rw [initialLinear_covariance _ _ _ hXcov]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (wienerIntegral_isometry hB hT _ _))
    (wienerIntegral_isometry hV hT _ _)

end LowRankFiltering
