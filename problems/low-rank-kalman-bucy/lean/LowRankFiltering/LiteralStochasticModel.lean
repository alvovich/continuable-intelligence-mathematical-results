import LowRankFiltering.StochasticCovariance
import LowRankFiltering.CovarianceEvolution

/-! # Covariance binding for the actual linear Gaussian convolution on each horizon -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix intervalIntegral
open scoped InnerProductSpace ENNReal NNReal ProbabilityTheory Matrix.Norms.L2Operator Topology

private theorem continuous_kernel_memLp {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ)
    (hf : Continuous f) : MemLp f 2 (timeMeasure t) := by
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable ‖f r‖
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hr hs

noncomputable def boundedTimeKernel {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ)
    (hf : Continuous f) : Lp ℝ 2 (timeMeasure t) :=
  (continuous_kernel_memLp ht f hf).toLp f

noncomputable def propagatedNoise (U L : ℝ → Mat3) (G : ℝ → Column)
    (t s : ℝ) : Column := U t * L s * G s

private theorem propagatedNoise_continuous (U L : ℝ → Mat3) (G : ℝ → Column)
    (hL : Continuous L) (hG : Continuous G) (t : ℝ) (i : Fin 3) :
    Continuous (fun s => propagatedNoise U L G t s i 0) := by
  unfold propagatedNoise
  fun_prop

private noncomputable def noiseTimeKernel (U L : ℝ → Mat3) (G : ℝ → Column)
    (hL : Continuous L) (hG : Continuous G) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    Lp ℝ 2 (timeMeasure t) :=
  boundedTimeKernel ht (fun s => propagatedNoise U L G t s i 0)
    (propagatedNoise_continuous U L G hL hG t i)

private theorem noiseGram_eq (W : Mat3) (A : Column) (i j : Fin 3) :
    (W * (A * Aᵀ) * Wᵀ) i j = (W*A) i 0 * (W*A) j 0 := by
  have e : W * (A * Aᵀ) * Wᵀ = (W*A) * (W*A)ᵀ := by
    simp only [transpose_mul,Matrix.mul_assoc]
  rw [e,Matrix.mul_apply,Fin.sum_univ_one,Matrix.transpose_apply]

private theorem bochner_matrix_entry (f : ℝ → Mat3) {t : ℝ}
    (h : IntervalIntegrable f volume 0 t) (i j : Fin 3) :
    (∫ s in 0..t, f s) i j = ∫ s in 0..t, f s i j := by
  let m : Mat3 →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact (m.intervalIntegral_comp_comm h).symm

section OnProbabilitySpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B V : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hV : IsPreBrownianReal V P)

noncomputable def stochasticErrorAt (U L : ℝ → Mat3) (G K : ℝ → Column)
    (X₀ : Fin 3 → Lp ℝ 2 P) (hL : Continuous L) (hG : Continuous G) (hK : Continuous K)
    {t : ℝ} (ht : 0 ≤ t) : Fin 3 → Lp ℝ 2 P :=
  mildLinearError hB hV ht (U t) X₀ (noiseTimeKernel U L G hL hG ht)
    (noiseTimeKernel U L K hL hK ht)

set_option maxHeartbeats 1400000 in
-- Group the two checked time integrals into the original matrix Gram forcing.
theorem stochasticErrorAt_covariance (U L : ℝ → Mat3) (G K : ℝ → Column)
    (X₀ : Fin 3 → Lp ℝ 2 P) (V₀ : Mat3)
    (hL : Continuous L) (hG : Continuous G) (hK : Continuous K)
    (hCenter : ∀ i, ∫ x, X₀ i x ∂P = 0)
    (hXcov : ∀ i j, ⟪X₀ i, X₀ j⟫_ℝ = V₀ i j) {t : ℝ} (ht : 0 ≤ t)
    (hXB : ∀ i s, ⟪X₀ i, brownianLp hB (brownianTime (T := t) s)⟫_ℝ = 0)
    (hXV : ∀ i s, ⟪X₀ i, brownianLp hV (brownianTime (T := t) s)⟫_ℝ = 0)
    (hBV : ∀ s u : Horizon t, B (brownianTime s) ⟂ᵢ[P] V (brownianTime u)) :
    lpCovariance (stochasticErrorAt hB hV U L G K X₀ hL hG hK ht) =
      covarianceConvolution U L (fun s => G s * (G s)ᵀ + K s * (K s)ᵀ) V₀ t := by
  ext i j
  have hk (F : ℝ → Column) (hF : Continuous F) :
      (∫ r, noiseTimeKernel U L F hL hF ht i r *
        noiseTimeKernel U L F hL hF ht j r ∂timeMeasure t) =
        ∫ r in 0..t, propagatedNoise U L F t r i 0 * propagatedNoise U L F t r j 0 := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    apply MeasureTheory.integral_congr_ae
    have e₁ := MemLp.coeFn_toLp (continuous_kernel_memLp ht _
      (propagatedNoise_continuous U L F hL hF t i))
    have e₂ := MemLp.coeFn_toLp (continuous_kernel_memLp ht _
      (propagatedNoise_continuous U L F hL hF t j))
    filter_upwards [e₁,e₂] with r hr₁ hr₂
    exact congrArg₂ (· * ·) hr₁ hr₂
  change lpCovariance (mildLinearError hB hV ht (U t) X₀ (noiseTimeKernel U L G hL hG ht)
    (noiseTimeKernel U L K hL hK ht)) i j = _
  rw [mildLinearError_covariance hB hV ht (U t) X₀ V₀ hCenter hXcov hXB hXV hBV,
    hk G hG,hk K hK]
  unfold covarianceConvolution
  have hM : Continuous (fun s => (U t * L s) * (G s * (G s)ᵀ + K s * (K s)ᵀ) *
      (U t * L s)ᵀ) := by fun_prop
  simp only [Matrix.add_apply, bochner_matrix_entry _ (hM.intervalIntegrable 0 t)]
  let f (s : ℝ) := propagatedNoise U L G t s i 0 * propagatedNoise U L G t s j 0
  let g (s : ℝ) := propagatedNoise U L K t s i 0 * propagatedNoise U L K t s j 0
  have hf : IntervalIntegrable f volume 0 t :=
    ((propagatedNoise_continuous U L G hL hG t i).mul
      (propagatedNoise_continuous U L G hL hG t j)).intervalIntegrable 0 t
  have hg : IntervalIntegrable g volume 0 t :=
    ((propagatedNoise_continuous U L K hL hK t i).mul
      (propagatedNoise_continuous U L K hL hK t j)).intervalIntegrable 0 t
  change _ + (∫ r in 0..t, f r) + (∫ r in 0..t, g r) = _
  rw [add_assoc, ← intervalIntegral.integral_add hf hg]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,noiseGram_eq,propagatedNoise,f,g]

end OnProbabilitySpace

end LowRankFiltering
