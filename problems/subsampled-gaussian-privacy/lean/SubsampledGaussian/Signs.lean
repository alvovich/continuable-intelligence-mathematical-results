import SubsampledGaussian.Call
import SubsampledGaussian.Crossing
import SubsampledGaussian.Density

/-!
# Signs of the difference of the distribution functions

The tail of the product likelihood ratio against the tail of `exp (a Z - a²/2)`: the data of the
crossing lemma, with the interval property from Ehrhard concavity.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace SubsampledGaussian

open EhrhardInterface (EhrhardConcave LemmaE)

/-! ### The log-likelihood of one coordinate -/

/-- `log (1 - γ + γ exp (b z - b²/2))`. -/
noncomputable def ell (γ b z : ℝ) : ℝ := Real.log (mix γ b z)

theorem hasDerivAt_lik (b z : ℝ) : HasDerivAt (lik b) (b * lik b z) z := by
  have h : HasDerivAt (fun z => b * z - b ^ 2 / 2) (b * 1) z :=
    ((hasDerivAt_id z).const_mul b).sub_const _
  have h2 := h.exp
  rw [mul_one, mul_comm] at h2
  exact h2

theorem hasDerivAt_mix (γ b z : ℝ) : HasDerivAt (mix γ b) (γ * (b * lik b z)) z :=
  ((hasDerivAt_lik b z).const_mul γ).const_add (1 - γ)

theorem hasDerivAt_ell {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b z : ℝ) :
    HasDerivAt (ell γ b) (γ * (b * lik b z) / mix γ b z) z :=
  (hasDerivAt_mix γ b z).log (mix_pos h0 h1 b z).ne'

theorem hasDerivAt_deriv_ell {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b z : ℝ) :
    HasDerivAt (fun z => γ * (b * lik b z) / mix γ b z)
      (b ^ 2 * ((1 - γ) * (γ * lik b z)) / mix γ b z ^ 2) z := by
  have hp := (mix_pos h0 h1 b z).ne'
  have h := (((hasDerivAt_lik b z).const_mul b).const_mul γ).div (hasDerivAt_mix γ b z) hp
  refine h.congr_deriv ?_
  rw [mix]
  ring

theorem deriv_ell {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b : ℝ) :
    deriv (ell γ b) = fun z => γ * (b * lik b z) / mix γ b z :=
  funext fun z => (hasDerivAt_ell h0 h1 b z).deriv

theorem contDiff_ell {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b : ℝ) : ContDiff ℝ 2 (ell γ b) := by
  have hl : ContDiff ℝ 2 (lik b) := by unfold lik; fun_prop
  have hm : ContDiff ℝ 2 (mix γ b) := by unfold mix; fun_prop
  exact hm.log fun z => (mix_pos h0 h1 b z).ne'

theorem deriv_ell_bounds {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    0 ≤ deriv (ell γ b) z ∧ deriv (ell γ b) z ≤ b := by
  have hm := mix_pos h0 h1 b z
  have hl := lik_pos b z
  rw [deriv_ell h0 h1]
  refine ⟨by positivity, (div_le_iff₀ hm).mpr ?_⟩
  rw [mix]
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h1)]

theorem deriv2_ell_bounds {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b z : ℝ) :
    0 ≤ deriv (deriv (ell γ b)) z ∧ deriv (deriv (ell γ b)) z ≤ b ^ 2 := by
  have hm := mix_pos h0 h1 b z
  have hl := lik_pos b z
  have h1' := sub_nonneg.mpr h1
  rw [deriv_ell h0 h1, (hasDerivAt_deriv_ell h0 h1 b z).deriv]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
  rw [mix]
  nlinarith [mul_nonneg h1' (mul_pos h0 hl).le, sq_nonneg (1 - γ), sq_nonneg (γ * lik b z)]

/-! ### Distribution functions -/

/-- The log-likelihood ratio of the products. -/
noncomputable def logLik (γ b : ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ := ∑ i, ell γ b (x i)

theorem prodLik_le_iff {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b : ℝ) {k : ℕ} (x : Fin k → ℝ) {t : ℝ}
    (ht : 0 < t) : prodLik γ b k x ≤ t ↔ logLik γ b k x ≤ Real.log t := by
  have h : logLik γ b k x = Real.log (prodLik γ b k x) :=
    (Real.log_prod fun i _ => (mix_pos h0 h1 b (x i)).ne').symm
  rw [h, Real.log_le_log_iff (prodLik_pos h0 h1 b k x) ht]

/-- `LemmaE` applied to the log-likelihood ratio. -/
theorem ehrhardConcave_logLik (hE : LemmaE) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) {b : ℝ}
    (hb : 0 < b) (k : ℕ) : EhrhardConcave (stdPow k) (logLik γ b k) :=
  hE k (fun _ => ell γ b) b (b ^ 2) (fun _ => contDiff_ell h0 h1 b)
    (fun _ z => deriv_ell_bounds h0 h1 hb z) fun _ z => deriv2_ell_bounds h0 h1 b z

theorem real_lik_le {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real {z | lik a z ≤ t} = Phi (Real.log t / a + a / 2) := by
  rw [Phi_eq]
  congr 1
  ext z
  simp only [mem_ofPred_eq, mem_Iic]
  rw [lik, ← Real.le_log_iff_exp_le ht, div_add' _ _ _ ha.ne', le_div_iff₀ ha]
  constructor <;> intro h <;> nlinarith

/-- Two strict points of `Φ ∘ λ < F` with `λ` affine give all points between. -/
theorem EhrhardConcave.strict_between {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}
    (hf : EhrhardConcave μ f) {α β r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (hr : Phi (α * r + β) < μ.real {x | f x ≤ r}) (ht : Phi (α * t + β) < μ.real {x | f x ≤ t}) :
    Phi (α * s + β) < μ.real {x | f x ≤ s} := by
  rcases hrs.eq_or_lt with rfl | hrs'
  · exact hr
  have hrt : 0 < t - r := by linarith
  obtain ⟨u, hu1, hu2⟩ := exists_lt_Phi_le hr
  obtain ⟨v, hv1, hv2⟩ := exists_lt_Phi_le ht
  have hp0 : 0 ≤ (s - r) / (t - r) := div_nonneg (by linarith) hrt.le
  have hp1 : (s - r) / (t - r) ≤ 1 := (div_le_one hrt).mpr (by linarith)
  have hs : (1 - (s - r) / (t - r)) * r + (s - r) / (t - r) * t = s := by
    field_simp
    ring
  have h := hf r t u v _ hp0 hp1 hu2 hv2
  rw [hs] at h
  refine lt_of_lt_of_le (Phi_strictMono ?_) h
  have h3 : α * s + β
      = (1 - (s - r) / (t - r)) * (α * r + β) + (s - r) / (t - r) * (α * t + β) := by
    conv_lhs => rw [← hs]
    ring
  rw [h3]
  have hp : 0 < (s - r) / (t - r) := div_pos (by linarith) hrt
  have h4 : (1 - (s - r) / (t - r)) * (α * r + β) ≤ (1 - (s - r) / (t - r)) * u :=
    mul_le_mul_of_nonneg_left hu1.le (by linarith)
  have h5 := mul_lt_mul_of_pos_left hv1 hp
  linarith

/-! ### The crossing data -/

/-- `Δ_a(s) = C_X(s) - C_{Y_a}(s)`. -/
noncomputable def gap (γ b : ℝ) (k : ℕ) (a s : ℝ) : ℝ :=
  call (stdPow k) (prodLik γ b k) s - call (gaussianReal 0 1) (lik a) s

/-- The difference of the tails. -/
noncomputable def tailGap (γ b : ℝ) (k : ℕ) (a t : ℝ) : ℝ :=
  (stdPow k).real {x | t < prodLik γ b k x} - (gaussianReal 0 1).real {z | t < lik a z}

theorem tailGap_eq {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) : tailGap γ b k a t = Phi (a⁻¹ * Real.log t + a / 2)
      - (stdPow k).real {x | logLik γ b k x ≤ Real.log t} := by
  rw [tailGap, real_lt_eq (prodLik_continuous γ b k).measurable,
    real_lt_eq (lik_continuous a).measurable, real_lik_le ha ht]
  simp_rw [prodLik_le_iff h0 h1 b _ ht]
  rw [div_eq_inv_mul]
  ring

theorem pow_lt_prodLik {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (b : ℝ) (k : ℕ) (x : Fin k → ℝ) :
    (1 - γ) ^ k ≤ prodLik γ b k x := by
  have h : ∏ _i : Fin k, (1 - γ) = (1 - γ) ^ k := by simp
  rw [← h, prodLik]
  exact Finset.prod_le_prod (fun _ _ => by linarith) fun i _ => by
    have := mul_pos h0 (lik_pos b (x i))
    rw [mix]; linarith

theorem crossingData (hE : LemmaE) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {b : ℝ} (hb : 0 < b)
    (k : ℕ) {a : ℝ} (ha : 0 < a) : CrossingData (gap γ b k a) (tailGap γ b k a) where
  zero := by
    rw [gap, call_zero fun x => (prodLik_pos h0 h1.le b k x).le,
      call_zero fun z => (lik_pos a z).le, integral_prodLik, integral_lik, sub_self]
  tendsto := by
    have h := (tendsto_call (integrable_prodLik γ b k) fun x => (prodLik_pos h0 h1.le b k x).le).sub
      (tendsto_call (integrable_lik a) fun z => (lik_pos a z).le)
    rw [sub_zero] at h
    exact h
  integrable s t _ _ := (antitone_tail.intervalIntegrable).sub antitone_tail.intervalIntegrable
  sub_eq s t _ hst := by
    unfold tailGap gap
    rw [intervalIntegral.integral_sub antitone_tail.intervalIntegrable
      antitone_tail.intervalIntegrable, ← call_sub (integrable_prodLik γ b k) hst,
      ← call_sub (integrable_lik a) hst]
    ring
  small := by
    refine ⟨(1 - γ) ^ k, pow_pos (by linarith) k, fun t ht0 ht => ?_⟩
    rw [tailGap, real_lt_eq (lik_continuous a).measurable, real_lik_le ha ht0]
    have h : {x | t < prodLik γ b k x} = univ :=
      eq_univ_of_forall fun x => ht.trans_le (pow_lt_prodLik h0 h1 b k x)
    rw [h, probReal_univ]
    linarith [Phi_pos (Real.log t / a + a / 2)]
  interval r s t hr hrs hst hDr hDt := by
    have hs : 0 < s := hr.trans_le hrs
    have ht : 0 < t := hs.trans_le hst
    rw [tailGap_eq h0 h1.le b k ha hr, sub_neg] at hDr
    rw [tailGap_eq h0 h1.le b k ha ht, sub_neg] at hDt
    rw [tailGap_eq h0 h1.le b k ha hs, sub_neg]
    exact EhrhardConcave.strict_between (ehrhardConcave_logLik hE h0 h1.le hb k)
      (Real.log_le_log hr hrs) (Real.log_le_log hs hst) hDr hDt

end SubsampledGaussian
