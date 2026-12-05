import Mathlib

/-!
# The standard normal distribution function

`Φ = cdf (gaussianReal 0 1)`, its density `φ`, the Mills bound and the quantile function `Q`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Ehrhard

/-- The standard Gaussian measure on the line. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The standard normal distribution function. -/
noncomputable abbrev Φ : ℝ → ℝ := fun x => cdf γ x

/-- The standard normal density. -/
noncomputable def φ (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma φ_eq : gaussianPDFReal 0 1 = φ := by
  ext x; simp [gaussianPDFReal, φ]

lemma φ_pos (x : ℝ) : 0 < φ x := by unfold φ; positivity

lemma φ_neg (x : ℝ) : φ (-x) = φ x := by simp [φ]

lemma φ_le (x : ℝ) : φ x ≤ 1 := by
  unfold φ
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have h2 : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  exact mul_le_one₀ h2 (Real.exp_nonneg _) h3

lemma hasDerivAt_φ (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert! this using 1
    simp; ring
  have := (h.exp).const_mul (√(2 * Real.pi))⁻¹
  convert! this using 1
  unfold φ; ring

lemma continuous_φ : Continuous φ :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_φ x).continuousAt

lemma integrable_φ : Integrable φ := φ_eq ▸ integrable_gaussianPDFReal 0 1

instance : NullSingletonClass γ := nullSingletonClass_gaussianReal (by simp)

lemma Φ_eq_real (x : ℝ) : Φ x = γ.real (Iic x) := cdf_eq_real γ x

lemma real_eq_integral {s : Set ℝ} (_hs : MeasurableSet s) : γ.real s = ∫ x in s, φ x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by simp), φ_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (φ_pos x).le)]

lemma Φ_eq_integral (x : ℝ) : Φ x = ∫ t in Iic x, φ t := by
  rw [Φ_eq_real, real_eq_integral measurableSet_Iic]

lemma Φ_sub (l r : ℝ) : Φ r - Φ l = ∫ t in l..r, φ t := by
  rw [Φ_eq_integral, Φ_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_φ.integrableOn integrable_φ.integrableOn

lemma hasDerivAt_Φ (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have h := (continuous_φ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 : Φ = fun y => (∫ t in (0 : ℝ)..y, φ t) + Φ 0 := by
    ext y; rw [← Φ_sub]; ring
  rw [h2]
  exact h.add_const _

lemma continuous_Φ : Continuous Φ :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt

lemma strictMono_Φ : StrictMono Φ :=
  strictMono_of_hasDerivAt_pos hasDerivAt_Φ φ_pos

lemma Φ_pos (x : ℝ) : 0 < Φ x :=
  (cdf_nonneg γ (x - 1)).trans_lt (strictMono_Φ (by linarith))

lemma Φ_lt_one (x : ℝ) : Φ x < 1 :=
  (strictMono_Φ (show x < x + 1 by linarith)).trans_le (cdf_le_one γ _)

lemma tendsto_Φ_atTop : Tendsto Φ atTop (𝓝 1) := tendsto_cdf_atTop γ

lemma tendsto_Φ_atBot : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot γ

lemma Φ_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have h : ∀ y, HasDerivAt (fun y => Φ (-y) + Φ y) 0 y := fun y => by
    have h1 : HasDerivAt (fun y => Φ (-y)) (φ (-y) * -1) y :=
      (hasDerivAt_Φ (-y)).comp y (hasDerivAt_neg y)
    have := h1.add (hasDerivAt_Φ y)
    convert! this using 1
    rw [φ_neg]; ring
  have hc : ∀ y, Φ (-y) + Φ y = Φ (-x) + Φ x := fun y =>
    is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt) (fun z => (h z).deriv) y x
  have hl : Tendsto (fun y => Φ (-y) + Φ y) atTop (𝓝 (0 + 1)) :=
    (tendsto_Φ_atBot.comp tendsto_neg_atTop_atBot).add tendsto_Φ_atTop
  have := tendsto_nhds_unique (hl.congr hc) tendsto_const_nhds
  linarith

lemma γ_Iic (x : ℝ) : γ.real (Iic x) = Φ x := (Φ_eq_real x).symm

lemma γ_Icc {l r : ℝ} (h : l ≤ r) : γ.real (Icc l r) = Φ r - Φ l := by
  rw [real_eq_integral measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h, Φ_sub]

/-- `Φ` is 1-Lipschitz. -/
lemma Φ_add_le (x : ℝ) {d : ℝ} (hd : 0 ≤ d) : Φ (x + d) ≤ Φ x + d := by
  have h : ∀ y, HasDerivAt (fun y => y - Φ y) (1 - φ y) y := fun y =>
    (hasDerivAt_id y).sub (hasDerivAt_Φ y)
  have hm : Monotone fun y => y - Φ y :=
    monotone_of_hasDerivAt_nonneg h fun y => by simpa using φ_le y
  have := hm (show x ≤ x + d by linarith)
  simp only at this
  linarith

/-- The Mills bound. -/
lemma mills {t : ℝ} (_ht : 0 ≤ t) : t * φ t ≤ (1 + t ^ 2) * Φ (-t) := by
  -- `f t = Φ (-t) - t φ t / (1 + t²)` decreases to `0`.
  set f : ℝ → ℝ := fun t => Φ (-t) - t * φ t / (1 + t ^ 2) with hf
  have hd : ∀ y, HasDerivAt f (-2 * φ y / (1 + y ^ 2) ^ 2) y := fun y => by
    have h1 : HasDerivAt (fun y => Φ (-y)) (φ (-y) * -1) y :=
      (hasDerivAt_Φ (-y)).comp y (hasDerivAt_neg y)
    have h2 : HasDerivAt (fun y => y * φ y) (1 * φ y + y * (-y * φ y)) y :=
      (hasDerivAt_id y).mul (hasDerivAt_φ y)
    have h3 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have hp : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    have := h1.sub (h2.div h3 hp)
    convert! this using 1
    rw [φ_neg]; field_simp; ring
  have ha : Antitone f := antitone_of_hasDerivAt_nonpos hd fun y => by
    have := φ_pos y
    have : 0 ≤ 2 * φ y / (1 + y ^ 2) ^ 2 := by positivity
    have e : -2 * φ y / (1 + y ^ 2) ^ 2 = -(2 * φ y / (1 + y ^ 2) ^ 2) := by ring
    simp only [Pi.zero_apply]
    rw [e]; linarith
  have hl : Tendsto f atTop (𝓝 (0 - 0)) := by
    refine (tendsto_Φ_atBot.comp tendsto_neg_atTop_atBot).sub ?_
    refine squeeze_zero' (g := fun t => t⁻¹) ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with y hy
      have := φ_pos y; positivity
    · filter_upwards [eventually_gt_atTop 0] with y hy
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy]
      have h1 := φ_le y
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hy hy).le]
  have h0 : 0 ≤ f t := by
    have := ha.le_of_tendsto hl t
    simpa using this
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have : t * φ t / (1 + t ^ 2) ≤ Φ (-t) := by simp only [hf] at h0; linarith
  rw [div_le_iff₀ hp] at this
  linarith

/-- `t ↦ φ t / (t Φ(-t))` is antitone on `(0, ∞)`. -/
lemma mills_antitone : AntitoneOn (fun t => φ t / (t * Φ (-t))) (Ioi 0) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => φ t / (t * Φ (-t)))
      ((-t * φ t * (t * Φ (-t)) - φ t * (1 * Φ (-t) + t * (φ (-t) * -1))) / (t * Φ (-t)) ^ 2) t :=
    fun t ht => by
      have h1 : HasDerivAt (fun y => Φ (-y)) (φ (-t) * -1) t :=
        (hasDerivAt_Φ (-t)).comp t (hasDerivAt_neg t)
      have h2 : HasDerivAt (fun y => y * Φ (-y)) (1 * Φ (-t) + t * (φ (-t) * -1)) t :=
        (hasDerivAt_id t).mul h1
      exact (hasDerivAt_φ t).div h2 (mul_pos ht (Φ_pos _)).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  have ht' : 0 < t := ht
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  rw [φ_neg]
  have := mul_le_mul_of_nonneg_left (mills ht'.le) (φ_pos t).le
  nlinarith

lemma exists_Φ_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ x, Φ x = p := by
  obtain ⟨a, ha⟩ := (tendsto_Φ_atBot.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := (tendsto_Φ_atTop.eventually (lt_mem_nhds h1)).exists
  have hab : a ≤ b := (strictMono_Φ.lt_iff_lt.1 (ha.trans hb)).le
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab continuous_Φ.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩

/-- The normal quantile function (a left inverse of `Φ`). -/
noncomputable def Q : ℝ → ℝ := Function.invFun Φ

lemma Q_Φ (x : ℝ) : Q (Φ x) = x := Function.leftInverse_invFun strictMono_Φ.injective x

lemma Φ_Q {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Φ (Q p) = p := by
  obtain ⟨x, rfl⟩ := exists_Φ_eq h0 h1
  rw [Q_Φ]

lemma strictMonoOn_Q : StrictMonoOn Q (Ioo 0 1) := fun p hp q hq h => by
  rw [← strictMono_Φ.lt_iff_lt, Φ_Q hp.1 hp.2, Φ_Q hq.1 hq.2]; exact h

lemma hasDerivAt_Q {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : HasDerivAt Q (φ (Q p))⁻¹ p := by
  have hc : ContinuousAt Q p := by
    refine strictMonoOn_Q.continuousAt_of_image_mem_nhds (Ioo_mem_nhds h0 h1) ?_
    have : Q '' Ioo 0 1 = univ := by
      refine eq_univ_of_forall fun x => ⟨Φ x, ⟨Φ_pos x, Φ_lt_one x⟩, Q_Φ x⟩
    rw [this]; exact univ_mem
  refine HasDerivAt.of_local_left_inverse hc (hasDerivAt_Φ _) (φ_pos _).ne' ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with q hq using Φ_Q hq.1 hq.2

end Ehrhard
