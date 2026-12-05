import Ehrhard.Section

/-!
# Angle halving

Symmetrization in one coordinate followed by a rotation halves the slope of the cone under which
the planar sections of a convex set are stable, and keeps their Gaussian measures.  In the limit the
sections are half-planes, and the functional form of the Ehrhard inequality follows.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Ehrhard

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Convex families of measurable planar sections with prescribed Gaussian measures. -/
structure Adm (C : Set (F × ℝ × ℝ)) (m : F → ℝ) : Prop where
  convex : Convex ℝ C
  meas : ∀ p, MeasurableSet (Prod.mk p ⁻¹' C)
  measure : ∀ p, (γ.prod γ).real (Prod.mk p ⁻¹' C) = m p

/-- Stability of the sections under the downward cone of slope `L`. -/
def Cone (L : ℝ) (C : Set (F × ℝ × ℝ)) : Prop :=
  ∀ p x z u w, L * |u| ≤ w → (p, x, z) ∈ C → (p, x + u, z - w) ∈ C

/-- Stability of the sections under decrease of the last coordinate. -/
def Down (C : Set (F × ℝ × ℝ)) : Prop :=
  ∀ p x z w, 0 ≤ w → (p, x, z) ∈ C → (p, x, z - w) ∈ C

omit [AddCommGroup F] [Module ℝ F] in
lemma Cone.down {L : ℝ} {C : Set (F × ℝ × ℝ)} (h : Cone L C) : Down C := fun p x z w hw hC => by
  simpa using h p x z 0 w (by simpa using hw) hC

/-- The line of `C` over the parameter `p` and the last coordinate `z`. -/
def line (C : Set (F × ℝ × ℝ)) (p : F) (z : ℝ) : Set ℝ := {x | (p, x, z) ∈ C}

lemma line_ordConnected {C : Set (F × ℝ × ℝ)} (hC : Convex ℝ C) (p : F) (z : ℝ) :
    (line C p z).OrdConnected := by
  refine Convex.ordConnected ?_
  intro x hx y hy a b ha hb hab
  have := hC hx hy ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk] at this
  rw [← add_smul, ← add_smul, hab, one_smul, one_smul] at this
  exact this

/-- Symmetrization in the first planar coordinate. -/
def symm (C : Set (F × ℝ × ℝ)) : Set (F × ℝ × ℝ) :=
  {q | Φ q.2.1 ≤ γ.real (line C q.1 q.2.2)}

lemma symm_convex {C : Set (F × ℝ × ℝ)} (hC : Convex ℝ C) : Convex ℝ (symm C) := by
  intro q₀ h₀ q₁ h₁ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine line_ehrhard (line_ordConnected hC _ _) (line_ordConnected hC _ _)
    (line_ordConnected hC _ _) hb (by linarith) (fun x hx y hy => ?_) h₀ h₁
  exact hC hx hy ha hb hab

omit [AddCommGroup F] [Module ℝ F] in
lemma line_measure_antitone {C : Set (F × ℝ × ℝ)} (hd : Down C) (p : F) :
    Antitone fun z => γ.real (line C p z) := fun z z' h => by
  refine measureReal_mono fun x hx => ?_
  have := hd p x z' (z' - z) (by linarith) hx
  rwa [sub_sub_cancel] at this

lemma symm_adm {C : Set (F × ℝ × ℝ)} {m : F → ℝ} (h : Adm C m) (hd : Down C) :
    Adm (symm C) m := by
  have hms : ∀ p, MeasurableSet (Prod.mk p ⁻¹' symm C) := fun p =>
    measurableSet_le (continuous_Φ.measurable.comp measurable_fst)
      ((line_measure_antitone hd p).measurable.comp measurable_snd)
  refine ⟨symm_convex h.convex, hms, fun p => ?_⟩
  rw [← h.measure p, measureReal_def, measureReal_def, Measure.prod_apply_symm (hms p),
    Measure.prod_apply_symm (h.meas p)]
  congr 1
  refine lintegral_congr fun z => ?_
  exact γ_level (A := line C p z)

omit [AddCommGroup F] [Module ℝ F] in
/-- Directions of stability of a symmetrized set. -/
lemma symm_down {C : Set (F × ℝ × ℝ)} (hd : Down C) (p : F) (x z d₁ d₂ : ℝ) (h₁ : d₁ ≤ 0)
    (h₂ : d₂ ≤ 0) (h : (p, x, z) ∈ symm C) : (p, x + d₁, z + d₂) ∈ symm C := by
  have h' : Φ x ≤ γ.real (line C p z) := h
  change Φ (x + d₁) ≤ γ.real (line C p (z + d₂))
  exact (strictMono_Φ.monotone (by linarith)).trans
    (h'.trans (line_measure_antitone hd p (by linarith)))

lemma symm_cone {C : Set (F × ℝ × ℝ)} {L : ℝ} (hL : 0 ≤ L) (hC : Convex ℝ C) (hc : Cone L C)
    (p : F) (x z d₁ d₂ : ℝ) (h₁ : 0 ≤ d₁) (h₂ : d₂ ≤ -(L * d₁)) (h : (p, x, z) ∈ symm C) :
    (p, x + d₁, z + d₂) ∈ symm C := by
  have h' : Φ x ≤ γ.real (line C p z) := h
  change Φ (x + d₁) ≤ γ.real (line C p (z + d₂))
  refine line_isoperimetry (line_ordConnected hC p z) (line_ordConnected hC p _) h₁
    (fun y hy u hu => ?_) h'
  have := hc p y z u (-d₂) (by nlinarith [mul_le_mul_of_nonneg_left hu hL]) hy
  rwa [sub_neg_eq_add] at this

/-- Rotation of the planar sections. -/
def rot (θ : ℝ) (C : Set (F × ℝ × ℝ)) : Set (F × ℝ × ℝ) :=
  {q | (q.1, Real.cos θ * q.2.1 + Real.sin θ * q.2.2,
    -Real.sin θ * q.2.1 + Real.cos θ * q.2.2) ∈ C}

lemma γ_mean : γ[id] = 0 := by simp

lemma rot_adm (θ : ℝ) {C : Set (F × ℝ × ℝ)} {m : F → ℝ} (h : Adm C m) : Adm (rot θ C) m := by
  have hpre : ∀ p, Prod.mk p ⁻¹' rot θ C =
      (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' (Prod.mk p ⁻¹' C) := fun p => by
    ext y
    simp [rot, ContinuousLinearMap.rotation_apply]
  have hmeas : Measurable (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ).continuous.measurable
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · intro q₀ h₀ q₁ h₁ a b ha hb hab
    have := h.convex h₀ h₁ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
    change (a • q₀.1 + b • q₁.1,
      Real.cos θ * (a * q₀.2.1 + b * q₁.2.1) + Real.sin θ * (a * q₀.2.2 + b * q₁.2.2),
      -Real.sin θ * (a * q₀.2.1 + b * q₁.2.1) + Real.cos θ * (a * q₀.2.2 + b * q₁.2.2)) ∈ C
    convert! this using 3 <;> ring
  · rw [hpre]; exact hmeas (h.meas p)
  · rw [hpre, ← h.measure p, measureReal_def, measureReal_def,
      ← Measure.map_apply hmeas (h.meas p), IsGaussian.map_rotation_eq_self γ_mean]

/-- The first step: a quadrant becomes a cone of slope one. -/
lemma first_step {C : Set (F × ℝ × ℝ)} {m : F → ℝ} (h : Adm C m) (hd : Down C) :
    Adm (rot (Real.pi / 4) (symm C)) m ∧ Cone 1 (rot (Real.pi / 4) (symm C)) := by
  refine ⟨rot_adm _ (symm_adm h hd), fun p x z u w hw hC => ?_⟩
  simp only [rot, mem_ofPred_eq, Real.cos_pi_div_four, Real.sin_pi_div_four] at hC ⊢
  have hs : 0 ≤ √2 / 2 := by positivity
  rw [one_mul] at hw
  have hu := abs_le.1 hw
  have := symm_down hd p _ _ (√2 / 2 * (u - w)) (-(√2 / 2 * (u + w)))
    (mul_nonpos_of_nonneg_of_nonpos hs (by linarith))
    (neg_nonpos.2 (mul_nonneg hs (by linarith))) hC
  convert! this using 3 <;> ring

/-- The halving step. -/
lemma halving_step {C : Set (F × ℝ × ℝ)} {m : F → ℝ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 4)
    (h : Adm C m) (hc : Cone (Real.tan (2 * θ)) C) :
    Adm (rot θ (symm C)) m ∧ Cone (Real.tan θ) (rot θ (symm C)) := by
  refine ⟨rot_adm _ (symm_adm h hc.down), fun p x z u w hw hC => ?_⟩
  simp only [rot, mem_ofPred_eq] at hC ⊢
  have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc2 : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hL : 0 ≤ Real.tan (2 * θ) := by
    refine (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le
  have hLe : Real.tan (2 * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) =
      2 * Real.sin θ * Real.cos θ := by
    rw [← Real.cos_two_mul', ← Real.sin_two_mul, Real.tan_mul_cos hc2.ne']
  have hw1 : Real.sin θ * |u| ≤ Real.cos θ * w := by
    have := mul_le_mul_of_nonneg_left hw hc0.le
    rw [← mul_assoc, mul_comm (Real.cos θ), Real.tan_mul_cos hc0.ne'] at this
    exact this
  generalize Real.tan (2 * θ) = L at *
  generalize Real.tan θ = L' at *
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  have hw0 : 0 ≤ w := by
    have : 0 ≤ c * w := (mul_nonneg hs0.le (abs_nonneg u)).trans hw1
    exact nonneg_of_mul_nonneg_right this hc0
  have hu1 : s * u ≤ c * w := (mul_le_mul_of_nonneg_left (le_abs_self u) hs0.le).trans hw1
  have hu2 : -(s * u) ≤ c * w := by
    have := (mul_le_mul_of_nonneg_left (neg_abs_le u) hs0.le)
    linarith
  have key : (p, (c * x + s * z) + (c * u - s * w), (-s * x + c * z) + (-(s * u) - c * w))
      ∈ symm C := by
    rcases le_total (c * u - s * w) 0 with hd | hd
    · exact symm_down hc.down p _ _ _ _ hd (by linarith) hC
    · refine symm_cone hL h.convex hc p _ _ _ _ hd ?_ hC
      have h1 : 0 ≤ (c + L * s) * (c * w - s * u) :=
        mul_nonneg (by positivity) (by linarith)
      have h2 : (c + L * s) * (c * w - s * u) =
          c * (s * u + c * w - L * (c * u - s * w))
            - u * (2 * s * c - L * (c ^ 2 - s ^ 2)) := by ring
      rw [h2, hLe, sub_self, mul_zero, sub_zero] at h1
      have := nonneg_of_mul_nonneg_right h1 hc0
      linarith
  convert! key using 3 <;> ring

/-- Slopes tend to zero. -/
lemma halving {C : Set (F × ℝ × ℝ)} {m : F → ℝ} (h : Adm C m) (hd : Down C) (n : ℕ) :
    ∃ C' : Set (F × ℝ × ℝ), Adm C' m ∧ Cone (Real.tan (Real.pi / 4 / 2 ^ n)) C' := by
  induction n with
  | zero => simpa using ⟨_, first_step h hd⟩
  | succ n ih =>
    obtain ⟨C', h', hc'⟩ := ih
    refine ⟨_, halving_step (θ := Real.pi / 4 / 2 ^ (n + 1)) (by positivity) ?_ h' ?_⟩
    · exact div_lt_self (by positivity) (one_lt_pow₀ (by norm_num) (by omega))
    · convert! hc' using 2
      rw [pow_succ]; field_simp

/-- The first absolute moment. -/
noncomputable def M : ℝ := ∫ x, |x| ∂γ

lemma integrable_abs : Integrable (fun x : ℝ => |x|) γ :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

lemma M_nonneg : 0 ≤ M := integral_nonneg fun x => abs_nonneg x

lemma real_prod {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (γ.prod γ).real S = ∫ x, γ.real (Prod.mk x ⁻¹' S) ∂γ := by
  rw [measureReal_def, Measure.prod_apply hS, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left hS).aemeasurable
  · exact Eventually.of_forall fun x => measure_lt_top γ _

lemma integrable_real {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Integrable (fun x => γ.real (Prod.mk x ⁻¹' S)) γ := by
  refine Integrable.of_bound (C := 1) ?_ ?_
  · exact (measurable_measure_prodMk_left hS).ennreal_toReal.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one

lemma upper {C : Set (F × ℝ × ℝ)} {m : F → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : Adm C m) (hc : Cone L C)
    {p : F} {z : ℝ} (hz : (p, (0 : ℝ), z) ∉ C) : m p ≤ Φ z + L * M := by
  rw [← h.measure p, real_prod (h.meas p)]
  have hb : ∀ x, γ.real (Prod.mk x ⁻¹' (Prod.mk p ⁻¹' C)) ≤ Φ z + L * |x| := fun x => by
    refine le_trans ?_ (Φ_add_le z (mul_nonneg hL (abs_nonneg x)))
    rw [← γ_Iic]
    refine measureReal_mono fun w hw => ?_
    by_contra hn
    rw [mem_Iic, not_le] at hn
    refine hz ?_
    have := hc p x w (-x) (w - z) (by rw [abs_neg]; linarith) hw
    rwa [add_neg_cancel, sub_sub_cancel] at this
  have hi : Integrable (fun x : ℝ => Φ z + L * |x|) γ :=
    (integrable_const _).add (integrable_abs.const_mul L)
  refine (integral_mono (integrable_real (h.meas p)) hi hb).trans ?_
  rw [integral_add (integrable_const _) (integrable_abs.const_mul L), integral_const_mul]
  simp [M]

lemma lower {C : Set (F × ℝ × ℝ)} {m : F → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : Adm C m) (hc : Cone L C)
    {p : F} {z : ℝ} (hz : (p, (0 : ℝ), z) ∈ C) : Φ z - L * M ≤ m p := by
  rw [← h.measure p, real_prod (h.meas p)]
  have hb : ∀ x, Φ z - L * |x| ≤ γ.real (Prod.mk x ⁻¹' (Prod.mk p ⁻¹' C)) := fun x => by
    have h1 := Φ_add_le (z - L * |x|) (mul_nonneg hL (abs_nonneg x))
    rw [sub_add_cancel] at h1
    refine le_trans (by linarith : _ ≤ Φ (z - L * |x|)) ?_
    rw [← γ_Iic]
    refine measureReal_mono fun w hw => ?_
    have := hc p 0 z x (z - w) (by linarith [mem_Iic.1 hw]) hz
    rwa [zero_add, sub_sub_cancel] at this
  have hi : Integrable (fun x : ℝ => Φ z - L * |x|) γ :=
    (integrable_const _).sub (integrable_abs.const_mul L)
  refine le_trans ?_ (integral_mono hi (integrable_real (h.meas p)) hb)
  rw [integral_sub (integrable_const _) (integrable_abs.const_mul L), integral_const_mul]
  simp [M]

/-- The Ehrhard inequality for convex families of planar sets stable under descent. -/
theorem plane_ehrhard {C : Set (F × ℝ × ℝ)} {m : F → ℝ} (h : Adm C m) (hd : Down C) :
    Convex ℝ {q : F × ℝ | Φ q.2 ≤ m q.1} := by
  rintro ⟨p₀, a₀⟩ h₀ ⟨p₁, a₁⟩ h₁ a b ha hb hab
  change Φ a₀ ≤ m p₀ at h₀
  change Φ a₁ ≤ m p₁ at h₁
  change Φ (a • a₀ + b • a₁) ≤ m (a • p₀ + b • p₁)
  simp only [smul_eq_mul]
  refine Φ_le_of_forall_lt fun y hy => ?_
  set δ := a * a₀ + b * a₁ - y with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hlim : Tendsto (fun n : ℕ => Real.tan (Real.pi / 4 / 2 ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.pi / 4 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).const_mul (Real.pi / 4)
      simpa [div_eq_mul_inv] using this
    have h2 : ContinuousAt Real.tan 0 := Real.continuousAt_tan.2 (by simp)
    have h3 := h2.tendsto.comp h1
    rw [Real.tan_zero] at h3
    exact h3
  have hlimM : Tendsto (fun n : ℕ => Real.tan (Real.pi / 4 / 2 ^ n) * M) atTop (𝓝 0) := by
    simpa using hlim.mul_const M
  have hL : ∀ n : ℕ, 0 ≤ Real.tan (Real.pi / 4 / 2 ^ n) := fun n => by
    refine Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) ?_
    refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans ?_
    linarith [Real.pi_pos]
  have e0 : 0 < Φ a₀ - Φ (a₀ - δ) := sub_pos.2 (strictMono_Φ (by linarith))
  have e1 : 0 < Φ a₁ - Φ (a₁ - δ) := sub_pos.2 (strictMono_Φ (by linarith))
  have hev : ∀ᶠ n : ℕ in atTop,
      Φ y - Real.tan (Real.pi / 4 / 2 ^ n) * M ≤ m (a • p₀ + b • p₁) := by
    filter_upwards [hlimM.eventually (gt_mem_nhds e0), hlimM.eventually (gt_mem_nhds e1)]
      with n hn0 hn1
    obtain ⟨C', hC', hc'⟩ := halving h hd n
    have i0 : (p₀, (0 : ℝ), a₀ - δ) ∈ C' := by
      by_contra hn
      have := upper (hL n) hC' hc' hn
      linarith
    have i1 : (p₁, (0 : ℝ), a₁ - δ) ∈ C' := by
      by_contra hn
      have := upper (hL n) hC' hc' hn
      linarith
    have i2 := hC'.convex i0 i1 ha hb hab
    refine lower (hL n) hC' hc' ?_
    convert! i2 using 1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
    congr 2
    have : (a + b) * δ = δ := by rw [hab, one_mul]
    nlinarith
  have : Tendsto (fun n : ℕ => Φ y - Real.tan (Real.pi / 4 / 2 ^ n) * M) atTop (𝓝 (Φ y - 0)) :=
    hlimM.const_sub _
  rw [sub_zero] at this
  exact le_of_tendsto this hev

/-- The functional Ehrhard inequality in one Gaussian variable: if `(p, x) ↦ Φ⁻¹(v p x)` is
concave then so is `p ↦ Φ⁻¹(∫ v p x dγ(x))`. -/
theorem functional_ehrhard {v : F → ℝ → ℝ} (hv : ∀ p, Measurable (v p)) (h0 : ∀ p x, 0 ≤ v p x)
    (h1 : ∀ p x, v p x ≤ 1) (hc : Convex ℝ {q : (F × ℝ) × ℝ | Φ q.2 ≤ v q.1.1 q.1.2}) :
    Convex ℝ {q : F × ℝ | Φ q.2 ≤ ∫ x, v q.1 x ∂γ} := by
  refine plane_ehrhard (C := {q : F × ℝ × ℝ | Φ q.2.2 ≤ v q.1 q.2.1})
    (m := fun p => ∫ x, v p x ∂γ) ⟨?_, ?_, ?_⟩ ?_
  · intro q₀ h₀ q₁ h₁ a b ha hb hab
    have m₀ : ((q₀.1, q₀.2.1), q₀.2.2) ∈ {q : (F × ℝ) × ℝ | Φ q.2 ≤ v q.1.1 q.1.2} := h₀
    have m₁ : ((q₁.1, q₁.2.1), q₁.2.2) ∈ {q : (F × ℝ) × ℝ | Φ q.2 ≤ v q.1.1 q.1.2} := h₁
    exact hc m₀ m₁ ha hb hab
  · exact fun p => measurableSet_le (continuous_Φ.measurable.comp measurable_snd)
      ((hv p).comp measurable_fst)
  · intro p
    have hm : MeasurableSet (Prod.mk p ⁻¹' {q : F × ℝ × ℝ | Φ q.2.2 ≤ v q.1 q.2.1}) :=
      measurableSet_le (continuous_Φ.measurable.comp measurable_snd) ((hv p).comp measurable_fst)
    rw [real_prod hm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact γ_level' (h0 p x) (h1 p x)
  · intro p x z w hw hC
    exact (strictMono_Φ.monotone (by linarith)).trans hC

end Ehrhard
