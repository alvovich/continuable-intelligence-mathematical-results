import SubsampledGaussian.Sanity
import SubsampledGaussian.GaussianCdf

/-!
# The curves as integrals over the standard Gaussian measure

`lik a z = exp (a z - a²/2)` is the likelihood ratio of `N(a, 1)` against `N(0, 1)`, `mix γ a` the
one of the mixture, `prodLik γ a k` the one of the `k`-fold product.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SubsampledGaussian

/-- Likelihood ratio of `N(a, 1)` against `N(0, 1)`. -/
noncomputable def lik (a z : ℝ) : ℝ := Real.exp (a * z - a ^ 2 / 2)

/-- Likelihood ratio of `(1 - γ) N(0, 1) + γ N(a, 1)` against `N(0, 1)`. -/
noncomputable def mix (γ a z : ℝ) : ℝ := (1 - γ) + γ * lik a z

/-- Likelihood ratio of the `k`-fold products. -/
noncomputable def prodLik (γ a : ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ := ∏ i, mix γ a (x i)

theorem lik_pos (a z : ℝ) : 0 < lik a z := Real.exp_pos _

theorem lik_continuous (a : ℝ) : Continuous (lik a) := by
  unfold lik; fun_prop

theorem mix_nonneg {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (a z : ℝ) : 0 ≤ mix γ a z :=
  add_nonneg (by linarith [hγ.2]) (mul_nonneg hγ.1 (lik_pos a z).le)

theorem mix_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (a z : ℝ) : 0 < mix γ a z :=
  add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 (lik_pos a z))

theorem mix_continuous (γ a : ℝ) : Continuous (mix γ a) := by
  have := lik_continuous a
  unfold mix; fun_prop

theorem prodLik_continuous (γ a : ℝ) (k : ℕ) : Continuous (prodLik γ a k) := by
  have := mix_continuous γ a
  unfold prodLik; fun_prop

theorem prodLik_nonneg {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (a : ℝ) (k : ℕ) (x : Fin k → ℝ) :
    0 ≤ prodLik γ a k x :=
  Finset.prod_nonneg fun _ _ => mix_nonneg hγ a _

theorem prodLik_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (a : ℝ) (k : ℕ) (x : Fin k → ℝ) :
    0 < prodLik γ a k x :=
  Finset.prod_pos fun _ _ => mix_pos h0 h1 a _

theorem integrable_lik (a : ℝ) : Integrable (lik a) (gaussianReal 0 1) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).mul_const
    (Real.exp (-(a ^ 2 / 2)))
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [lik]
  rw [← Real.exp_add]
  congr 1

theorem integral_lik (a : ℝ) : ∫ z, lik a z ∂gaussianReal 0 1 = 1 := by
  have h := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1)
    (by simp) a
  simp only [mgf, id] at h
  have h2 : ∀ z, lik a z = Real.exp (a * z) * Real.exp (-(a ^ 2 / 2)) := fun z => by
    rw [lik, ← Real.exp_add]; rfl
  simp_rw [h2]
  rw [integral_mul_const, h, ← Real.exp_add]
  simp

theorem integrable_mix (γ a : ℝ) : Integrable (mix γ a) (gaussianReal 0 1) :=
  (integrable_const _).add ((integrable_lik a).const_mul γ)

theorem integral_mix (γ a : ℝ) : ∫ z, mix γ a z ∂gaussianReal 0 1 = 1 := by
  unfold mix
  rw [integral_add (integrable_const _) ((integrable_lik a).const_mul γ), integral_const_mul,
    integral_lik]
  simp

theorem integrable_prodLik (γ a : ℝ) (k : ℕ) : Integrable (prodLik γ a k) (stdPow k) :=
  Integrable.fintype_prod fun _ => integrable_mix γ a

theorem integral_prodLik (γ a : ℝ) (k : ℕ) : ∫ x, prodLik γ a k x ∂stdPow k = 1 := by
  unfold prodLik stdPow EhrhardInterface.stdGaussian
  rw [integral_fintype_prod_eq_prod (fun _ => mix γ a)]
  simp [integral_mix]

/-! ### Densities -/

theorem gaussianReal_withDensity_lik (a : ℝ) :
    (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (lik a z)) = gaussianReal a 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero a one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1)
      (lik_continuous a).measurable.ennreal_ofReal]
  congr 1
  ext z
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, lik, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

theorem mixture_eq_withDensity {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (a : ℝ) :
    ENNReal.ofReal (1 - γ) • gaussianReal 0 1 + ENNReal.ofReal γ • gaussianReal a 1 =
      (gaussianReal 0 1).withDensity fun z => ENNReal.ofReal (mix γ a z) := by
  rw [← gaussianReal_withDensity_lik a, ← withDensity_smul _
    (lik_continuous a).measurable.ennreal_ofReal]
  have h1 : ENNReal.ofReal (1 - γ) • gaussianReal 0 1
      = (gaussianReal 0 1).withDensity fun _ => ENNReal.ofReal (1 - γ) := by
    rw [withDensity_const]
  rw [h1, ← withDensity_add_left measurable_const]
  congr 1
  ext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mix]
  rw [← ENNReal.ofReal_mul hγ.1, ← ENNReal.ofReal_add (by linarith [hγ.2])
    (mul_nonneg hγ.1 (lik_pos a z).le)]

/-- The product of measures with densities has the product density. -/
theorem pi_withDensity {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1) :
    Measure.pi (fun _ : Fin k => μ.withDensity fun x => ENNReal.ofReal (f x)) =
      (Measure.pi fun _ : Fin k => μ).withDensity fun x => ENNReal.ofReal (∏ i, f (x i)) := by
  have hp : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf0), h1]
    simp
  refine Measure.pi_eq fun s hs => ?_
  have hset : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  have hind : ∀ i, Integrable ((s i).indicator f) μ := fun i => hf.indicator (hs i)
  have hprod : Integrable (fun x : Fin k → ℝ => ∏ i, (s i).indicator f (x i))
      (Measure.pi fun _ : Fin k => μ) := Integrable.fintype_prod hind
  have h2 : ∀ x : Fin k → ℝ, (univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, f (x i))) x
      = ENNReal.ofReal (∏ i, (s i).indicator f (x i)) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) f).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f), ENNReal.ofReal_zero]
  rw [withDensity_apply _ hset, ← lintegral_indicator hset]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (Filter.Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => indicator_nonneg (fun y _ => hf0 y) _),
    integral_fintype_prod_eq_prod (fun i => (s i).indicator f),
    ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun y => indicator_nonneg (fun z _ => hf0 z) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Filter.Eventually.of_forall hf0)]

/-! ### Rescaling -/

/-- Division by `σ` on the line. -/
noncomputable def rescale {σ : ℝ} (hσ : σ ≠ 0) : ℝ ≃ᵐ ℝ :=
  (MeasurableEquiv.mulLeft₀ σ hσ).symm

theorem rescale_gaussian {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (gaussian μ σ).map (rescale hσ.ne') = gaussianReal (μ / σ) 1 := by
  have h : (rescale hσ.ne' : ℝ → ℝ) = fun x => x / σ := by
    ext x
    simp [rescale, div_eq_inv_mul]
  have hv : (σ ^ 2).toNNReal ≠ 0 := by simp [hσ.ne']
  rw [h, gaussian, gaussianReal_map_div_const]
  congr 1
  ext
  have hm : max (σ ^ 2) 0 = σ ^ 2 := max_eq_left (sq_nonneg σ)
  simp [hm, hσ.ne']

theorem rescale_subsampled {γ σ : ℝ} (hσ : 0 < σ) :
    (subsampled γ σ).map (rescale hσ.ne') =
      ENNReal.ofReal (1 - γ) • gaussianReal 0 1 + ENNReal.ofReal γ • gaussianReal (1 / σ) 1 := by
  unfold subsampled
  rw [Measure.map_add _ _ (rescale hσ.ne').measurable, Measure.map_smul, Measure.map_smul,
    rescale_gaussian hσ, rescale_gaussian hσ, zero_div]

theorem hockeyStick_power_map (e : ℝ ≃ᵐ ℝ) (k : ℕ) (α : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hockeyStick α (power k (μ.map e)) (power k (ν.map e))
      = hockeyStick α (power k μ) (power k ν) := by
  let E : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) := MeasurableEquiv.piCongrRight fun _ => e
  have hm : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (power k μ).map E = power k (μ.map e) := by
    intro μ _
    have : IsProbabilityMeasure (μ.map e) :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    exact (measurePreserving_pi (fun _ : Fin k => μ) (fun _ : Fin k => μ.map e)
      fun _ => ⟨e.measurable, rfl⟩).map_eq
  rw [← hm μ inferInstance, ← hm ν inferInstance, hockeyStick_map]

/-! ### The curves -/

section curves

variable {Ω : Type*} [MeasurableSpace Ω]

theorem hockeyStick_withDensity_left {α : ℝ} (hα : 0 ≤ α) (ν : Measure Ω) [IsFiniteMeasure ν]
    {X : Ω → ℝ} (hX : Integrable X ν) (hX0 : 0 ≤ X) (hXm : Measurable X) :
    hockeyStick α (ν.withDensity fun x => ENNReal.ofReal (X x)) ν = ∫ x, max (X x - α) 0 ∂ν := by
  have h := hockeyStick_withDensity hα ν (g := fun _ => 1) hX (integrable_const _) hX0
    (fun _ => zero_le_one) hXm measurable_const
  simpa using h

theorem hockeyStick_withDensity_right {α : ℝ} (hα : 0 ≤ α) (ν : Measure Ω) [IsFiniteMeasure ν]
    {X : Ω → ℝ} (hX : Integrable X ν) (hX0 : 0 ≤ X) (hXm : Measurable X) :
    hockeyStick α ν (ν.withDensity fun x => ENNReal.ofReal (X x))
      = ∫ x, max (1 - α * X x) 0 ∂ν := by
  have h := hockeyStick_withDensity hα ν (f := fun _ => 1) (integrable_const _) hX
    (fun _ => zero_le_one) hX0 measurable_const hXm
  simpa using h

end curves

theorem power_mixture {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (a : ℝ) (k : ℕ) :
    power k (ENNReal.ofReal (1 - γ) • gaussianReal 0 1 + ENNReal.ofReal γ • gaussianReal a 1) =
      (stdPow k).withDensity fun x => ENNReal.ofReal (prodLik γ a k x) := by
  rw [mixture_eq_withDensity hγ]
  exact pi_withDensity _ (integrable_mix γ a) (mix_nonneg hγ a) (integral_mix γ a)

theorem deltaRemove_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ∈ Icc (0 : ℝ) 1) (k : ℕ) (ε : ℝ) :
    deltaRemove σ γ k ε
      = ∫ x, max (prodLik γ (1 / σ) k x - Real.exp ε) 0 ∂stdPow k := by
  have := isProbabilityMeasure_subsampled hγ σ
  unfold deltaRemove
  rw [← hockeyStick_power_map (rescale hσ.ne'), rescale_subsampled hσ, rescale_gaussian hσ,
    zero_div, power_mixture hγ]
  change hockeyStick _ _ (stdPow k) = _
  exact hockeyStick_withDensity_left (Real.exp_pos ε).le _ (integrable_prodLik γ _ k)
    (prodLik_nonneg hγ _ k) (prodLik_continuous γ _ k).measurable

theorem deltaAdd_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ∈ Icc (0 : ℝ) 1) (k : ℕ) (ε : ℝ) :
    deltaAdd σ γ k ε
      = ∫ x, max (1 - Real.exp ε * prodLik γ (1 / σ) k x) 0 ∂stdPow k := by
  have := isProbabilityMeasure_subsampled hγ σ
  unfold deltaAdd
  rw [← hockeyStick_power_map (rescale hσ.ne'), rescale_subsampled hσ, rescale_gaussian hσ,
    zero_div, power_mixture hγ]
  change hockeyStick _ (stdPow k) _ = _
  exact hockeyStick_withDensity_right (Real.exp_pos ε).le _ (integrable_prodLik γ _ k)
    (prodLik_nonneg hγ _ k) (prodLik_continuous γ _ k).measurable

theorem hockeyStick_lik_left {α : ℝ} (hα : 0 ≤ α) (a : ℝ) :
    hockeyStick α (gaussianReal a 1) (gaussianReal 0 1)
      = ∫ z, max (lik a z - α) 0 ∂gaussianReal 0 1 := by
  rw [← gaussianReal_withDensity_lik a]
  exact hockeyStick_withDensity_left hα _ (integrable_lik a) (fun z => (lik_pos a z).le)
    (lik_continuous a).measurable

theorem hockeyStick_lik_right {α : ℝ} (hα : 0 ≤ α) (a : ℝ) :
    hockeyStick α (gaussianReal 0 1) (gaussianReal a 1)
      = ∫ z, max (1 - α * lik a z) 0 ∂gaussianReal 0 1 := by
  rw [← gaussianReal_withDensity_lik a]
  exact hockeyStick_withDensity_right hα _ (integrable_lik a) (fun z => (lik_pos a z).le)
    (lik_continuous a).measurable

/-- The Gaussian pair is symmetric at every order. -/
theorem lik_symm {α : ℝ} (hα : 0 ≤ α) (a : ℝ) :
    ∫ z, max (lik a z - α) 0 ∂gaussianReal 0 1
      = ∫ z, max (1 - α * lik a z) 0 ∂gaussianReal 0 1 := by
  rw [← hockeyStick_lik_left hα, ← hockeyStick_lik_right hα]
  have h := hockeyStick_map (MeasurableEquiv.subLeft a) α (gaussianReal a 1) (gaussianReal 0 1)
  have hm : ∀ μ : ℝ, (gaussianReal μ 1).map (MeasurableEquiv.subLeft a) = gaussianReal (a - μ) 1 :=
    fun μ => gaussianReal_map_const_sub (μ := μ) (v := 1) a
  rw [hm, hm, sub_self, sub_zero] at h
  exact h.symm

theorem deltaD_eq_integral {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    deltaD σ ε = ∫ z, max (lik (1 / σ) z - Real.exp ε) 0 ∂gaussianReal 0 1 := by
  rw [deltaD_eq, ← hockeyStick_map (rescale hσ.ne'), rescale_gaussian hσ, rescale_gaussian hσ,
    zero_div]
  exact hockeyStick_lik_left (Real.exp_pos ε).le _

end SubsampledGaussian
