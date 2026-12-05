import SubsampledGaussian.Statement

/-!
# The definitions on model cases

The hockey-stick divergence is a bounded supremum and agrees with the integral of the positive part
of the density; the pairs are pairs of probability measures; curves are antitone; the pair
`(N(1, σ²), N(0, σ²))` is symmetric; `T = 1` and `k = 1`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SubsampledGaussian

/-! ### Probability measures -/

instance (μ σ : ℝ) : IsProbabilityMeasure (gaussian μ σ) := by
  unfold gaussian; infer_instance

theorem isProbabilityMeasure_subsampled {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (σ : ℝ) :
    IsProbabilityMeasure (subsampled γ σ) := by
  constructor
  simp only [subsampled, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hγ.2]) hγ.1]
  simp

theorem isProbabilityMeasure_power (k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (power k μ) := by
  unfold power; infer_instance

instance (γ σ : ℝ) : IsFiniteMeasure (subsampled γ σ) := by
  constructor
  simp [subsampled, ENNReal.add_lt_top]

theorem subsampled_zero (σ : ℝ) : subsampled 0 σ = gaussian 0 σ := by
  simp [subsampled]

theorem subsampled_one (σ : ℝ) : subsampled 1 σ = gaussian 1 σ := by
  simp [subsampled]

theorem subsampled_real {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (σ : ℝ) (E : Set ℝ) :
    (subsampled γ σ).real E = (1 - γ) * (gaussian 0 σ).real E + γ * (gaussian 1 σ).real E := by
  unfold subsampled
  rw [measureReal_add_apply (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
    measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by linarith [hγ.2]),
    ENNReal.toReal_ofReal hγ.1]

/-! ### The hockey-stick divergence -/

section HockeyStick

variable {Ω : Type*} [MeasurableSpace Ω]

theorem term_le {α : ℝ} (hα : 0 ≤ α) (P Q : Measure Ω) [IsFiniteMeasure P] (E : Set Ω) :
    P.real E - α * Q.real E ≤ P.real Set.univ := by
  have := mul_nonneg hα (measureReal_nonneg (μ := Q) (s := E))
  linarith [measureReal_mono (μ := P) (Set.subset_univ E)]

/-- The supremum is over a bounded set. -/
theorem bddAbove_hockeyStick {α : ℝ} (hα : 0 ≤ α) (P Q : Measure Ω) [IsFiniteMeasure P] :
    BddAbove (Set.range fun E : {E : Set Ω // MeasurableSet E} => P.real E - α * Q.real E) :=
  ⟨P.real Set.univ, by rintro _ ⟨E, rfl⟩; exact term_le hα P Q E⟩

theorem le_hockeyStick {α : ℝ} (hα : 0 ≤ α) (P Q : Measure Ω) [IsFiniteMeasure P] {E : Set Ω}
    (hE : MeasurableSet E) : P.real E - α * Q.real E ≤ hockeyStick α P Q :=
  le_ciSup (bddAbove_hockeyStick hα P Q) (⟨E, hE⟩ : {E : Set Ω // MeasurableSet E})

theorem hockeyStick_le {α c : ℝ} (P Q : Measure Ω)
    (h : ∀ E : Set Ω, MeasurableSet E → P.real E - α * Q.real E ≤ c) : hockeyStick α P Q ≤ c :=
  have : Nonempty {E : Set Ω // MeasurableSet E} := ⟨⟨∅, .empty⟩⟩
  ciSup_le fun E => h E.1 E.2

theorem hockeyStick_nonneg {α : ℝ} (hα : 0 ≤ α) (P Q : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ hockeyStick α P Q := by
  simpa using le_hockeyStick hα P Q MeasurableSet.empty

theorem hockeyStick_le_one {α : ℝ} (hα : 0 ≤ α) (P Q : Measure Ω) [IsProbabilityMeasure P] :
    hockeyStick α P Q ≤ 1 :=
  hockeyStick_le P Q fun E _ => by simpa using term_le hα P Q E

/-- `D_α(P ‖ Q)` is antitone in `α`. -/
theorem hockeyStick_anti {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (P Q : Measure Ω)
    [IsFiniteMeasure P] : hockeyStick β P Q ≤ hockeyStick α P Q :=
  hockeyStick_le P Q fun E hE => by
    have := mul_le_mul_of_nonneg_right hαβ (measureReal_nonneg (μ := Q) (s := E))
    linarith [le_hockeyStick hα P Q hE]

/-- A curve is antitone in `ε`. -/
theorem profile_antitone (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Antitone (profile P Q) := fun _ _ h =>
  max_le_max (hockeyStick_anti (Real.exp_pos _).le (Real.exp_le_exp.mpr h) P Q)
    (hockeyStick_anti (Real.exp_pos _).le (Real.exp_le_exp.mpr h) Q P)

/-- The divergence is invariant under a measurable isomorphism. -/
theorem hockeyStick_map {Ω' : Type*} [MeasurableSpace Ω'] (e : Ω ≃ᵐ Ω') (α : ℝ)
    (P Q : Measure Ω) : hockeyStick α (P.map e) (Q.map e) = hockeyStick α P Q := by
  unfold hockeyStick
  refine Equiv.iSup_congr ⟨fun E => ⟨e ⁻¹' E.1, e.measurable E.2⟩,
    fun E => ⟨e.symm ⁻¹' E.1, e.symm.measurable E.2⟩, fun E => ?_, fun E => ?_⟩ fun E => ?_
  · ext x; simp
  · ext x; simp
  · simp only [Equiv.coe_fn_mk]
    rw [map_measureReal_apply e.measurable E.2, map_measureReal_apply e.measurable E.2]

/-- The supremum is attained on the set where one density dominates. -/
theorem hockeyStick_withDensity_set {α : ℝ} (hα : 0 ≤ α) (ν : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hfm : Measurable f) (hgm : Measurable g) :
    hockeyStick α (ν.withDensity fun x => ENNReal.ofReal (f x))
        (ν.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, max (f x - α * g x) 0 ∂ν ∧
      hockeyStick α (ν.withDensity fun x => ENNReal.ofReal (f x))
        (ν.withDensity fun x => ENNReal.ofReal (g x)) =
        (ν.withDensity fun x => ENNReal.ofReal (f x)).real {x | 0 ≤ f x - α * g x}
          - α * (ν.withDensity fun x => ENNReal.ofReal (g x)).real {x | 0 ≤ f x - α * g x} := by
  have real_eq : ∀ {h : Ω → ℝ}, Integrable h ν → 0 ≤ h → ∀ E : Set Ω, MeasurableSet E →
      (ν.withDensity fun x => ENNReal.ofReal (h x)).real E = ∫ x in E, h x ∂ν := by
    intro h hh h0 E hE
    rw [measureReal_def, withDensity_apply _ hE,
      ← ofReal_integral_eq_lintegral_ofReal hh.integrableOn (ae_of_all _ h0),
      ENNReal.toReal_ofReal (integral_nonneg fun x => h0 x)]
  have : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  have hint : Integrable (fun x => f x - α * g x) ν := hf.sub (hg.const_mul α)
  have term : ∀ E : Set Ω, MeasurableSet E →
      (ν.withDensity fun x => ENNReal.ofReal (f x)).real E
        - α * (ν.withDensity fun x => ENNReal.ofReal (g x)).real E
        = ∫ x in E, (f x - α * g x) ∂ν := by
    intro E hE
    rw [real_eq hf hf0 E hE, real_eq hg hg0 E hE, ← integral_const_mul,
      ← integral_sub hf.integrableOn (hg.const_mul α).integrableOn]
  have hE : MeasurableSet {x | 0 ≤ f x - α * g x} :=
    measurableSet_le measurable_const (hfm.sub (hgm.const_mul α))
  have hval : ∫ x in {x | 0 ≤ f x - α * g x}, (f x - α * g x) ∂ν
      = ∫ x, max (f x - α * g x) 0 ∂ν := by
    rw [← integral_indicator hE]
    congr 1
    ext x
    by_cases hx : 0 ≤ f x - α * g x
    · rw [Set.indicator_of_mem (by exact hx), max_eq_left hx]
    · rw [Set.indicator_of_notMem (by exact hx), max_eq_right (le_of_not_ge hx)]
  have key : hockeyStick α (ν.withDensity fun x => ENNReal.ofReal (f x))
      (ν.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, max (f x - α * g x) 0 ∂ν := by
    apply le_antisymm
    · refine hockeyStick_le _ _ fun E hE => ?_
      rw [term E hE]
      calc ∫ x in E, (f x - α * g x) ∂ν ≤ ∫ x in E, max (f x - α * g x) 0 ∂ν :=
            integral_mono hint.integrableOn hint.pos_part.integrableOn fun x => le_max_left _ _
        _ ≤ ∫ x, max (f x - α * g x) 0 ∂ν :=
            setIntegral_le_integral hint.pos_part (ae_of_all _ fun x => le_max_right _ _)
    · refine le_trans (le_of_eq ?_) (le_hockeyStick hα _ _ hE)
      rw [term _ hE, hval]
  exact ⟨key, by rw [key, term _ hE, hval]⟩

/-- The supremum over sets is the integral of the positive part, for two densities over one
measure. -/
theorem hockeyStick_withDensity {α : ℝ} (hα : 0 ≤ α) (ν : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hfm : Measurable f) (hgm : Measurable g) :
    hockeyStick α (ν.withDensity fun x => ENNReal.ofReal (f x))
      (ν.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, max (f x - α * g x) 0 ∂ν :=
  (hockeyStick_withDensity_set hα ν hf hg hf0 hg0 hfm hgm).1

/-- The second definition of the sources, `H_α(P ‖ Q) = E_Q max {dP/dQ - α, 0}`, is the supremum. -/
theorem hockeyStick_eq_integral_rnDeriv {α : ℝ} (hα : 0 ≤ α) (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    hockeyStick α P Q = ∫ x, max ((P.rnDeriv Q x).toReal - α) 0 ∂Q := by
  have key := hockeyStick_withDensity hα Q (f := fun x => (P.rnDeriv Q x).toReal) (g := fun _ => 1)
    Measure.integrable_toReal_rnDeriv (integrable_const _) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => zero_le_one) (Measure.measurable_rnDeriv P Q).ennreal_toReal measurable_const
  have h1 : Q.withDensity (fun x => ENNReal.ofReal (P.rnDeriv Q x).toReal) = P := by
    rw [← Measure.withDensity_rnDeriv_eq P Q hPQ]
    refine withDensity_congr_ae ?_
    rw [Measure.withDensity_rnDeriv_eq P Q hPQ]
    filter_upwards [Measure.rnDeriv_lt_top P Q] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have h2 : Q.withDensity (fun _ => ENNReal.ofReal 1) = Q := by simp
  rw [h1, h2] at key
  simpa using key

/-- At `α = 1` the divergence of probability measures is symmetric (total variation). -/
theorem hockeyStick_one_comm (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hockeyStick 1 P Q = hockeyStick 1 Q P := by
  have key : ∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      hockeyStick 1 P Q ≤ hockeyStick 1 Q P := by
    intro P Q _ _
    refine hockeyStick_le P Q fun E hE => ?_
    have := le_hockeyStick zero_le_one Q P hE.compl
    rw [probReal_compl_eq_one_sub hE, probReal_compl_eq_one_sub hE] at this
    linarith
  exact le_antisymm (key P Q) (key Q P)

end HockeyStick

/-! ### The Gaussian pair -/

theorem gaussian_map_reflect (σ : ℝ) :
    (gaussian 0 σ).map (MeasurableEquiv.subLeft (1 : ℝ)) = gaussian 1 σ ∧
      (gaussian 1 σ).map (MeasurableEquiv.subLeft (1 : ℝ)) = gaussian 0 σ := by
  have h : ∀ μ : ℝ, (gaussian μ σ).map (MeasurableEquiv.subLeft (1 : ℝ)) = gaussian (1 - μ) σ :=
    fun μ => gaussianReal_map_const_sub (μ := μ) (v := (σ ^ 2).toNNReal) 1
  exact ⟨by simpa using h 0, by simpa using h 1⟩

/-- The deterministic pair is symmetric, for every order. -/
theorem hockeyStick_gaussian_comm (α σ : ℝ) :
    hockeyStick α (gaussian 1 σ) (gaussian 0 σ) = hockeyStick α (gaussian 0 σ) (gaussian 1 σ) := by
  have h := hockeyStick_map (MeasurableEquiv.subLeft (1 : ℝ)) α (gaussian 1 σ) (gaussian 0 σ)
  rw [(gaussian_map_reflect σ).1, (gaussian_map_reflect σ).2] at h
  exact h.symm

theorem deltaD_eq (σ ε : ℝ) :
    deltaD σ ε = hockeyStick (Real.exp ε) (gaussian 1 σ) (gaussian 0 σ) := by
  unfold deltaD profile
  rw [← hockeyStick_gaussian_comm, max_self]

/-- `N(μ, σ²)` of a half-line. -/
theorem gaussian_Ici {σ : ℝ} (hσ : 0 < σ) (μ c : ℝ) :
    (gaussian μ σ).real (Set.Ici c) = cdf (gaussianReal 0 1) ((μ - c) / σ) := by
  have hmap : (gaussian μ σ).map (fun x => (μ - x) / σ) = gaussianReal 0 1 := by
    have h : (fun x => (μ - x) / σ) = (fun x : ℝ => x / σ) ∘ fun x => μ - x := rfl
    rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussian, gaussianReal_map_const_sub,
      gaussianReal_map_div_const, sub_self, zero_div]
    congr 1
    have hv : (σ ^ 2).toNNReal ≠ 0 := by simp [hσ.ne']
    have : (NNReal.mk (σ ^ 2) (sq_nonneg _)) = (σ ^ 2).toNNReal := by
      ext; simp [sq_nonneg]
    rw [this, div_self hv]
  rw [cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_Iic]
  rw [div_le_div_iff_of_pos_right hσ]
  constructor <;> intro h <;> linarith

/-- The closed form of the curve of the deterministic pair (Proposition 3.1 of arXiv:2403.17673). -/
theorem deltaD_closed_form {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    deltaD σ ε = cdf (gaussianReal 0 1) (-σ * ε + 1 / (2 * σ))
      - Real.exp ε * cdf (gaussianReal 0 1) (-σ * ε - 1 / (2 * σ)) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by simp [hσ.ne']
  have hcoe : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hg : ∀ μ : ℝ, gaussian μ σ = volume.withDensity
      fun x => ENNReal.ofReal (gaussianPDFReal μ (σ ^ 2).toNNReal x) := fun μ =>
    gaussianReal_of_var_ne_zero μ hv
  have hset : {x | 0 ≤ gaussianPDFReal 1 (σ ^ 2).toNNReal x
      - Real.exp ε * gaussianPDFReal 0 (σ ^ 2).toNNReal x} = Set.Ici (σ ^ 2 * ε + 1 / 2) := by
    ext x
    have hc : 0 < (√(2 * Real.pi * σ ^ 2))⁻¹ := by positivity
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, sub_nonneg, gaussianPDFReal, hcoe]
    rw [mul_left_comm, mul_le_mul_iff_right₀ hc, ← Real.exp_add, Real.exp_le_exp,
      ← sub_nonneg]
    have : -(x - 1) ^ 2 / (2 * σ ^ 2) - (ε + -(x - 0) ^ 2 / (2 * σ ^ 2))
        = (x - (σ ^ 2 * ε + 1 / 2)) / σ ^ 2 := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  have key := (hockeyStick_withDensity_set (Real.exp_pos ε).le volume
    (integrable_gaussianPDFReal 1 (σ ^ 2).toNNReal) (integrable_gaussianPDFReal 0 (σ ^ 2).toNNReal)
    (gaussianPDFReal_nonneg _ _) (gaussianPDFReal_nonneg _ _)
    (measurable_gaussianPDFReal _ _) (measurable_gaussianPDFReal _ _)).2
  rw [hset, ← hg, ← hg, gaussian_Ici hσ, gaussian_Ici hσ] at key
  rw [deltaD_eq, key]
  congr 3
  · field_simp; ring
  · field_simp; ring

/-! ### One step -/

theorem hockeyStick_power_one (α : ℝ) (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν] :
    hockeyStick α (power 1 μ) (power 1 ν) = hockeyStick α μ ν := by
  have hm : ∀ (μ : Measure ℝ) [SigmaFinite μ],
      (power 1 μ).map (MeasurableEquiv.funUnique (Fin 1) ℝ) = μ := by
    intro μ _
    have := (measurePreserving_funUnique μ (Fin 1)).map_eq
    unfold power
    convert this
  have h := hockeyStick_map (MeasurableEquiv.funUnique (Fin 1) ℝ) α (power 1 μ) (power 1 ν)
  rw [hm, hm] at h
  exact h.symm

/-- With one batch the two curves coincide. -/
theorem deltaP_one (σ ε : ℝ) : deltaP σ 1 ε = deltaD σ ε := by
  unfold deltaP deltaD profile
  rw [hockeyStick_power_one, hockeyStick_power_one]
  simp [subsampled_one]

/-- Hence `T > 1` is necessary in Conjecture 4.3. -/
theorem not_separates_one (σ ε₀ ε₁ : ℝ) : ¬ Separates σ 1 ε₀ ε₁ := fun h => by
  have := h.2 (ε₁ + 1) (by linarith)
  rw [deltaP_one] at this
  exact lt_irrefl _ this

/-- The one-dimensional remove curve against the add curve, every order `α ≥ 1`. -/
theorem hockeyStick_subsampled_le {γ α : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hα : 1 ≤ α) (σ : ℝ) :
    hockeyStick α (gaussian 0 σ) (subsampled γ σ)
      ≤ hockeyStick α (subsampled γ σ) (gaussian 0 σ) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  rcases hγ.1.eq_or_lt with h0 | h0
  · rw [← h0, subsampled_zero]
  rcases le_or_gt (1 - α * (1 - γ)) 0 with hd | hd
  · refine (hockeyStick_le _ _ fun E _ => ?_).trans (hockeyStick_nonneg hα0 _ _)
    rw [subsampled_real hγ]
    have h1 := measureReal_nonneg (μ := gaussian 0 σ) (s := E)
    have h2 := measureReal_nonneg (μ := gaussian 1 σ) (s := E)
    nlinarith [mul_nonneg (mul_nonneg hα0 h0.le) h2]
  -- orders of the two Gaussian divergences
  set β := (α - (1 - γ)) / γ with hβ
  set β' := α * γ / (1 - α * (1 - γ)) with hβ'
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) h0.le
  have hββ' : β ≤ β' := by
    rw [hβ, hβ', div_le_div_iff₀ h0 hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ.2) (sq_nonneg (α - 1))]
  have hG : 0 ≤ hockeyStick β (gaussian 1 σ) (gaussian 0 σ) := hockeyStick_nonneg hβ0 _ _
  calc hockeyStick α (gaussian 0 σ) (subsampled γ σ)
      ≤ (1 - α * (1 - γ)) * hockeyStick β (gaussian 1 σ) (gaussian 0 σ) := by
        refine hockeyStick_le _ _ fun E hE => ?_
        have h1 := (le_hockeyStick (hβ0.trans hββ') (gaussian 0 σ) (gaussian 1 σ) hE).trans
          ((hockeyStick_gaussian_comm β' σ).symm.le.trans
            (hockeyStick_anti hβ0 hββ' (gaussian 1 σ) (gaussian 0 σ)))
        have h2 := mul_le_mul_of_nonneg_left h1 hd.le
        have h3 : (1 - α * (1 - γ)) * β' = α * γ := by rw [hβ']; field_simp
        rw [subsampled_real hγ]
        calc _ = (1 - α * (1 - γ)) * (gaussian 0 σ).real E - α * γ * (gaussian 1 σ).real E := by
              ring
          _ = (1 - α * (1 - γ)) * ((gaussian 0 σ).real E - β' * (gaussian 1 σ).real E) := by
              rw [← h3]; ring
          _ ≤ _ := h2
    _ ≤ γ * hockeyStick β (gaussian 1 σ) (gaussian 0 σ) := by
        refine mul_le_mul_of_nonneg_right ?_ hG
        nlinarith [hγ.2]
    _ ≤ hockeyStick α (subsampled γ σ) (gaussian 0 σ) := by
        have h3 : γ * β = α - (1 - γ) := by rw [hβ]; field_simp
        have : Nonempty {E : Set ℝ // MeasurableSet E} := ⟨⟨∅, .empty⟩⟩
        rw [hockeyStick, Real.mul_iSup_of_nonneg h0.le]
        refine ciSup_le fun E => ?_
        refine le_trans (le_of_eq ?_) (le_hockeyStick hα0 (subsampled γ σ) (gaussian 0 σ) E.2)
        rw [subsampled_real hγ, mul_sub, ← mul_assoc, h3]
        ring

/-- Conjecture 12 for `k = 1`. -/
theorem addRemove_one (σ : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    deltaAddRemove σ γ 1 ε = deltaRemove σ γ 1 ε ∧ deltaRemove σ γ 1 ε ≥ deltaAdd σ γ 1 ε := by
  have h : deltaAdd σ γ 1 ε ≤ deltaRemove σ γ 1 ε := by
    unfold deltaAdd deltaRemove
    rw [hockeyStick_power_one, hockeyStick_power_one]
    exact hockeyStick_subsampled_le hγ (Real.one_le_exp hε) σ
  exact ⟨max_eq_right h, h⟩

/-! ### Degenerate parameters -/

/-- `γ = 0`: both curves are equal. -/
theorem deltaAdd_gamma_zero (σ : ℝ) (k : ℕ) (ε : ℝ) :
    deltaAdd σ 0 k ε = deltaRemove σ 0 k ε := by
  simp [deltaAdd, deltaRemove, subsampled_zero]

/-- `γ = 1`: both curves are equal. -/
theorem deltaAdd_gamma_one (σ : ℝ) (k : ℕ) (ε : ℝ) :
    deltaAdd σ 1 k ε = deltaRemove σ 1 k ε := by
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.subLeft (1 : ℝ)
  have hmap : ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.map (MeasurableEquiv.subLeft (1 : ℝ)) = ν → (power k μ).map e = power k ν := by
    intro μ ν _ _ h
    exact (measurePreserving_pi (fun _ : Fin k => μ) (fun _ : Fin k => ν)
      fun _ => ⟨(MeasurableEquiv.subLeft (1 : ℝ)).measurable, h⟩).map_eq
  have h := hockeyStick_map e (Real.exp ε) (power k (gaussian 0 σ)) (power k (gaussian 1 σ))
  rw [hmap _ _ inferInstance inferInstance (gaussian_map_reflect σ).1,
    hmap _ _ inferInstance inferInstance (gaussian_map_reflect σ).2] at h
  simpa [deltaAdd, deltaRemove, subsampled_one] using h.symm

/-- `ε = 0`: both curves are the total variation distance. -/
theorem deltaAdd_eps_zero (σ : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    deltaAdd σ γ k 0 = deltaRemove σ γ k 0 := by
  have := isProbabilityMeasure_subsampled hγ σ
  have := isProbabilityMeasure_power k (subsampled γ σ)
  have := isProbabilityMeasure_power k (gaussian 0 σ)
  simp only [deltaAdd, deltaRemove, Real.exp_zero]
  exact hockeyStick_one_comm _ _

/-- The sampling rate of one epoch is a probability. -/
theorem rate_mem {T : ℕ} (hT : 1 < T) : 1 / (T : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 : ℝ) < T := by exact_mod_cast hT
  exact ⟨by positivity, (div_le_one (by positivity)).mpr h.le⟩

/-! ### Parameters satisfying the conditions of the statements -/

theorem crossing_parameters : ∃ σ : ℝ, ∃ _ : 0 < σ, ∃ T : ℕ, ∃ _ : 1 < T, True :=
  ⟨1, one_pos, 2, one_lt_two, trivial⟩

theorem addRemove_parameters : ∃ σ : ℝ, ∃ _ : 0 < σ, ∃ k : ℕ, ∃ _ : 0 < k, ∃ γ : ℝ,
    ∃ _ : γ ∈ Set.Icc (0 : ℝ) 1, ∃ ε : ℝ, ∃ _ : 0 ≤ ε, True :=
  ⟨1, one_pos, 2, two_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_le_one, trivial⟩

end SubsampledGaussian
