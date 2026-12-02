import SwitchedRealization.Model

open scoped Matrix.Norms.Operator
open Matrix MeasureTheory Set

namespace SwitchedRealization

noncomputable section

private def evolve {n : ℕ} (m : Mode n) (d : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (d • m.A)

private theorem evolve_add {n : ℕ} (m : Mode n) (x y : ℝ) :
    evolve m (x + y) = evolve m x * evolve m y := by
  simp only [evolve, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl m.A).smul_left x).smul_right y)

private theorem continuous_evolve {n : ℕ} (m : Mode n) :
    Continuous (evolve m) := by
  unfold evolve
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private theorem continuous_kernel {n : ℕ} (m : Mode n) (t : ℝ) :
    Continuous (fun r => evolve m (t - r) *ᵥ m.B) := by
  have h := (continuous_evolve m).comp (continuous_const.sub continuous_id :
    Continuous (fun r : ℝ => t - r))
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp
    ((continuous_apply i).comp h)).mul continuous_const)

private theorem interval_integrable_kernel {n : ℕ} (m : Mode n) (t a b : ℝ)
    (hab : a ≤ b) (u : ℝ → ℝ) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun r => u r • (evolve m (t - r) *ᵥ m.B)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hu ⊢
  have hc := continuous_kernel m t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  exact hu.smul_bdd C hc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hC r (Ioc_subset_Icc_self hr))

private theorem evolve_decompose {n : ℕ} (m : Mode n) (c t r : ℝ) :
    evolve m (t - r) = evolve m (t - c) * evolve m (c - r) := by
  rw [← evolve_add]
  congr 1
  ring

private theorem integral_eq_const {u : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b)
    (h : ∀ r ∈ Ioo a b, u r = v) :
    inputIntegral u a b = (b - a) * v := by
  unfold inputIntegral
  rw [intervalIntegral.integral_congr_Ioo_of_le hab h]
  simp

private theorem flow_after_cut {n : ℕ} (m : Mode n) (a c t : ℝ)
    (hac : a ≤ c) (hct : c ≤ t) (x : State n) (u : ℝ → ℝ)
    (hui : IntervalIntegrable u volume a c) (huz : ∀ r ∈ Ioc c t, u r = 0) :
    m.flow a t x u = evolve m (t - c) *ᵥ m.flow a c x u := by
  let E := evolve m (t - c)
  let L : State n →L[ℝ] State n := E.mulVecLin.toContinuousLinearMap
  have hL (v : State n) : L v = E *ᵥ v := rfl
  have hz : (∫ r in c..t, u r • (evolve m (t - r) *ᵥ m.B)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hct
      (show (Ioo c t).EqOn (fun r => u r • (evolve m (t - r) *ᵥ m.B)) (fun _ => 0) from
        fun r hr => by simp [huz r (Ioo_subset_Ioc_self hr)])]
    simp
  have hi : IntervalIntegrable (fun r => u r • (evolve m (t - r) *ᵥ m.B)) volume c t :=
    (intervalIntegrable_const (c := (0 : State n))).congr_ae
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr => by
        have hrc : r ∈ Ioc c t := by simpa [uIoc_of_le hct] using hr
        simp [huz r hrc])
  change evolve m (t - a) *ᵥ x + (∫ r in a..t, u r • (evolve m (t - r) *ᵥ m.B)) =
    E *ᵥ (evolve m (c - a) *ᵥ x + ∫ r in a..c, u r • (evolve m (c - r) *ᵥ m.B))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (interval_integrable_kernel m t a c hac u hui) hi, hz, add_zero, mulVec_add,
    evolve_decompose m c t a, ← mulVec_mulVec]
  congr 1
  rw [← hL, ← L.intervalIntegral_comp_comm (interval_integrable_kernel m c a c hac u hui)]
  apply intervalIntegral.integral_congr
  intro r _
  change u r • (evolve m (t - r) *ᵥ m.B) = L (u r • (evolve m (c - r) *ᵥ m.B))
  rw [evolve_decompose m c t r, hL, mulVec_smul, mulVec_mulVec]

private def pulse (a b v : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => v)

private theorem pulse_integrable (a b v : ℝ) : Integrable (pulse a b v) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)

private theorem pulse_on {a b v r : ℝ} (h : r ∈ Ioc a b) : pulse a b v r = v :=
  indicator_of_mem h _

private theorem pulse_off {a b v r : ℝ} (h : r ∉ Ioc a b) : pulse a b v r = 0 :=
  indicator_of_notMem h _

private theorem pulse_value {a b v : ℝ} (h : a < b) :
    inputIntegral (pulse a b (v / (b - a))) a b = v := by
  rw [integral_eq_const h.le (fun _ hr => pulse_on (Ioo_subset_Ioc_self hr))]
  field_simp [ne_of_gt (sub_pos.mpr h)]

private def past (s : Signal) (c a b : ℝ) : ℝ → ℝ :=
  pulse s.t₀ s.s₁ (a / (s.s₁ - s.t₀)) + pulse s.s₁ c ((b - a) / (c - s.s₁))

private theorem past_integrable (s : Signal) (c a b : ℝ) :
    Integrable (past s c a b) :=
  (pulse_integrable _ _ _).add (pulse_integrable _ _ _)

private theorem past_first (s : Signal) (c a b : ℝ) :
    inputIntegral (past s c a b) s.t₀ s.s₁ = a := by
  rw [integral_eq_const s.first.le (v := a / (s.s₁ - s.t₀))]
  · field_simp [ne_of_gt (sub_pos.mpr s.first)]
  · intro r hr
    change pulse _ _ _ r + pulse _ _ _ r = _
    rw [pulse_on (Ioo_subset_Ioc_self hr), pulse_off (fun h => not_lt_of_ge hr.2.le h.1),
      add_zero]

private theorem past_second (s : Signal) {c : ℝ} (hc : s.s₁ < c) (a b : ℝ) :
    inputIntegral (past s c a b) s.s₁ c = b - a := by
  rw [integral_eq_const hc.le (v := (b - a) / (c - s.s₁))]
  · field_simp [ne_of_gt (sub_pos.mpr hc)]
  · intro r hr
    change pulse _ _ _ r + pulse _ _ _ r = _
    rw [pulse_off (fun h => not_le_of_gt hr.1 h.2), pulse_on (Ioo_subset_Ioc_self hr),
      zero_add]

private theorem past_off (s : Signal) {c : ℝ} (hc : s.s₁ ≤ c) (a b : ℝ)
    {r : ℝ} (hr : c < r) : past s c a b r = 0 := by
  change pulse _ _ _ r + pulse _ _ _ r = _
  rw [pulse_off (fun h => not_le_of_gt (lt_of_le_of_lt hc hr) h.2),
    pulse_off (fun h => not_le_of_gt hr h.2), add_zero]

private theorem inputIntegral_add {u : ℝ → ℝ} (hu : Integrable u) (a b c : ℝ) :
    inputIntegral u a b + inputIntegral u b c = inputIntegral u a c :=
  intervalIntegral.integral_add_adjacent_intervals hu.intervalIntegrable hu.intervalIntegrable

variable {n₀ n₁ n₂ : ℕ}

private def readout {n : ℕ} (m : Mode n) : State n →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ m.C

private def future (S : System n₀ n₁ n₂) (s : Signal) (c t v : ℝ) :
    State n₁ →ₗ[ℝ] ℝ × ℝ :=
  ((readout S.mode₁).comp (evolve S.mode₁ (t - c)).mulVecLin).prod
    ((readout S.mode₂).comp ((evolve S.mode₂ (v - s.s₂)).mulVecLin.comp
      (S.J₂.mulVecLin.comp (evolve S.mode₁ (s.s₂ - c)).mulVecLin)))

private theorem future_factors (S : System n₀ n₁ n₂) (s : Signal)
    (u : ℝ → ℝ) (hu : Integrable u) {c t v : ℝ}
    (hc : s.s₁ ≤ c) (ht : c ≤ t) (ht' : t ≤ s.s₂) (hv : s.s₂ ≤ v)
    (hz : ∀ r, c < r → u r = 0) :
    future S s c t v (S.x₁ s u c) = (S.y₁ s u t, S.y₂ s u v) := by
  have hc' := hc.trans (le_refl c)
  have hx₁ (r : ℝ) (hr : c ≤ r) :
      S.x₁ s u r = evolve S.mode₁ (r - c) *ᵥ S.x₁ s u c :=
    flow_after_cut S.mode₁ s.s₁ c r hc' hr _ u hu.intervalIntegrable
      (fun x hx => hz x hx.1)
  have hx₂ : S.x₂ s u v = evolve S.mode₂ (v - s.s₂) *ᵥ (S.J₂ *ᵥ S.x₁ s u s.s₂) := by
    have hz' : (∫ r in s.s₂..v, u r • (evolve S.mode₂ (v - r) *ᵥ S.mode₂.B)) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hv
        (show (Ioo s.s₂ v).EqOn (fun r => u r • (evolve S.mode₂ (v - r) *ᵥ S.mode₂.B))
          (fun _ => 0) from fun r hr => by simp [hz r (lt_of_le_of_lt (ht.trans ht') hr.1)])]
      simp
    change _ + (∫ r in s.s₂..v, u r • (evolve S.mode₂ (v - r) *ᵥ S.mode₂.B)) = _
    rw [hz', add_zero]
    rfl
  rw [System.y₁, System.y₂, hx₂, hx₁ t ht, hx₁ s.s₂ (ht.trans ht')]
  rfl

/-- Any realization needs two middle coordinates when the fixed dwell has nonzero cosine. -/
theorem middle_lower_bound (S : System n₀ n₁ n₂) (s : Signal) (hS : Realizes S s)
    (hcos : s.cosine ≠ 0) : 2 ≤ n₁ := by
  let c := (s.s₁ + s.s₂) / 2
  let t := (c + s.s₂) / 2
  let v := (s.s₂ + s.t_f) / 2
  have hsc : s.s₁ < c := by dsimp [c]; linarith [s.middle]
  have hct : c < t := by dsimp [t, c]; linarith [s.middle]
  have hts : t < s.s₂ := by dsimp [t, c]; linarith [s.middle]
  have hsv : s.s₂ < v := by dsimp [v]; linarith [s.last]
  have hvf : v < s.t_f := by dsimp [v]; linarith [s.last]
  have hts' := hsc.trans hct
  have hs₀ := s.first.trans hts'
  have ht_f := hts.trans s.last
  have hSurj : Function.Surjective (future S s c t v) := by
    rintro ⟨x, y⟩
    let a := (y - x) / s.cosine
    let u := past s c a x
    have hu : Integrable u := past_integrable _ _ _ _
    have hzero (r : ℝ) (hr : c < r) : u r = 0 := past_off s hsc.le a x hr
    have hI₀ : inputIntegral u s.t₀ s.s₁ = a := past_first _ _ _ _
    have hI₁ : inputIntegral u s.s₁ c = x - a := past_second s hsc _ _
    have hI (d : ℝ) (hd : c ≤ d) : inputIntegral u s.s₁ d = x - a := by
      have hz := integral_eq_const hd (v := 0) (fun r hr => hzero r hr.1)
      rw [← inputIntegral_add hu s.s₁ c d, hI₁, hz, mul_zero, add_zero]
    have hI₂ : inputIntegral u s.s₂ v = 0 := by
      rw [integral_eq_const hsv.le (v := 0)
        (fun r hr => hzero r ((hct.trans hts).trans hr.1)), mul_zero]
    refine ⟨S.x₁ s u c, ?_⟩
    rw [future_factors S s u hu hsc.le hct.le hts.le hsv.le hzero]
    have hEq₁ := hS u hu.integrableOn t ⟨hs₀.le, ht_f⟩
    have hEq₂ := hS u hu.integrableOn v ⟨(s.first.trans (s.middle.trans hsv)).le, hvf⟩
    rw [System.output, if_neg hts'.not_gt, if_pos hts, System.output,
      if_neg hts'.not_gt, if_pos hts] at hEq₁
    rw [System.output, if_neg (s.middle.trans hsv).not_gt, if_neg hsv.not_gt,
      System.output, if_neg (s.middle.trans hsv).not_gt, if_neg hsv.not_gt] at hEq₂
    rw [hEq₁, hEq₂, (original_pieces s u t).2.1, (original_pieces s u v).2.2]
    simp only [expected₁, expected₂, hI₀, hI t hct.le, hI s.s₂ (hct.trans hts).le, hI₂]
    congr 1
    · ring
    · dsimp [a]
      field_simp [hcos]
      ring
  have h := LinearMap.finrank_le_finrank_of_surjective hSurj
  simpa [State, Module.finrank_prod, Module.finrank_pi] using h

/-- For each nonempty dwell a localized pulse proves that its state is nonzero-dimensional. -/
theorem positive_profile (S : System n₀ n₁ n₂) (s : Signal) (hS : Realizes S s) :
    1 ≤ n₀ ∧ 1 ≤ n₁ ∧ 1 ≤ n₂ := by
  have hpulse (a b : ℝ) (hab : a < b) :
      inputIntegral (pulse a b (1 / (b - a))) a b = 1 := pulse_value hab
  have hpzero (a b d e w : ℝ) (hde : d ≤ e) (hea : e ≤ a) :
      inputIntegral (pulse a b w) d e = 0 := by
    rw [integral_eq_const hde (v := 0) (fun r hr =>
      pulse_off (fun h => not_lt_of_ge (hr.2.le.trans hea) h.1)), mul_zero]
  let t₀ := (s.t₀ + s.s₁) / 2
  let t₁ := (s.s₁ + s.s₂) / 2
  let t₂ := (s.s₂ + s.t_f) / 2
  have h₀ : s.t₀ < t₀ ∧ t₀ < s.s₁ := by dsimp [t₀]; constructor <;> linarith [s.first]
  have h₁ : s.s₁ < t₁ ∧ t₁ < s.s₂ := by dsimp [t₁]; constructor <;> linarith [s.middle]
  have h₂ : s.s₂ < t₂ ∧ t₂ < s.t_f := by dsimp [t₂]; constructor <;> linarith [s.last]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have h' : n₀ = 0 := by omega
    subst n₀
    let u := pulse s.t₀ t₀ (1 / (t₀ - s.t₀))
    have hu : Integrable u := pulse_integrable _ _ _
    have he := hS u hu.integrableOn t₀ ⟨h₀.1.le, h₀.2.trans (s.middle.trans s.last)⟩
    rw [System.output, if_pos h₀.2, System.output, if_pos h₀.2,
      (original_pieces s u t₀).1] at he
    rw [expected₀, hpulse _ _ h₀.1] at he
    simp [System.y₀, dotProduct] at he
  · by_contra! h
    have h' : n₁ = 0 := by omega
    subst n₁
    let u := pulse s.s₁ t₁ (1 / (t₁ - s.s₁))
    have hu : Integrable u := pulse_integrable _ _ _
    have he := hS u hu.integrableOn t₁ ⟨(s.first.trans h₁.1).le, h₁.2.trans s.last⟩
    rw [System.output, if_neg h₁.1.not_gt, if_pos h₁.2,
      System.output, if_neg h₁.1.not_gt, if_pos h₁.2, (original_pieces s u t₁).2.1] at he
    rw [expected₁, hpzero _ _ _ _ _ s.first.le le_rfl, hpulse _ _ h₁.1, zero_add] at he
    simp [System.y₁, dotProduct] at he
  · by_contra! h
    have h' : n₂ = 0 := by omega
    subst n₂
    let u := pulse s.s₂ t₂ (1 / (t₂ - s.s₂))
    have hu : Integrable u := pulse_integrable _ _ _
    have he := hS u hu.integrableOn t₂ ⟨(s.first.trans (s.middle.trans h₂.1)).le, h₂.2⟩
    rw [System.output, if_neg (s.middle.trans h₂.1).not_gt, if_neg h₂.1.not_gt,
      System.output, if_neg (s.middle.trans h₂.1).not_gt, if_neg h₂.1.not_gt,
      (original_pieces s u t₂).2.2] at he
    rw [expected₂, hpzero _ _ _ _ _ s.first.le s.middle.le,
      hpzero _ _ _ _ _ s.middle.le le_rfl, hpulse _ _ h₂.1] at he
    simp [System.y₂, dotProduct] at he

/-- The componentwise minimal profile away from the zero-cosine dwells. -/
theorem minimum_nonzero (s : Signal) (h : s.cosine ≠ 0) :
    Realizes (reduced s) s ∧
      ∀ {a b c : ℕ} (S : System a b c), Realizes S s → 1 ≤ a ∧ 2 ≤ b ∧ 1 ≤ c := by
  refine ⟨reduced_realizes s, ?_⟩
  intro a b c S hS
  exact ⟨(positive_profile S s hS).1, middle_lower_bound S s hS h,
    (positive_profile S s hS).2.2⟩

/-- The componentwise minimal profile at every zero-cosine dwell. -/
theorem minimum_zero (s : Signal) (h : s.cosine = 0) :
    Realizes scalar s ∧
      ∀ {a b c : ℕ} (S : System a b c), Realizes S s → 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c :=
  ⟨scalar_realizes s h, fun S hS => positive_profile S s hS⟩

end

end SwitchedRealization
