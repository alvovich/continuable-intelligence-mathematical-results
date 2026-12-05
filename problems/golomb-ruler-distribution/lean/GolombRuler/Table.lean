import GolombRuler.Kernel

/-!
# Tables

A table for an interval is made from the table of a strong WT-triple, or is constant. Two tables
are joined, and a table is made larger on the left of a point.
-/

set_option autoImplicit false

open MeasureTheory Finset

open scoped NNReal ENNReal

namespace GolombRuler

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A witness for a strong WT-triple, with values in `[0, ∞]`. -/
structure Witness (P : Measure Ω) (υ α β σ : ℝ) (w t : Ω → ℝ → ℝ≥0∞) : Prop where
  pos : 0 < υ
  alpha_pos : 0 < α
  beta_pos : 0 < β
  le : 2 * υ ≤ σ
  meas_w : Measurable (Function.uncurry w)
  meas_t : Measurable (Function.uncurry t)
  supp : ∀ ω x, x ∉ Set.Icc 0 υ → w ω x = 0
  one : ∀ ω, ∀ x ∈ Set.Ioo 0 (σ - υ), t ω x = 1
  mass : ∀ ω, ∫⁻ x, w ω x = 1
  cost : ∫⁻ ω, ∫⁻ x, t ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (σ + α)
  sq : ∫⁻ ω, ∫⁻ x, w ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal β
  test : ∀ x ∈ Set.Ioo 0 σ, 1 ≤ ∫⁻ ω, ∫⁻ y, w ω y * t ω (x - y) ∂volume ∂P

/-- A table for the interval `(p, q)` with the excess `c` of the cost. -/
structure IsTable (P : Measure Ω) (w T : Ω → ℝ → ℝ≥0∞) (p q c : ℝ) : Prop where
  meas : Measurable (Function.uncurry T)
  cost : ∫⁻ ω, ∫⁻ x, T ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (q - p + c)
  test : ∀ x ∈ Set.Ioo p q, 1 ≤ ∫⁻ ω, ∫⁻ y, w ω y * T ω (x - y) ∂volume ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {υ α β σ : ℝ} {w t : Ω → ℝ → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
/-- It suffices that the table is large for the arguments that the window sees. -/
theorem Witness.test_mono (W : Witness P υ α β σ w t) {T T' : Ω → ℝ → ℝ≥0∞} {x x' : ℝ}
    (h : ∀ ω, ∀ y ∈ Set.Ico 0 υ, T ω (x - y) ≤ T' ω (x' - y)) :
    ∫⁻ ω, ∫⁻ y, w ω y * T ω (x - y) ∂volume ∂P ≤
      ∫⁻ ω, ∫⁻ y, w ω y * T' ω (x' - y) ∂volume ∂P := by
  refine lintegral_mono fun ω => lintegral_mono_ae ?_
  have hae : ∀ᵐ y : ℝ, y ≠ υ := by simp [ae_iff]
  filter_upwards [hae] with y hy
  by_cases hmem : y ∈ Set.Icc 0 υ
  · exact mul_le_mul_right (h ω y ⟨hmem.1, lt_of_le_of_ne hmem.2 hy⟩) _
  · rw [W.supp ω y hmem, zero_mul, zero_mul]

/-- A table that is at least one everywhere passes the test. -/
theorem Witness.test_one (W : Witness P υ α β σ w t) {T : Ω → ℝ → ℝ≥0∞} {x : ℝ}
    (h : ∀ ω, ∀ y ∈ Set.Ico 0 υ, 1 ≤ T ω (x - y)) :
    1 ≤ ∫⁻ ω, ∫⁻ y, w ω y * T ω (x - y) ∂volume ∂P := by
  have := W.test_mono (T := fun _ _ => 1) (T' := T) (x := x) (x' := x) h
  simpa only [mul_one, W.mass, lintegral_const, measure_univ] using this

/-- The constant table. -/
theorem Witness.table_const (W : Witness P υ α β σ w t) (p q : ℝ) :
    ∃ T, IsTable P w T p q υ := by
  refine ⟨fun _ => (Set.Ioo (p - υ) q).indicator 1, ?_, ?_, ?_⟩
  · exact (measurable_one.indicator measurableSet_Ioo).comp measurable_snd
  · have h1 : ∀ x : ℝ, (Set.Ioo (p - υ) q).indicator (1 : ℝ → ℝ≥0∞) x ^ 2 =
        (Set.Ioo (p - υ) q).indicator 1 x := by
      intro x
      by_cases hx : x ∈ Set.Ioo (p - υ) q
      · rw [Set.indicator_of_mem hx, Pi.one_apply, one_pow]
      · rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]
    simp_rw [h1]
    rw [lintegral_indicator_one measurableSet_Ioo, lintegral_const, measure_univ, mul_one,
      Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro x hx
    refine W.test_one fun ω y hy => ?_
    rw [Set.indicator_of_mem, Pi.one_apply]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

omit [IsProbabilityMeasure P] in
/-- A shift of a table. -/
theorem IsTable.shift {T : Ω → ℝ → ℝ≥0∞} {p q c : ℝ} (h : IsTable P w T p q c) (r : ℝ) :
    IsTable P w (fun ω x => T ω (x - r)) (p + r) (q + r) c := by
  refine ⟨?_, ?_, ?_⟩
  · exact h.meas.comp (measurable_fst.prodMk (measurable_snd.sub_const r))
  · have h1 : ∀ ω, ∫⁻ x, T ω (x - r) ^ 2 = ∫⁻ x, T ω x ^ 2 := fun ω =>
      lintegral_sub_right_eq_self (fun x => T ω x ^ 2) r
    simp_rw [h1]
    rw [add_sub_add_right_eq_sub]
    exact h.cost
  · intro x hx
    have h1 : x - r ∈ Set.Ioo p q := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : ∀ y, x - y - r = x - r - y := fun y => by ring
    simp_rw [h2]
    exact h.test _ h1

/-- The glued table. -/
noncomputable def glue (σ L : ℝ) (t : Ω → ℝ → ℝ≥0∞) (ω : Ω) (x : ℝ) : ℝ≥0∞ :=
  if x < σ / 2 then t ω x else if x < L - σ / 2 then 1 else t ω (x - (L - σ))

theorem measurable_glue (ht : Measurable (Function.uncurry t)) (σ L : ℝ) :
    Measurable (Function.uncurry (glue σ L t)) := by
  have h1 : MeasurableSet {p : Ω × ℝ | p.2 < σ / 2} :=
    measurableSet_lt measurable_snd measurable_const
  have h2 : MeasurableSet {p : Ω × ℝ | p.2 < L - σ / 2} :=
    measurableSet_lt measurable_snd measurable_const
  have h3 : Measurable fun p : Ω × ℝ => t p.1 (p.2 - (L - σ)) :=
    ht.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  exact Measurable.ite h1 ht (Measurable.ite h2 measurable_const h3)

omit [IsProbabilityMeasure P] in
/-- The glued table is one on a long interval. -/
theorem Witness.glue_one (W : Witness P υ α β σ w t) {L : ℝ} (ω : Ω) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (L - υ)) : glue σ L t ω x = 1 := by
  have h1 := W.pos
  have h2 := W.le
  unfold glue
  split_ifs with h3 h4
  · exact W.one ω x ⟨hx.1, by linarith⟩
  · rfl
  · exact W.one ω _ ⟨by linarith, by linarith [hx.2]⟩

theorem Witness.glue_cost (W : Witness P υ α β σ w t) {L : ℝ} (hL : σ ≤ L) :
    ∫⁻ ω, ∫⁻ x, glue σ L t ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (L + α) := by
  have hsplit : ∀ ω, ∫⁻ x, glue σ L t ω x ^ 2 =
      (∫⁻ x, t ω x ^ 2) + ENNReal.ofReal (L - σ) := by
    intro ω
    have ht : Measurable fun x => t ω x ^ 2 := W.meas_t.of_uncurry_left.pow_const 2
    have e1 : ∀ x, glue σ L t ω x ^ 2 = (Set.Iio (σ / 2)).indicator (fun x => t ω x ^ 2) x +
        (Set.Ico (σ / 2) (L - σ / 2)).indicator 1 x +
        (Set.Ici (σ / 2)).indicator (fun x => t ω x ^ 2) (x - (L - σ)) := by
      intro x
      unfold glue
      rcases lt_or_ge x (σ / 2) with h1 | h1
      · have n1 : x ∉ Set.Ico (σ / 2) (L - σ / 2) := fun h => absurd h.1 (not_le.2 h1)
        have n2 : x - (L - σ) ∉ Set.Ici (σ / 2) := by
          rw [Set.mem_Ici, not_le]
          linarith
        rw [if_pos h1, Set.indicator_of_mem (Set.mem_Iio.2 h1), Set.indicator_of_notMem n1,
          Set.indicator_of_notMem n2, add_zero, add_zero]
      · have n0 : x ∉ Set.Iio (σ / 2) := not_lt.2 h1
        rw [if_neg (not_lt.2 h1), Set.indicator_of_notMem n0, zero_add]
        rcases lt_or_ge x (L - σ / 2) with h2 | h2
        · have n2 : x - (L - σ) ∉ Set.Ici (σ / 2) := by
            rw [Set.mem_Ici, not_le]
            linarith
          rw [if_pos h2, Set.indicator_of_mem (Set.mem_Ico.2 ⟨h1, h2⟩), Pi.one_apply, one_pow,
            Set.indicator_of_notMem n2, add_zero]
        · have n1 : x ∉ Set.Ico (σ / 2) (L - σ / 2) := fun h => absurd h.2 (not_lt.2 h2)
          have n2 : x - (L - σ) ∈ Set.Ici (σ / 2) := by
            rw [Set.mem_Ici]
            linarith
          rw [if_neg (not_lt.2 h2), Set.indicator_of_notMem n1, zero_add,
            Set.indicator_of_mem n2]
    have hadd : ∀ f g k : ℝ → ℝ≥0∞, Measurable f → Measurable g →
        ∫⁻ x, (f x + g x + k x) = (∫⁻ x, f x) + (∫⁻ x, g x) + ∫⁻ x, k x := by
      intro f g k hf hg
      rw [lintegral_add_left (f := fun x => f x + g x) (hf.add hg), lintegral_add_left hf]
    simp_rw [e1]
    have m1 : Measurable ((Set.Iio (σ / 2)).indicator fun x => t ω x ^ 2) :=
      ht.indicator measurableSet_Iio
    have m2 : Measurable ((Set.Ico (σ / 2) (L - σ / 2)).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_one.indicator measurableSet_Ico
    rw [hadd _ _ (fun x => (Set.Ici (σ / 2)).indicator (fun x => t ω x ^ 2) (x - (L - σ))) m1 m2,
      lintegral_sub_right_eq_self ((Set.Ici (σ / 2)).indicator fun x => t ω x ^ 2) (L - σ),
      lintegral_indicator_one measurableSet_Ico, Real.volume_Ico,
      lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Ici,
      add_right_comm, ← lintegral_add_compl (μ := volume) (fun x => t ω x ^ 2)
        (measurableSet_Iio (a := σ / 2)), Set.compl_Iio]
    congr 2
    ring
  simp_rw [hsplit]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h1 := W.pos
  have h2 := W.le
  have h3 := W.alpha_pos
  calc (∫⁻ ω, ∫⁻ x, t ω x ^ 2 ∂volume ∂P) + ENNReal.ofReal (L - σ)
      ≤ ENNReal.ofReal (σ + α) + ENNReal.ofReal (L - σ) := by
        gcongr
        exact W.cost
    _ = ENNReal.ofReal (L + α) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-- The table of a long interval. -/
theorem Witness.table (W : Witness P υ α β σ w t) {L : ℝ} (hL : σ ≤ L) :
    IsTable P w (glue σ L t) 0 L α := by
  have h1 := W.pos
  have h2 := W.le
  refine ⟨measurable_glue W.meas_t σ L, ?_, ?_⟩
  · rw [sub_zero]
    exact W.glue_cost hL
  · intro x hx
    rcases lt_or_ge x (σ / 2) with h3 | h3
    · refine (W.test x ⟨hx.1, by linarith⟩).trans (W.test_mono fun ω y hy => le_of_eq ?_)
      rw [glue, if_pos (by linarith [hy.1])]
    rcases lt_or_ge x (L - σ / 2) with h4 | h4
    · refine W.test_one fun ω y hy => le_of_eq ?_
      symm
      exact W.glue_one ω ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · refine (W.test (x - (L - σ)) ⟨by linarith, by linarith [hx.2]⟩).trans
        (W.test_mono fun ω y hy => le_of_eq ?_)
      rcases lt_or_ge (x - y) (L - σ / 2) with h5 | h5
      · rw [W.glue_one ω ⟨by linarith [hy.2], by linarith⟩]
        exact W.one ω _ ⟨by linarith [hy.2], by linarith⟩
      · rw [glue, if_neg (by linarith), if_neg (by linarith)]
        congr 1
        ring

/-- The table of a long interval, made larger on the left of a point. -/
noncomputable def lift (σ L x₀ θ : ℝ) (t : Ω → ℝ → ℝ≥0∞) (ω : Ω) (x : ℝ) : ℝ≥0∞ :=
  (if x < x₀ then ENNReal.ofReal (1 + θ) else 1) * glue σ L t ω x

theorem measurable_lift (ht : Measurable (Function.uncurry t)) (σ L x₀ θ : ℝ) :
    Measurable (Function.uncurry (lift σ L x₀ θ t)) := by
  have h1 : MeasurableSet {p : Ω × ℝ | p.2 < x₀} :=
    measurableSet_lt measurable_snd measurable_const
  exact (Measurable.ite h1 measurable_const measurable_const).mul (measurable_glue ht σ L)

/-- The cost of the glued table on the left of a point. -/
theorem Witness.glue_cost_left (W : Witness P υ α β σ w t) {L x₀ : ℝ} (hL : σ ≤ L) (hx : 0 ≤ x₀) :
    ∫⁻ ω, ∫⁻ x in Set.Iio x₀, glue σ L t ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (x₀ + α + υ) := by
  have h1 := W.pos
  have h2 := W.le
  have h3 := W.alpha_pos
  have hg : Measurable fun p : Ω × ℝ => glue σ L t p.1 p.2 ^ 2 :=
    (measurable_glue W.meas_t σ L).pow_const 2
  have hright : ∀ ω, ENNReal.ofReal (L - υ - x₀) ≤
      ∫⁻ x in (Set.Iio x₀)ᶜ, glue σ L t ω x ^ 2 := by
    intro ω
    rw [Set.compl_Iio, ← Real.volume_Ioo]
    calc volume (Set.Ioo x₀ (L - υ)) = ∫⁻ x in Set.Ioo x₀ (L - υ), 1 := by
          rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in Set.Ioo x₀ (L - υ), glue σ L t ω x ^ 2 := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx' => ?_
          rw [W.glue_one ω ⟨by linarith [hx'.1], hx'.2⟩, one_pow]
      _ ≤ _ := lintegral_mono_set fun x hx' => le_of_lt hx'.1
  have hsum : (∫⁻ ω, ∫⁻ x in Set.Iio x₀, glue σ L t ω x ^ 2 ∂volume ∂P) +
      ENNReal.ofReal (L - υ - x₀) ≤ ENNReal.ofReal (L + α) := by
    refine le_trans ?_ (W.glue_cost hL)
    calc (∫⁻ ω, ∫⁻ x in Set.Iio x₀, glue σ L t ω x ^ 2 ∂volume ∂P) + ENNReal.ofReal (L - υ - x₀)
        = ∫⁻ ω, ((∫⁻ x in Set.Iio x₀, glue σ L t ω x ^ 2) + ENNReal.ofReal (L - υ - x₀)) ∂P := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, ∫⁻ x, glue σ L t ω x ^ 2 ∂volume ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← lintegral_add_compl (μ := volume) (fun x => glue σ L t ω x ^ 2)
            (measurableSet_Iio (a := x₀))]
          exact add_le_add le_rfl (hright ω)
  rcases le_or_gt 0 (L - υ - x₀) with h4 | h4
  · have h5 := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
    rw [← ENNReal.ofReal_sub _ h4] at h5
    exact h5.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact (le_self_add.trans hsum).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The cost of the lifted table. -/
theorem Witness.lift_cost (W : Witness P υ α β σ w t) {L x₀ θ : ℝ} (hL : σ ≤ L) (hx : 0 ≤ x₀)
    (hθ : 0 ≤ θ) : ∫⁻ ω, ∫⁻ x, lift σ L x₀ θ t ω x ^ 2 ∂volume ∂P ≤
      ENNReal.ofReal (L + α + (2 * θ + θ ^ 2) * (x₀ + α + υ)) := by
  have h1 := W.pos
  have h2 := W.le
  have h3 := W.alpha_pos
  have hc : ENNReal.ofReal (1 + θ) ^ 2 = 1 + ENNReal.ofReal (2 * θ + θ ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1
    ring
  have hpt : ∀ ω x, lift σ L x₀ θ t ω x ^ 2 = glue σ L t ω x ^ 2 +
      ENNReal.ofReal (2 * θ + θ ^ 2) *
        (Set.Iio x₀).indicator (fun x => glue σ L t ω x ^ 2) x := by
    intro ω x
    unfold lift
    rw [mul_pow]
    split_ifs with h
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 h), hc, add_mul, one_mul]
    · have n0 : x ∉ Set.Iio x₀ := h
      rw [Set.indicator_of_notMem n0, mul_zero, add_zero, one_pow, one_mul]
  simp_rw [hpt]
  have hg : ∀ ω, Measurable fun x => glue σ L t ω x ^ 2 := fun ω =>
    (measurable_glue W.meas_t σ L).of_uncurry_left.pow_const 2
  have hin : ∀ ω, ∫⁻ x, (glue σ L t ω x ^ 2 + ENNReal.ofReal (2 * θ + θ ^ 2) *
      (Set.Iio x₀).indicator (fun x => glue σ L t ω x ^ 2) x) =
      (∫⁻ x, glue σ L t ω x ^ 2) +
        ENNReal.ofReal (2 * θ + θ ^ 2) * ∫⁻ x in Set.Iio x₀, glue σ L t ω x ^ 2 := by
    intro ω
    rw [lintegral_add_left (hg ω), lintegral_const_mul _ ((hg ω).indicator measurableSet_Iio),
      lintegral_indicator measurableSet_Iio]
  simp_rw [hin]
  have hG : Measurable fun ω => ∫⁻ x, glue σ L t ω x ^ 2 :=
    Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => glue σ L t p.1 p.2 ^ 2)
      ((measurable_glue W.meas_t σ L).pow_const 2)
  have hG' : Measurable fun ω => ∫⁻ x in Set.Iio x₀, glue σ L t ω x ^ 2 :=
    Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => glue σ L t p.1 p.2 ^ 2)
      ((measurable_glue W.meas_t σ L).pow_const 2)
  have e : ENNReal.ofReal (L + α + (2 * θ + θ ^ 2) * (x₀ + α + υ)) = ENNReal.ofReal (L + α) +
      ENNReal.ofReal (2 * θ + θ ^ 2) * ENNReal.ofReal (x₀ + α + υ) := by
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
  rw [lintegral_add_left hG, lintegral_const_mul _ hG', e]
  exact add_le_add (W.glue_cost hL) (mul_le_mul_right (W.glue_cost_left hL hx) _)

/-- The test of the lifted table on the right. -/
theorem Witness.lift_test (W : Witness P υ α β σ w t) {L x₀ θ : ℝ} (hL : σ ≤ L) (hθ : 0 ≤ θ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    1 ≤ ∫⁻ ω, ∫⁻ y, w ω y * lift σ L x₀ θ t ω (x - y) ∂volume ∂P := by
  refine ((W.table hL).test x hx).trans (W.test_mono fun ω y _ => ?_)
  unfold lift
  refine le_mul_of_one_le_left zero_le ?_
  split_ifs
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact le_rfl

/-- The test of the lifted table on the left. -/
theorem Witness.lift_test_left (W : Witness P υ α β σ w t) {L x₀ θ : ℝ} (hL : σ ≤ L)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (hx₀ : x < x₀) : ENNReal.ofReal (1 + θ) ≤
      ∫⁻ ω, ∫⁻ y, w ω y * lift σ L x₀ θ t ω (x - y) ∂volume ∂P := by
  have h1 : ∫⁻ ω, ∫⁻ y, w ω y * (ENNReal.ofReal (1 + θ) * glue σ L t ω (x - y)) ∂volume ∂P ≤
      ∫⁻ ω, ∫⁻ y, w ω y * lift σ L x₀ θ t ω (x - y) ∂volume ∂P := by
    refine W.test_mono (T := fun ω z => ENNReal.ofReal (1 + θ) * glue σ L t ω z)
      fun ω y hy => le_of_eq ?_
    unfold lift
    rw [if_pos (by linarith [hy.1])]
  refine le_trans ?_ h1
  have h2 : ∀ ω y, w ω y * (ENNReal.ofReal (1 + θ) * glue σ L t ω (x - y)) =
      ENNReal.ofReal (1 + θ) * (w ω y * glue σ L t ω (x - y)) := fun ω y => by ring
  simp_rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_mul_of_one_le_right zero_le ((W.table hL).test x hx)

omit [IsProbabilityMeasure P] in
/-- The maximum of two tables. -/
theorem sup_cost {T T' : Ω → ℝ → ℝ≥0∞} {p q c p' q' c' : ℝ} (h : IsTable P w T p q c)
    (h' : IsTable P w T' p' q' c') (h0 : 0 ≤ q - p + c) (h0' : 0 ≤ q' - p' + c') :
    ∫⁻ ω, ∫⁻ x, (T ω x ⊔ T' ω x) ^ 2 ∂volume ∂P ≤
      ENNReal.ofReal (q - p + c + (q' - p' + c')) := by
  have h1 : ∀ ω x, (T ω x ⊔ T' ω x) ^ 2 ≤ T ω x ^ 2 + T' ω x ^ 2 := by
    intro ω x
    rcases le_total (T ω x) (T' ω x) with h | h
    · rw [sup_eq_right.2 h]
      exact le_add_self
    · rw [sup_eq_left.2 h]
      exact le_self_add
  have hT : Measurable fun ω => ∫⁻ x, T ω x ^ 2 :=
    Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => T p.1 p.2 ^ 2) (h.meas.pow_const 2)
  calc ∫⁻ ω, ∫⁻ x, (T ω x ⊔ T' ω x) ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ x, (T ω x ^ 2 + T' ω x ^ 2) ∂volume ∂P :=
        lintegral_mono fun ω => lintegral_mono (h1 ω)
    _ = (∫⁻ ω, ∫⁻ x, T ω x ^ 2 ∂volume ∂P) + ∫⁻ ω, ∫⁻ x, T' ω x ^ 2 ∂volume ∂P := by
        have h2 : ∀ ω, ∫⁻ x, (T ω x ^ 2 + T' ω x ^ 2) =
            (∫⁻ x, T ω x ^ 2) + ∫⁻ x, T' ω x ^ 2 := fun ω =>
          lintegral_add_left (h.meas.of_uncurry_left.pow_const 2) _
        simp_rw [h2]
        exact lintegral_add_left hT _
    _ ≤ ENNReal.ofReal (q - p + c) + ENNReal.ofReal (q' - p' + c') := add_le_add h.cost h'.cost
    _ = _ := (ENNReal.ofReal_add h0 h0').symm

end

end GolombRuler
