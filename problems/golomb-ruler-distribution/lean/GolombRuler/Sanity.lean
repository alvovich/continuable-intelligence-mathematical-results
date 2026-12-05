import GolombRuler.Statement

/-!
# The definitions

A finite random pair of functions gives a strong WT-triple, the triple `(1, 1, 1)` is one, and the
hypotheses of the statements can be satisfied.
-/

set_option autoImplicit false

open MeasureTheory Finset

open scoped NNReal ENNReal

namespace GolombRuler

/-- A strong WT-triple with finitely many pairs of functions, with the probabilities `p`. -/
def FiniteTriple (υ α β : ℝ) : Prop :=
  0 < υ ∧ 0 < α ∧ 0 < β ∧ ∃ (K : ℕ) (p : Fin K → ℝ≥0) (σ : ℝ) (w t : Fin K → ℝ → ℝ≥0),
    ∑ i, p i = 1 ∧ 2 * υ ≤ σ ∧ (∀ i, Measurable (w i)) ∧ (∀ i, Measurable (t i)) ∧
    (∀ i x, x ∉ Set.Icc 0 υ → w i x = 0) ∧ (∀ i x, x ∉ Set.Icc (-υ) σ → t i x = 0) ∧
    (∀ i, ∀ x ∈ Set.Ioo 0 (σ - υ), t i x = 1) ∧
    (∀ i, ∫⁻ x, (w i x : ℝ≥0∞) = 1) ∧
    ∑ i, (p i : ℝ≥0∞) * ∫⁻ x, (t i x : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (σ + α) ∧
    ∑ i, (p i : ℝ≥0∞) * ∫⁻ x, (w i x : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal β ∧
    ∀ x ∈ Set.Ioo 0 σ, 1 ≤ ∑ i, (p i : ℝ≥0∞) * ∫⁻ y, (w i y : ℝ≥0∞) * t i (x - y)

theorem lintegral_finite {K : ℕ} (p : Fin K → ℝ≥0) (f : Fin K → ℝ≥0∞) :
    ∫⁻ i, f i ∂(∑ i, (p i : ℝ≥0∞) • Measure.dirac i) = ∑ i, (p i : ℝ≥0∞) * f i := by
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

theorem FiniteTriple.strong {υ α β : ℝ} (h : FiniteTriple υ α β) : StrongWTTriple υ α β := by
  obtain ⟨h1, h2, h3, K, p, σ, w, t, hp, hσ, hw, ht, ws, ts, t1, w1, et, ew, c⟩ := h
  refine ⟨h1, h2, h3, Fin K, inferInstance, ∑ i, (p i : ℝ≥0∞) • Measure.dirac i, ⟨?_⟩, σ, w, t, hσ,
    measurable_from_prod_countable_right hw, measurable_from_prod_countable_right ht, ws, ts, t1,
    w1, ?_, ?_, ?_⟩
  · simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact_mod_cast hp
  · rw [lintegral_finite]
    exact et
  · rw [lintegral_finite]
    exact ew
  · intro x hx
    rw [lintegral_finite]
    exact c x hx

theorem coe_indicator (s : Set ℝ) (x : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) x : ℝ≥0) : ℝ≥0∞) = s.indicator 1 x := by
  by_cases h : x ∈ s <;> simp [h]

theorem finite_one : FiniteTriple 1 1 1 := by
  refine ⟨one_pos, one_pos, one_pos, 1, fun _ => 1, 2, fun _ => (Set.Icc 0 1).indicator 1,
    fun _ => (Set.Icc (-1) 2).indicator 1, by simp, by norm_num,
    fun _ => measurable_one.indicator measurableSet_Icc,
    fun _ => measurable_one.indicator measurableSet_Icc,
    fun _ x hx => Set.indicator_of_notMem hx _, fun _ x hx => Set.indicator_of_notMem hx _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ x hx
    refine Set.indicator_of_mem (s := Set.Icc (-1 : ℝ) 2) ?_ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro _
    simp_rw [coe_indicator]
    rw [lintegral_indicator_one measurableSet_Icc]
    simp
  · have h : ∀ x : ℝ, (((Set.Icc (-1 : ℝ) 2).indicator (1 : ℝ → ℝ≥0) x : ℝ≥0) : ℝ≥0∞) ^ 2 =
        (Set.Icc (-1 : ℝ) 2).indicator 1 x := fun x => by
      by_cases h : x ∈ Set.Icc (-1 : ℝ) 2 <;> simp [h]
    simp_rw [h]
    rw [lintegral_indicator_one measurableSet_Icc]
    simp
  · have h : ∀ x : ℝ, (((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0) x : ℝ≥0) : ℝ≥0∞) ^ 2 =
        (Set.Icc (0 : ℝ) 1).indicator 1 x := fun x => by
      by_cases h : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [h]
    simp_rw [h]
    rw [lintegral_indicator_one measurableSet_Icc]
    simp
  · intro x hx
    have h : ∀ y : ℝ, (((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0) y : ℝ≥0) : ℝ≥0∞) *
        ((Set.Icc (-1 : ℝ) 2).indicator (1 : ℝ → ℝ≥0) (x - y) : ℝ≥0) =
        (Set.Icc (0 : ℝ) 1).indicator 1 y := fun y => by
      by_cases h : y ∈ Set.Icc (0 : ℝ) 1
      · have h' : x - y ∈ Set.Icc (-1 : ℝ) 2 :=
          ⟨by linarith [hx.1, h.2], by linarith [hx.2, h.1]⟩
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h', Set.indicator_of_mem h]
        simp
      · simp [h]
    simp_rw [h]
    rw [lintegral_indicator_one measurableSet_Icc]
    simp

/-- The triple `(1, 1, 1)`. -/
theorem strong_one : StrongWTTriple 1 1 1 := finite_one.strong

/-- A ruler with two elements. -/
theorem golomb_pair : IsGolomb 1 {0, 1} := by
  intro d hd
  have h : {p ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) | p.1 - p.2 = d} ⊆ {(1, 0)} := by
    intro p hp
    simp only [mem_filter, mem_product, mem_insert, mem_singleton] at hp
    rw [mem_singleton]
    obtain ⟨⟨h1 | h1, h2 | h2⟩, h3⟩ := hp
    · omega
    · omega
    · exact Prod.ext h1 h2
    · omega
  exact (card_le_card h).trans (by simp)

/-- The hypotheses of the statement on gaps can be satisfied. -/
theorem example_gap : ∃ υ α β : ℝ, StrongWTTriple υ α β ∧ ∃ γ : ℕ, 1 ≤ γ ∧ ∃ b : ℝ,
    ∃ A : Finset ℤ, IsGolomb γ A ∧
      (∀ x ∈ A, ∀ y ∈ A, ((x - y : ℤ) : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / γ) ∧
        ∃ i j : Fin #A, (i : ℕ) + 1 = j := by
  refine ⟨1, 1, 1, strong_one, 1, le_rfl, 0, {0, 1}, golomb_pair, ?_, ⟨0, by simp⟩, ⟨1, by simp⟩,
    rfl⟩
  intro x hx y hy
  have hc : #({0, 1} : Finset ℤ) = 2 := rfl
  rw [hc]
  have hxy : x - y ≤ 1 := by
    simp only [mem_insert, mem_singleton] at hx hy
    omega
  have hxy' : ((x - y : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hxy
  norm_num at hxy' ⊢
  linarith

/-- The hypotheses of the statement on the distribution can be satisfied. -/
theorem example_distribution : ∃ υ α β : ℝ, StrongWTTriple υ α β ∧ ∃ γ : ℕ, 1 ≤ γ ∧
    ∃ b δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ A : Finset ℤ, IsGolomb γ A ∧ (0 : ℤ) ∈ A ∧
      (∀ x ∈ A, 0 ≤ x) ∧
      (∀ x ∈ A, (x : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / γ) ∧
        ∃ i j : Fin #A, (j : ℕ) + 1 = #A ∧
          min ((i : ℝ) + 1) (#A - ((i : ℝ) + 1)) ≤ δ * (#A + 1) := by
  have hc : #({0, 1} : Finset ℤ) = 2 := rfl
  refine ⟨1, 1, 1, strong_one, 1, le_rfl, 0, 1 / 2, by norm_num, le_rfl, {0, 1}, golomb_pair,
    by simp, ?_, ?_, ⟨0, by simp⟩, ⟨1, by simp⟩, rfl, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    omega
  · intro x hx
    rw [hc]
    have hx1 : x ≤ 1 := by
      simp only [mem_insert, mem_singleton] at hx
      omega
    have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
    norm_num
    linarith
  · have hc' : (#({0, 1} : Finset ℤ) : ℝ) = 2 := by
      rw [hc]
      norm_num
    change min (((0 : ℕ) : ℝ) + 1) ((#({0, 1} : Finset ℤ) : ℝ) - (((0 : ℕ) : ℝ) + 1)) ≤
      1 / 2 * ((#({0, 1} : Finset ℤ) : ℝ) + 1)
    rw [hc']
    norm_num

/-- The outer hypotheses of `StatementGap`. -/
theorem witness_gap : ∃ υ α β : ℝ, ∃ (_ : StrongWTTriple υ α β), ∃ γ : ℕ, ∃ (_ : 1 ≤ γ), ∃ _b : ℝ,
    True :=
  ⟨1, 1, 1, strong_one, 1, le_rfl, 0, trivial⟩

/-- The outer hypotheses of `StatementDistribution`. -/
theorem witness_distribution : ∃ υ α β : ℝ, ∃ (_ : StrongWTTriple υ α β), ∃ γ : ℕ,
    ∃ (_ : 1 ≤ γ), ∃ _b δ : ℝ, ∃ (_ : 0 < δ) (_ : δ ≤ 1 / 2), True :=
  ⟨1, 1, 1, strong_one, 1, le_rfl, 0, 1 / 2, by norm_num, le_rfl, trivial⟩

end GolombRuler
