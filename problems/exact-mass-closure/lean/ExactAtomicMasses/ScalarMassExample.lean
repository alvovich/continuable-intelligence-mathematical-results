import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac

/-! # Exact masses for the discontinuous scalar moment example -/

namespace ExactAtomicMasses

open Set MeasureTheory Filter
open scoped ENNReal

private def negativeSite : Set ℝ := {-1}
private def scalarDomain : Set ℝ := negativeSite ∪ Ioc 0 1

private theorem measurableSet_negativeSite : MeasurableSet negativeSite :=
  measurableSet_singleton (-1 : ℝ)
private theorem measurableSet_scalarDomain : MeasurableSet scalarDomain :=
  measurableSet_negativeSite.union measurableSet_Ioc

/-- Exact mass at the negative site among all positive unit measures of first moment zero. -/
def ScalarExampleMass (b : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, x ∈ scalarDomain) ∧ (∫ x, x ∂μ) = 0 ∧ μ.real negativeSite = b

theorem scalarExampleMass_iff (b : ℝ) : ScalarExampleMass b ↔ b ∈ Ioc 0 (1 / 2) := by
  constructor
  · rintro ⟨μ, hprob, hsupport, hμ, hm⟩
    let := hprob
    have hfi : Integrable (fun x : ℝ => x) μ := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
      filter_upwards [hsupport] with x hx
      change x = -1 ∨ 0 < x ∧ x ≤ 1 at hx
      rcases hx with h | ⟨h0, h1⟩
      · rw [h]; norm_num
      · simpa only [Real.norm_eq_abs, abs_of_pos h0] using h1
    have hmass : b + μ.real negativeSiteᶜ = 1 := by
      rw [← hm, measureReal_add_measureReal_compl measurableSet_negativeSite]
      simp [measureReal_def]
    have hfirst : (∫ x in negativeSiteᶜ, x ∂μ) = b := by
      have he := integral_add_compl measurableSet_negativeSite hfi
      rw [hμ] at he
      have hsing : (∫ x in negativeSite, x ∂μ) = -b := by
        rw [← hm, negativeSite, integral_singleton, smul_eq_mul, mul_neg_one]
      linarith
    have hone : ∀ᵐ x ∂μ.restrict negativeSiteᶜ, x ∈ Ioc (0:ℝ) 1 := by
      filter_upwards [ae_restrict_of_ae hsupport, ae_restrict_mem measurableSet_negativeSite.compl]
        with x hx hnx
      exact hx.resolve_left hnx
    have hub : b ≤ μ.real negativeSiteᶜ := by
      rw [← hfirst, ← mul_one (μ.real negativeSiteᶜ), ← smul_eq_mul,
        ← setIntegral_const (μ := μ) (s := negativeSiteᶜ)]
      exact integral_mono_ae hfi.restrict (integrable_const 1)
        (hone.mono fun _ hx => hx.2)
    have hbtop : b ≤ 1 / 2 := by linarith
    have hposcompl : 0 < μ.real negativeSiteᶜ := by linarith
    have hsupport' : ∀ᵐ x ∂μ.restrict negativeSiteᶜ, x ≠ 0 :=
      hone.mono fun _ hx => hx.1.ne'
    have hmpos : 0 < μ.restrict negativeSiteᶜ univ := by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.toReal_pos_iff.mp hposcompl |>.1
    have hbpos : 0 < b := by
      rw [← hfirst, integral_pos_iff_support_of_nonneg_ae (hone.mono fun _ hx => hx.1.le)
        hfi.restrict]
      have hu : Function.support (fun x : ℝ => x) =ᵐ[μ.restrict negativeSiteᶜ] univ :=
        hsupport'.mono fun _ h0 => eq_true h0
      rwa [measure_congr hu]
    exact ⟨hbpos, hbtop⟩
  · rintro ⟨hb, hbtop⟩
    let t := b / (1 - b)
    have hb' : 0 ≤ 1 - b := by linarith
    have hden : 0 < 1 - b := by linarith
    have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb hden, (div_le_one hden).2 (by linarith)⟩
    let μ := ENNReal.ofReal b • Measure.dirac (-1) + ENNReal.ofReal (1 - b) • Measure.dirac t
    have hprob : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
        smul_eq_mul, mul_one, ← ENNReal.ofReal_add hb.le hb']
      simp
    have hm : μ.real negativeSite = b := by
      have htn : t ≠ -1 := by linarith [ht.1]
      simp [μ, measureReal_def, negativeSite, Measure.dirac_apply',
        htn, ENNReal.toReal_ofReal hb.le]
    have hs : ∀ᵐ x ∂μ, x ∈ scalarDomain := by
      rw [show μ = _ from rfl, ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_scalarDomain).2 (Or.inl rfl)) _,
        Measure.ae_smul_measure ((ae_dirac_iff measurableSet_scalarDomain).2 (Or.inr ht)) _⟩
    have hi : (∫ x, x ∂μ) = 0 := by
      have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal b • Measure.dirac (-1)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - b) • Measure.dirac t) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [show μ = _ from rfl, integral_add_measure h1 h2]
      simp [integral_smul_measure, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal hb', t]
      field_simp
      ring
    exact ⟨μ, hprob, hs, hi, hm⟩


theorem scalarExampleMass_not_closed : ¬ IsClosed {b | ScalarExampleMass b} := by
  have hset : {b | ScalarExampleMass b} = Ioc (0 : ℝ) (1 / 2) := Set.ext scalarExampleMass_iff
  rw [hset, ← closure_eq_iff_isClosed, closure_Ioc (by norm_num : (0 : ℝ) ≠ 1 / 2)]
  intro h
  have hm : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  rw [h] at hm
  exact (lt_irrefl _ hm.1)

/-- Every functional positive on the nonnegative affine tests on the measurable
domain is represented by an actual positive measure on the two endpoints. -/
theorem scalarDomain_affine_positive_representation (m₀ m₁ : ℝ)
    (positive : ∀ a b, (∀ x ∈ scalarDomain, 0 ≤ a + b * x) → 0 ≤ a * m₀ + b * m₁) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ scalarDomain) ∧
      μ.real univ = m₀ ∧ (∫ x, x ∂μ) = m₁ := by
  have hl : 0 ≤ m₀ + m₁ := by
    simpa only [one_mul] using positive 1 1 (by
      intro x hx
      change x = -1 ∨ 0 < x ∧ x ≤ 1 at hx
      rcases hx with hx | hx
      · simp [hx]
      · linarith [hx.1])
  have hr : 0 ≤ m₀ - m₁ := by
    simpa only [one_mul, neg_mul, sub_eq_add_neg] using positive 1 (-1) (by
      intro x hx
      change x = -1 ∨ 0 < x ∧ x ≤ 1 at hx
      rcases hx with hx | hx
      · norm_num [hx]
      · linarith [hx.2])
  let a := (m₀ - m₁) / 2
  let b := (m₀ + m₁) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  let left := ENNReal.ofReal a • Measure.dirac (-1 : ℝ)
  let right := ENNReal.ofReal b • Measure.dirac (1 : ℝ)
  let μ := left + right
  have : IsFiniteMeasure left := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure right := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hone : (1 : ℝ) ∈ scalarDomain := Or.inr (by norm_num)
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · rw [show μ = _ from rfl, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_scalarDomain).2 (Or.inl rfl)) _,
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_scalarDomain).2 hone) _⟩
  · simp [μ, left, right, measureReal_def,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, a, b]
    ring
  · have h1 : Integrable (fun x : ℝ => x) left :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ => x) right :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [show μ = _ from rfl, integral_add_measure h1 h2]
    simp [left, right, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, a, b]
    ring

end ExactAtomicMasses
