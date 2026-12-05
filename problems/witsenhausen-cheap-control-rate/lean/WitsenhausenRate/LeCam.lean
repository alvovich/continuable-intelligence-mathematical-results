import Mathlib

set_option autoImplicit false

/-!
# Two-set lower bound for the estimation error (Le Cam form)

For a law `Q` of `Y`, unit Gaussian noise and any measurable estimator `g` of `Y` from `Z = Y + N`,
`E[(Y - g(Z))²] ≥ (d/2)² ∫ min ((Q|_A * φ)(z), (Q|_B * φ)(z)) dz` when `A` lies left of `m - d/2`
and `B` right of `m + d/2`. The left side is written with the density `gaussianPDF y 1 z` of
`Z` given `Y = y`.
-/

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem mmse_ge_two_set (Q : Measure ℝ) [IsProbabilityMeasure Q] (g : ℝ → ℝ) (hg : Measurable g)
    {m d : ℝ} (hd : 0 ≤ d) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAm : A ⊆ Set.Iic (m - d / 2)) (hBm : B ⊆ Set.Ici (m + d / 2)) :
    ENNReal.ofReal ((d / 2) ^ 2) *
        ∫⁻ z, min (∫⁻ y in A, gaussianPDF y 1 z ∂Q) (∫⁻ y in B, gaussianPDF y 1 z ∂Q) ≤
      ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((y - g z) ^ 2) * gaussianPDF y 1 z ∂volume ∂Q := by
  have hmeas : Measurable (Function.uncurry fun (y z : ℝ) ↦
      ENNReal.ofReal ((y - g z) ^ 2) * gaussianPDF y 1 z) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - g p.2) ^ 2)) := by
      have : Measurable (fun p : ℝ × ℝ ↦ (p.1 - g p.2) ^ 2) :=
        (measurable_fst.sub (hg.comp measurable_snd)).pow_const 2
      exact this.ennreal_ofReal
    have h2 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF p.1 1 p.2) :=
      measurable_uncurry_gaussianPDF.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact h1.mul h2
  rw [lintegral_lintegral_swap hmeas.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  have hc : ∀ S : Set ℝ, MeasurableSet S → (∀ y ∈ S, (d / 2) ^ 2 ≤ (y - g z) ^ 2) →
      ENNReal.ofReal ((d / 2) ^ 2) * ∫⁻ y in S, gaussianPDF y 1 z ∂Q ≤
        ∫⁻ y, ENNReal.ofReal ((y - g z) ^ 2) * gaussianPDF y 1 z ∂Q := by
    intro S hS hle
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' hS fun y hy ↦ ?_) (setLIntegral_le_lintegral S _)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hle y hy)) _
  by_cases hgz : g z ≤ m
  · refine le_trans (by gcongr; exact min_le_right _ _) (hc B hB fun y hy ↦ ?_)
    have := hBm hy
    simp only [Set.mem_Ici] at this
    nlinarith
  · rw [not_le] at hgz
    refine le_trans (by gcongr; exact min_le_left _ _) (hc A hA fun y hy ↦ ?_)
    have := hAm hy
    simp only [Set.mem_Iic] at this
    nlinarith

end WitsenhausenRate
