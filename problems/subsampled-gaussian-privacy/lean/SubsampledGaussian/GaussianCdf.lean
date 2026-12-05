import Ehrhard.Interface

/-!
# The standard normal distribution function, and model cases of Ehrhard concavity
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace SubsampledGaussian

open EhrhardInterface

/-- The standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem Phi_eq (x : ℝ) : Phi x = (gaussianReal 0 1).real (Iic x) := cdf_eq_real _ x

/-- The standard Gaussian measure on `Fin k → ℝ`. -/
noncomputable abbrev stdPow (k : ℕ) : Measure (Fin k → ℝ) := EhrhardInterface.stdGaussian k

instance : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

instance (k : ℕ) : IsProbabilityMeasure (EhrhardInterface.stdGaussian k) := by
  unfold EhrhardInterface.stdGaussian; infer_instance

theorem Phi_strictMono : StrictMono Phi := by
  intro x y hxy
  rw [Phi_eq, Phi_eq]
  have hd : (gaussianReal 0 1).real (Iic y)
      = (gaussianReal 0 1).real (Iic x) + (gaussianReal 0 1).real (Ioc x y) := by
    rw [← measureReal_union (by
      rw [Set.disjoint_left]; intro z hz hz'; exact absurd hz'.1 (not_lt.mpr hz)) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic hxy.le]
  have hpos : 0 < (gaussianReal 0 1).real (Ioc x y) := by
    have hop : 0 < (gaussianReal 0 1) (Ioo x y) := by
      rw [pos_iff_ne_zero]
      intro h0
      have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h0
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
      linarith
    have := hop.trans_le (measure_mono Ioo_subset_Ioc_self)
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  linarith

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (by rw [Phi_eq]; exact measureReal_nonneg) (Phi_strictMono (sub_one_lt x))

theorem Phi_lt_one (x : ℝ) : Phi x < 1 :=
  lt_of_lt_of_le (Phi_strictMono (lt_add_one x)) (by rw [Phi_eq]; exact measureReal_le_one)

theorem Phi_continuous : Continuous Phi := by
  have h : Continuous fun x => cdf (gaussianReal 0 1) x := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : Function.leftLim (cdf (gaussianReal 0 1)) x = cdf (gaussianReal 0 1) x := by
      have h2 := (cdf (gaussianReal 0 1)).measure_singleton x
      rw [measure_cdf, measure_singleton] at h2
      have h3 := ENNReal.ofReal_eq_zero.mp h2.symm
      have h4 := (cdf (gaussianReal 0 1)).mono.leftLim_le (le_refl x)
      linarith
    rw [(cdf (gaussianReal 0 1)).mono.continuousAt_iff_leftLim_eq_rightLim, h1,
      StieltjesFunction.rightLim_eq]
  exact h

/-- Values strictly above `Phi u` leave room for a larger quantile. -/
theorem exists_lt_Phi_le {u c : ℝ} (h : Phi u < c) : ∃ w, u < w ∧ Phi w ≤ c := by
  have h1 := (Phi_continuous.tendsto u).eventually (gt_mem_nhds h)
  have h2 : ∀ᶠ w in nhdsWithin u (Ioi u), Phi w < c := h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨w, hw1, hw2⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨w, hw2, hw1.le⟩

/-! ### Model cases of the form of lemma E -/

theorem stdPow_one_real (s : Set ℝ) (hs : MeasurableSet s) :
    (stdPow 1).real {x | x 0 ∈ s} = (gaussianReal 0 1).real s := by
  have h := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).measureReal_preimage
    hs.nullMeasurableSet
  exact h

/-- One convex nondecreasing function: no regularity is needed. -/
theorem ehrhardConcave_one {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (hm : Monotone g) :
    EhrhardConcave (gaussianReal 0 1) g := by
  intro s t u v p hp0 hp1 hu hv
  have hc : Continuous g := by
    rw [← continuousOn_univ]; exact hg.continuousOn isOpen_univ
  have key : ∀ s u : ℝ, cdf (gaussianReal 0 1) u ≤ (gaussianReal 0 1).real {x | g x ≤ s} →
      g u ≤ s := by
    intro s u h
    by_contra hcon
    push Not at hcon
    have hev := (hc.tendsto u).eventually (lt_mem_nhds hcon)
    have hev2 : ∀ᶠ w in nhdsWithin u (Iio u), s < g w := hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw1, hw2⟩ := (hev2.and self_mem_nhdsWithin).exists
    have hsub : {x | g x ≤ s} ⊆ Iic w := by
      intro x hx
      by_contra hxw
      have : g w ≤ g x := hm (not_le.mp hxw).le
      have hx' : g x ≤ s := hx
      linarith
    have h1 := measureReal_mono (μ := gaussianReal 0 1) hsub
    rw [← Phi_eq] at h1
    exact absurd (h.trans h1) (not_le.mpr (Phi_strictMono hw2))
  have h1 := key s u hu
  have h2 := key t v hv
  have h3 : g ((1 - p) * u + p * v) ≤ (1 - p) * s + p * t := by
    have := hg.2 (mem_univ u) (mem_univ v) (sub_nonneg.mpr hp1) hp0 (by ring)
    simp only [smul_eq_mul] at this
    nlinarith
  rw [cdf_eq_real]
  exact measureReal_mono fun x hx => (hm hx).trans h3

/-- Affine functions of one variable: equality case, both bounds are affine. -/
theorem cdf_affine {a b : ℝ} (ha : 0 < a) (s : ℝ) :
    (gaussianReal 0 1).real {x | a * x + b ≤ s} = Phi ((s - b) / a) := by
  rw [Phi_eq]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_Iic]
  rw [le_div_iff₀ ha]
  constructor <;> intro h <;> linarith

/-- No summand. -/
theorem ehrhardConcave_zero (g : Fin 0 → ℝ → ℝ) :
    EhrhardConcave (stdPow 0) fun x => ∑ i, g i (x i) := by
  intro s t u v p hp0 hp1 hu hv
  have key : ∀ s u : ℝ, cdf (gaussianReal 0 1) u
      ≤ (stdPow 0).real {x : Fin 0 → ℝ | ∑ i, g i (x i) ≤ s} → 0 ≤ s := by
    intro s u h
    by_contra hcon
    simp only [Finset.univ_eq_empty, Finset.sum_empty, hcon, ofPred_false, measureReal_empty] at h
    exact absurd h (not_le.mpr (Phi_pos u))
  have h1 := key s u hu
  have h2 := key t v hv
  have h3 : 0 ≤ (1 - p) * s + p * t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) h1) (mul_nonneg hp0 h2)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, h3, ofPred_true, probReal_univ]
  exact cdf_le_one _ _

end SubsampledGaussian
