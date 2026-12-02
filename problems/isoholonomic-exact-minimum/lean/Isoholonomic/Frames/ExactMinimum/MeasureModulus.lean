import Isoholonomic.Frames.ExactMinimum.WeakIntegral

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace IsoholonomicDirectMinimizer

section Holder

variable {T G : Type*} [MeasurableSpace T] [NormedAddCommGroup G]
variable {μ : Measure T} [IsFiniteMeasure μ]

/-- The (L¹) mass on a set is bounded by its square-root measure times the (L²) norm. -/
theorem integral_norm_L2_le (u : Lp G 2 μ) (s : Set T) (hs : MeasurableSet s) :
    (∫ t in s, ‖u t‖ ∂μ) ≤ Real.sqrt (μ.real s) * ‖u‖ := by
  let v : Lp ℝ 2 μ := ((Lp.memLp u).norm).toLp (fun t => ‖u t‖)
  have hv : (fun t => v t) =ᵐ[μ.restrict s] fun t => ‖u t‖ :=
    (MemLp.coeFn_toLp ((Lp.memLp u).norm)).filter_mono (ae_mono Measure.restrict_le_self)
  have hvnorm : ‖v‖ = ‖u‖ := by
    dsimp only [v]
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have hμs : μ s ≠ ⊤ := (measure_lt_top μ s).ne
  let e : Lp ℝ 2 μ := indicatorConstLp 2 hs hμs (1 : ℝ)
  have henorm : ‖e‖ = Real.sqrt (μ.real s) := by
    dsimp only [e]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  rw [← integral_congr_ae hv, ← L2.inner_indicatorConstLp_one hs hμs v]
  simpa only [hvnorm, henorm] using real_inner_le_norm e v

end Holder

section MeasureVariation

variable {T E F : Type*} [PseudoMetricSpace T] [LinearOrder T] [MeasurableSpace T] [BorelSpace T]
variable [SecondCountableTopology T]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure T} [IsFiniteMeasure μ]

/-- A bounded trajectory solving an integral equation over nested sets satisfies a square-root
modulus whenever the measures of the set increments are bounded by the endpoint distances. -/
theorem dist_integralCurve_le_sqrt
    (B : F →L[ℝ] E →L[ℝ] F) (s : T → Set T) (hs : ∀ t, MeasurableSet (s t))
    (hNest : Monotone s) (hMeasure : ∀ a b, a ≤ b → μ.real (s b \ s a) ≤ dist a b)
    (t₀ : T) (Q : C(T, F)) (u : Lp E 2 μ) (M R : ℝ)
    (hM : ∀ t, ‖Q t‖ ≤ M) (hR : ‖u‖ ≤ R)
    (hEq : ∀ t, Q t = Q t₀ + ∫ z in s t, B (Q z) (u z) ∂μ) (a b : T) :
    dist (Q a) (Q b) ≤ (‖B‖ * M * R) * Real.sqrt (dist a b) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀)
  have huInt : Integrable (fun t => u t) μ := (Lp.memLp u).integrable (by norm_num)
  have hInt : Integrable (fun t => B (Q t) (u t)) μ :=
    B.integrable_of_bilin_of_bdd_left M Q.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) huInt
  have hone (x y : T) (hxy : x ≤ y) :
      dist (Q y) (Q x) ≤ (‖B‖ * M * R) * Real.sqrt (dist x y) := by
    let D := s y \ s x
    have hD : MeasurableSet D := (hs y).diff (hs x)
    have hDint : (∫ t in D, B (Q t) (u t) ∂μ) =
        (∫ t in s y, B (Q t) (u t) ∂μ) - ∫ t in s x, B (Q t) (u t) ∂μ :=
      setIntegral_sdiff (hs x) hInt.restrict (hNest hxy)
    have hdiff : Q y - Q x = ∫ t in D, B (Q t) (u t) ∂μ := by
      rw [hEq y, hEq x, add_sub_add_left_eq_sub, hDint]
    have hB0 : 0 ≤ ‖B‖ * M := mul_nonneg (norm_nonneg B) hM0
    have hNorm (t : T) : ‖B (Q t) (u t)‖ ≤ (‖B‖ * M) * ‖u t‖ := by
      apply (B.le_opNorm₂ (Q t) (u t)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg B))
        (norm_nonneg _)
    calc
      _ = ‖∫ t in D, B (Q t) (u t) ∂μ‖ := by rw [dist_eq_norm, hdiff]
      _ ≤ ∫ t in D, ‖B (Q t) (u t)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in D, (‖B‖ * M) * ‖u t‖ ∂μ :=
        integral_mono hInt.restrict.norm (huInt.restrict.norm.const_mul _) hNorm
      _ = (‖B‖ * M) * ∫ t in D, ‖u t‖ ∂μ := integral_const_mul _ _
      _ ≤ (‖B‖ * M) * (Real.sqrt (μ.real D) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_L2_le u D hD) hB0
      _ ≤ (‖B‖ * M) * (Real.sqrt (dist x y) * R) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        exact mul_le_mul (Real.sqrt_le_sqrt (hMeasure x y hxy)) hR (norm_nonneg _)
          (Real.sqrt_nonneg _)
      _ = _ := by ring
  rcases le_total a b with hab | hba
  · rw [dist_comm (Q a) (Q b)]
    exact hone a b hab
  · rw [dist_comm a b]
    exact hone b a hba

end MeasureVariation

section Equicontinuity

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A common square-root modulus yields equicontinuity of a whole sequence. -/
theorem equicontinuous_of_sqrt_bound (Q : ℕ → X → Y) (C : ℝ)
    (h : ∀ n a b, dist (Q n a) (Q n b) ≤ C * Real.sqrt (dist a b)) :
    Equicontinuous Q := by
  intro a
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hcont : Continuous (fun x : ℝ => C * Real.sqrt x) :=
    continuous_const.mul Real.continuous_sqrt
  have hz : Tendsto (fun x : ℝ => C * Real.sqrt x) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto (0 : ℝ)
  obtain ⟨δ, hδ, hmod⟩ := Metric.tendsto_nhds_nhds.mp hz ε hε
  refine ⟨δ, hδ, fun b hb n => (h n a b).trans_lt ?_⟩
  have hb' : dist (dist a b) (0 : ℝ) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := a) (y := b)), dist_comm a b] using hb
  exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hmod hb')

end Equicontinuity

end IsoholonomicDirectMinimizer

#print axioms IsoholonomicDirectMinimizer.integral_norm_L2_le
#print axioms IsoholonomicDirectMinimizer.dist_integralCurve_le_sqrt
#print axioms IsoholonomicDirectMinimizer.equicontinuous_of_sqrt_bound
