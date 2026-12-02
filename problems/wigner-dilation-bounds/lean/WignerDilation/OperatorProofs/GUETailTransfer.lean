import WignerDilation.OperatorProofs.GUESigns

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The upper tail of the norm of a single variance-normalized GUE at each positive size. -/
noncomputable def gueNormUpperTail (N : ℕ) (r : ℝ) : ℝ≥0∞ :=
  standardGaussianCoordinates (Fin N × Fin N) {x | r ≤ ‖gueMatrix x‖}

private theorem measurableSet_gueNormUpperTail (N : ℕ) (r : ℝ) :
    MeasurableSet {x : Fin N × Fin N → ℝ | r ≤ ‖gueMatrix x‖} := by
  have h : Continuous (gueMatrix (N := N)) := (gueMatrixLinear N).continuous_of_finiteDimensional
  exact measurableSet_le measurable_const h.norm.measurable

/-- For each vertex, the norm upper-tail probability is the one-matrix GUE upper-tail
probability rescaled by `sqrt d`. -/
theorem measure_signedSum_normUpperTail_gue {d N : ℕ} (hd : 0 < d)
    {g : Fin d × (Fin N × Fin N) → Ω → ℝ} (hi : iIndepFun g μ)
    (hg : ∀ p, HasLaw (g p) (gaussianReal 0 1) μ) (ε : Signs (Fin d)) (r : ℝ) :
    μ {ω | Real.sqrt d * r ≤ ‖signedSum (fun i ↦ gueMatrix (fun p ↦ g (i, p) ω)) ε‖} =
      gueNormUpperTail N r := by
  obtain ⟨h, hh, hEq⟩ := signedSum_gue_has_standardCoordinates hd hi hg ε
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs := Real.sqrt_pos.mpr hd'
  change μ {ω | Real.sqrt d * r ≤ ‖signedSum (fun i ↦ gueMatrix (fun p ↦ g (i, p) ω)) ε‖} =
    _
  simp_rw [hEq, norm_smul, Real.norm_of_nonneg hs.le, mul_le_mul_iff_right₀ hs]
  exact (hasLaw_gaussianCoordinates hh).measure_eq (measurableSet_gueNormUpperTail N r)

/-- Summable one-matrix norm upper tails suffice for the almost-sure signed maximum upper bound.
This is the reduction to a scalar GUE norm estimate, which is tracked separately. -/
theorem ae_eventually_signNormMax_gue_lt_of_summable_tail {d : ℕ} (hd : 0 < d)
    {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N p, HasLaw (g N p) (gaussianReal 0 1) μ)
    {r : ℝ} (hr : (∑' N, gueNormUpperTail (N + 1) r) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      signNormMax (fun i ↦ gueMatrix (fun p ↦ g N (i, p) ω)) < Real.sqrt d * r := by
  let X (N : ℕ) (ω : Ω) (i : Fin d) := gueMatrix (fun p ↦ g N (i, p) ω)
  let s (ε : Signs (Fin d)) (N : ℕ) :=
    {ω | Real.sqrt d * r ≤ ‖signedSum (X N ω) ε‖}
  have hVertex (ε : Signs (Fin d)) : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ω ∉ s ε N := by
    apply MeasureTheory.ae_eventually_notMem
    simpa only [s, X, measure_signedSum_normUpperTail_gue hd (hi _) (hg _)] using hr
  filter_upwards [ae_all_iff.2 hVertex] with ω hω
  have hfin : ∀ᶠ N in atTop, ∀ ε : Signs (Fin d), ω ∉ s ε N :=
    eventually_all.2 hω
  filter_upwards [hfin] with N hN
  unfold signNormMax
  apply (Finset.sup'_lt_iff _).mpr
  intro ε _
  exact lt_of_not_ge (hN ε)

end WignerDilation.OperatorProofs
