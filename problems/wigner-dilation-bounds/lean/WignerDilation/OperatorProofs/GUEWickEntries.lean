import WignerDilation.OperatorProofs.WickOrbitCoefficients
import WignerDilation.OperatorProofs.GUECovariance

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable def colorEntryCoeff {d N : ℕ} (r : Fin d) (i j : Fin N)
    (s : Fin d × (Fin N × Fin N)) : ℂ :=
  if s.1 = r then gueEntryCoeff s.2 i j else 0

private theorem colorEntry_eq_sum {d N : ℕ} (g : Fin d × (Fin N × Fin N) → ℝ)
    (r : Fin d) (i j : Fin N) :
    gueMatrix (fun p ↦ g (r,p)) i j =
      ∑ s : Fin d × (Fin N × Fin N), (g s : ℂ) * colorEntryCoeff r i j s := by
  rw [gueMatrix_entry_eq_sum_coeff]
  conv_rhs => rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single r]
  · simp [colorEntryCoeff]
  · intro x _ hx
    simp [colorEntryCoeff, hx]
  · simp

private theorem sum_colorEntry_coeff_mul {d N : ℕ} (r s : Fin d) (i j k l : Fin N) :
    ∑ x : Fin d × (Fin N × Fin N), colorEntryCoeff r i j x * colorEntryCoeff s k l x =
      if r = s ∧ i = l ∧ j = k then (N : ℂ)⁻¹ else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : r = s
  · subst s
    simp only [true_and]
    rw [← sum_gueEntryCoeff_mul, Finset.sum_eq_single r]
    · simp [colorEntryCoeff]
    · intro x _ hx
      simp [colorEntryCoeff, hx]
    · simp
  · rw [if_neg (fun hp ↦ h hp.1)]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro p _
    by_cases hx : x = r
    · subst x
      simp [colorEntryCoeff, h]
    · simp [colorEntryCoeff, hx]

private theorem memLp_gue_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ)
    (r : Fin d) (i j : Fin N) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun ω ↦ gueMatrix (fun p ↦ g (r,p) ω) i j) q μ := by
  have hfun : (fun ω ↦ gueMatrix (fun p ↦ g (r,p) ω) i j) =
      fun ω ↦ ∑ t, (g t ω : ℂ) * colorEntryCoeff r i j t :=
    funext (fun ω ↦ colorEntry_eq_sum (fun t ↦ g t ω) r i j)
  rw [hfun]
  exact memLp_finsetSum Finset.univ fun a _ ↦
    (Complex.ofRealCLM.comp_memLp' ((hg a).hasGaussianLaw.memLp hq)).mul_const _

/-- Every finite entry-product of the literal GUE tuple is integrable. -/
theorem integrable_gue_entry_product {Ω D : Type*} [MeasurableSpace Ω] [Fintype D]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ)
    (r : D → Fin d) (i j : D → Fin N) :
    Integrable (fun ω ↦ ∏ e, gueMatrix (fun p ↦ g (r e,p) ω) (i e) (j e)) μ := by
  classical
  have hp (S : Finset D) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
      MemLp (fun ω ↦ ∏ e ∈ S, gueMatrix (fun p ↦ g (r e,p) ω) (i e) (j e)) q μ := by
    induction S using Finset.induction_on generalizing q with
    | empty => simpa only [Finset.prod_empty] using memLp_const (1 : ℂ)
    | @insert e S he ih =>
      simp only [Finset.prod_insert he]
      exact memLp_mul_all_finite_exponents (memLp_gue_entry g hg (r e) (i e) (j e)) ih q hq
  exact memLp_one_iff_integrable.mp (hp Finset.univ 1 ENNReal.one_ne_top)

open Classical in
/-- Exact pairing expansion of a product of entries of the original independent GUE matrices. -/
theorem integral_gue_entry_product_eq_pairings {Ω D : Type*} [MeasurableSpace Ω] [Fintype D]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ) (hI : iIndepFun g μ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ)
    (r : D → Fin d) (i j : D → Fin N) :
    ∫ ω, ∏ e, gueMatrix (fun p ↦ g (r e,p) ω) (i e) (j e) ∂μ =
      ∑ a : {a : Perm D // IsWickPair a}, ∏ q : PairOrbit a.1,
        let x := pairOrbitRep q
        let y := a.1 x
        if r x = r y ∧ i x = j y ∧ j x = i y then (N : ℂ)⁻¹ else 0 := by
  classical
  have hfun (ω : Ω) :
      (∏ e, gueMatrix (fun p ↦ g (r e,p) ω) (i e) (j e)) =
        ∏ e, ∑ t, (g t ω : ℂ) * colorEntryCoeff (r e) (i e) (j e) t :=
    Finset.prod_congr rfl (fun e _ ↦ colorEntry_eq_sum (fun t ↦ g t ω) (r e) (i e) (j e))
  simp only [hfun]
  rw [integral_gaussian_linearForms_eq_sum_pairings g hI hg]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_compatible_wick_coefficients a.2]
  apply Finset.prod_congr rfl
  intro q _
  exact sum_colorEntry_coeff_mul _ _ _ _ _ _

end WignerDilation.OperatorProofs
