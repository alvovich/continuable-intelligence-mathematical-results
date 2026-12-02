import WignerDilation.OperatorProofs.GUECovariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem holderTriple_double (q : ℝ≥0∞) : ENNReal.HolderTriple (2 * q) (2 * q) q := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    mul_comm (2⁻¹) q⁻¹]
  exact ENNReal.add_halves _

theorem memLp_mul_all_finite_exponents {A : Type*} [NormedRing A] {f g : Ω → A}
    (hf : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp f q μ)
    (hg : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp g q μ)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun ω ↦ f ω * g ω) q μ := by
  let : ENNReal.HolderTriple (2 * q) (2 * q) q := holderTriple_double q
  have hqt : 2 * q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hq
  exact (hg _ hqt).mul' (hf _ hqt)

private theorem memLp_gueMatrix {N : ℕ} {g : (Fin N × Fin N) → Ω → ℝ}
    (hg : ∀ a, HasLaw (g a) (gaussianReal 0 1) μ) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun ω ↦ gueMatrix (fun a ↦ g a ω)) q μ := by
  let coeff (a : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ := gueEntryCoeff a
  have hfun : (fun ω ↦ gueMatrix (fun a ↦ g a ω)) = fun ω ↦ ∑ a, g a ω • coeff a := by
    funext ω
    ext i j
    simp only [gueMatrix_entry_eq_sum_coeff, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    change (g a ω : ℂ) * gueEntryCoeff a i j = g a ω • gueEntryCoeff a i j
    exact Complex.real_smul.symm
  rw [hfun]
  refine memLp_finsetSum Finset.univ fun a _ ↦ ?_
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (coeff a)
  exact L.comp_memLp' ((hg a).hasGaussianLaw.memLp hq)

/-- All trace powers of the actual independent GUE square-sum are integrable.

The proof only needs the original marginal laws. Independence is used in the
Wick moment calculation, after integrability of the finite expansion. -/
theorem integrable_trace_gueSquareSum_pow [IsFiniteMeasure μ] {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ)
    (hg : ∀ a, HasLaw (g a) (gaussianReal 0 1) μ) (p : ℕ) :
    Integrable (fun ω ↦
      Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i, a) ω) *
        gueMatrix (fun a ↦ g (i, a) ω)) ^ p)) μ := by
  let A (i : Fin d) (ω : Ω) := gueMatrix (fun a ↦ g (i, a) ω)
  let Q (ω : Ω) := ∑ i, A i ω * A i ω
  have hA (i : Fin d) (q : ℝ≥0∞) (hq : q ≠ ⊤) : MemLp (A i) q μ :=
    memLp_gueMatrix (fun a ↦ hg (i, a)) q hq
  have hQ (q : ℝ≥0∞) (hq : q ≠ ⊤) : MemLp Q q μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_mul_all_finite_exponents (hA i) (hA i) q hq
  have hpow (k : ℕ) : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp (fun ω ↦ Q ω ^ k) q μ := by
    induction k with
    | zero =>
      intro q _
      simpa only [pow_zero] using memLp_const (μ := μ) (p := q) (1 : Matrix (Fin N) (Fin N) ℂ)
    | succ k ih =>
      intro q hq
      simp only [pow_succ]
      exact memLp_mul_all_finite_exponents ih hQ q hq
  let trac := (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
  apply memLp_one_iff_integrable.mp
  exact trac.comp_memLp' (hpow p 1 ENNReal.one_ne_top)

/-- Real parts of the trace moments are integrable for the original GUE marginal laws. -/
theorem integrable_realTrace_gueSquareSum_pow [IsFiniteMeasure μ] {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ)
    (hg : ∀ a, HasLaw (g a) (gaussianReal 0 1) μ) (p : ℕ) :
    Integrable (fun ω ↦
      (Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i, a) ω) *
        gueMatrix (fun a ↦ g (i, a) ω)) ^ p)).re) μ :=
  (integrable_trace_gueSquareSum_pow g hg p).re

end WignerDilation.OperatorProofs
