import WignerDilation.OperatorProofs.GUECyclicMoments
import WignerDilation.OperatorProofs.GUETraceIntegrable
import WignerDilation.OperatorProofs.DoubledWord
import WignerDilation.OperatorProofs.MatrixTracePaths

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv Matrix MeasureTheory ProbabilityTheory

set_option maxHeartbeats 2000000 in
-- Comparing two presentations of the same nested finite sum needs extra instance reduction.
open Classical in
/-- The finite-size moment expansion of the original square sum of independent GUE matrices. -/
theorem integral_trace_gueSquareSum_succ_eq_colored_pairings {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ) (hI : iIndepFun g μ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ) (p : ℕ) :
    let gamma := finRotate (2 * (p + 1))
    (∫ ω, Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i,a) ω) *
      gueMatrix (fun a ↦ g (i,a) ω)) ^ (p + 1)) ∂μ) =
      ∑ pa : {a : Perm (Fin (2 * (p + 1))) // IsWickPair a}, ∑ c : Fin (p + 1) → Fin d,
        if ∀ e, doubledColor c (pa.1 e) = doubledColor c e then
          (N : ℂ) ^ Nat.card (Quotient (Perm.SameCycle.setoid (gamma * pa.1))) *
            ((N : ℂ)⁻¹) ^ (p + 1)
        else 0 := by
  classical
  dsimp only
  let X (ω : Ω) (i : Fin d) := gueMatrix (fun a ↦ g (i,a) ω)
  have hpoint (ω : Ω) :
      Matrix.trace ((∑ i, X ω i * X ω i) ^ (p + 1)) =
        ∑ c : Fin (p + 1) → Fin d,
          ∑ v : Fin (2 * (p + 1)) → Fin N,
            ∏ e : Fin (2 * (p + 1)),
              (X ω (doubledColor c e)) (v e) (v (finRotate (2 * (p + 1)) e)) := by
    rw [squareSum_pow_eq_sum_doubled_words, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact trace_matrix_word_paths (k := 2 * p + 1) (X := fun e ↦ X ω (doubledColor c e))
  change (∫ ω, Matrix.trace ((∑ i, X ω i * X ω i) ^ (p + 1)) ∂μ) = _
  simp only [hpoint]
  refine (gue_cyclic_moment (D := Fin (2 * (p + 1))) (C := Fin (p + 1) → Fin d)
    (p := p + 1) (Fintype.card_fin _) (finRotate (2 * (p + 1))) g hI hg doubledColor).trans ?_
  apply Finset.sum_congr rfl
  intro pa _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : ∀ e, doubledColor c (pa.1 e) = doubledColor c e
  · simp only [if_pos hc]
  · simp only [if_neg hc]

open Classical in
/-- The corresponding formula for the expected real trace used by the norm tail bound. -/
theorem integral_realTrace_gueSquareSum_succ_eq_colored_pairings {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {d N : ℕ}
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ) (hI : iIndepFun g μ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ) (p : ℕ) :
    let gamma := finRotate (2 * (p + 1))
    (∫ ω, (Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i,a) ω) *
      gueMatrix (fun a ↦ g (i,a) ω)) ^ (p + 1))).re ∂μ) =
      ∑ pa : {a : Perm (Fin (2 * (p + 1))) // IsWickPair a}, ∑ c : Fin (p + 1) → Fin d,
        if ∀ e, doubledColor c (pa.1 e) = doubledColor c e then
          (N : ℝ) ^ Nat.card (Quotient (Perm.SameCycle.setoid (gamma * pa.1))) *
            ((N : ℝ)⁻¹) ^ (p + 1)
        else 0 := by
  classical
  dsimp only
  rw [show (∫ ω, (Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i,a) ω) *
      gueMatrix (fun a ↦ g (i,a) ω)) ^ (p + 1))).re ∂μ) =
      (∫ ω, Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i,a) ω) *
        gueMatrix (fun a ↦ g (i,a) ω)) ^ (p + 1)) ∂μ).re from
    integral_re (integrable_trace_gueSquareSum_pow g hg (p + 1))]
  rw [integral_trace_gueSquareSum_succ_eq_colored_pairings g hI hg p]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro pa _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · let k := Nat.card (Quotient (Perm.SameCycle.setoid (finRotate (2 * (p + 1)) * pa.1)))
    have hc : (N : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (p + 1) =
        ((N : ℝ) ^ k * ((N : ℝ)⁻¹) ^ (p + 1) : ℝ) := by push_cast; rfl
    rw [hc, Complex.ofReal_re]
  · rfl

end WignerDilation.OperatorProofs
