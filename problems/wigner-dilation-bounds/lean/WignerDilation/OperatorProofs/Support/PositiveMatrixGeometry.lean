import WignerDilation.Support.PositiveMoments
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension

open WignerDilation.Support

/-! # Compact positive matrix moment geometry in the spectral operator norm -/

namespace WignerDilation.OperatorProofs.Support.PositiveMatrixGeometry

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The spectral operator norm of a positive matrix is bounded by its ordinary trace. -/
theorem norm_le_trace (A : Matrix Q Q ℂ) (hA : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  classical
  cases isEmpty_or_nonempty Q with
  | inl h =>
    have hz : A = 0 := Subsingleton.elim _ _
    simp [hz]
  | inr h =>
    have hm := CStarAlgebra.norm_mem_spectrum_of_nonneg hA.nonneg
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hm
    obtain ⟨i, hi⟩ := hm
    rw [← hi, hA.isHermitian.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Positive trace sublevels use the actual PSD cone. -/
def traceSublevel (t : ℝ) : Set (Matrix Q Q ℂ) := {A | A.PosSemidef ∧ A.trace.re ≤ t}

omit [DecidableEq Q] in
/-- Positive trace sublevels are compact, also for negative budgets or the zero-size matrix. -/
theorem traceSublevel_isCompact (t : ℝ) : IsCompact (traceSublevel (Q := Q) t) := by
  classical
  apply Metric.isCompact_of_isClosed_isBounded
  · exact PositiveMoments.isClosed_positive.inter
      (isClosed_le (Complex.continuous_re.comp continuous_id.matrix_trace) continuous_const)
  · apply (Metric.isBounded_closedBall (x := (0 : Matrix Q Q ℂ)) (r := t)).subset
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_trace A hA.1).trans hA.2

/-- The order radius implies the corresponding spectral norm bound for a Hermitian matrix. -/
theorem norm_le_of_order_bounds (A : Matrix Q Q ℂ) (hA : A.IsHermitian) (r : ℝ)
    (hr : 0 ≤ r) (hlo : (-r) • (1 : Matrix Q Q ℂ) ≤ A)
    (hhi : A ≤ r • (1 : Matrix Q Q ℂ)) : ‖A‖ ≤ r := by
  classical
  cases isEmpty_or_nonempty Q with
  | inl h =>
    have hz : A = 0 := Subsingleton.elim _ _
    simpa [hz] using hr
  | inr h =>
    have hn := (IsGreatest.norm_cfc (id : ℝ → ℝ) A continuousOn_id hA.isSelfAdjoint).1
    rw [cfc_id ℝ A hA.isSelfAdjoint] at hn
    obtain ⟨s, hs, he⟩ := hn
    have hl : algebraMap ℝ (Matrix Q Q ℂ) (-r) ≤ A := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hlo
    have hu : A ≤ algebraMap ℝ (Matrix Q Q ℂ) r := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hhi
    rw [← he]
    exact abs_le.mpr ⟨(algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mp hl s hs,
      (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mp hu s hs⟩

end

end WignerDilation.OperatorProofs.Support.PositiveMatrixGeometry
