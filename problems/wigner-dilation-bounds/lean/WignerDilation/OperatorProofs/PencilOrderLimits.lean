import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Order.LiminfLimsup

/-! # Order tests for norm limits of shifted self-adjoint pencils -/

open Filter
open scoped Topology

namespace WignerDilation.OperatorProofs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem scalar_selfAdjoint (r : ℝ) : IsSelfAdjoint (algebraMap ℝ A r) :=
  IsSelfAdjoint.algebraMap A (by simp [IsSelfAdjoint])

/-- A norm upper bound on a shifted self-adjoint element certifies its positivity. -/
theorem nonneg_of_shifted_norm_le {P : A} (hP : IsSelfAdjoint P) {r : ℝ}
    (h : ‖algebraMap ℝ A r - P‖ ≤ r) : 0 ≤ P := by
  have hs : IsSelfAdjoint (algebraMap ℝ A r - P) := (scalar_selfAdjoint r).sub hP
  have shift := hs.le_algebraMap_norm_self.trans (algebraMap_mono A h)
  have hp := sub_nonneg.mpr shift
  convert hp using 1
  abel

/-- A positive element with bounded norm has the corresponding shifted norm bound. -/
theorem shifted_norm_le_of_nonneg {P : A} (hP : 0 ≤ P) {r : ℝ} (hr : ‖P‖ ≤ r) :
    ‖algebraMap ℝ A r - P‖ ≤ r := by
  have hr₀ := (norm_nonneg _).trans hr
  have hp : P ≤ algebraMap ℝ A r :=
    (IsSelfAdjoint.of_nonneg hP).le_algebraMap_norm_self.trans (algebraMap_mono A hr)
  have hs := sub_nonneg.mpr hp
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hr₀ hs).mpr (sub_le_self _ hP)

variable {ι : Type*} {l : Filter ι} {Aseq : ι → Type*}
  [∀ j, CStarAlgebra (Aseq j)] [∀ j, PartialOrder (Aseq j)] [∀ j, StarOrderedRing (Aseq j)]

/-- Positive tests on a dependent sequence of algebras pass to the limit under convergence
of all scalar shifts. Only an eventual norm bound on the approximating tests is needed. -/
theorem pencil_nonneg_of_occasionally_nonneg [l.NeBot] {P : (j : ι) → Aseq j} {Q : A}
    (self : IsSelfAdjoint Q) {r : ℝ}
    (bounded : ∀ᶠ j in l, ‖P j‖ ≤ r) (positive : ∃ᶠ j in l, 0 ≤ P j)
    (convergence : Tendsto (fun j => ‖algebraMap ℝ (Aseq j) r - P j‖) l
      (𝓝 ‖algebraMap ℝ A r - Q‖)) :
    0 ≤ Q := by
  apply nonneg_of_shifted_norm_le self (r := r)
  have often := positive.and_eventually bounded
  exact le_of_tendsto_of_frequently convergence (often.mono fun _ h =>
    shifted_norm_le_of_nonneg h.1 h.2)

/-- A strict positive shift of a limiting positive pencil is eventually positive. -/
theorem eventually_positive_pencil_shift {P : (j : ι) → Aseq j} {Q : A}
    (hP : ∀ j, IsSelfAdjoint (P j)) (hQ : 0 ≤ Q) {r δ : ℝ}
    (bound : ‖Q‖ ≤ r) (hδ : 0 < δ)
    (convergence : Tendsto (fun j => ‖algebraMap ℝ (Aseq j) r - P j‖) l
      (𝓝 ‖algebraMap ℝ A r - Q‖)) :
    ∀ᶠ j in l, 0 ≤ P j + algebraMap ℝ (Aseq j) δ := by
  have h := shifted_norm_le_of_nonneg hQ bound
  have small := convergence.eventually_lt_const (show ‖algebraMap ℝ A r - Q‖ < r + δ by linarith)
  filter_upwards [small] with j hj
  apply nonneg_of_shifted_norm_le ((hP j).add (scalar_selfAdjoint δ)) (r := r + δ)
  rw [map_add, show algebraMap ℝ (Aseq j) r + algebraMap ℝ (Aseq j) δ -
      (P j + algebraMap ℝ (Aseq j) δ) = algebraMap ℝ (Aseq j) r - P j by abel]
  exact hj.le

end WignerDilation.OperatorProofs
