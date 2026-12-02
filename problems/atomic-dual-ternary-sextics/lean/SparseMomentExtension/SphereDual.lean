import Mathlib.Analysis.SpecialFunctions.Sqrt
import SparseMomentExtension.CompactConic

/-! # Compactness of the real unit sphere -/

open Set
open scoped BigOperators

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ]

/-- The unit sphere for the Euclidean quadratic norm, in ordinary coordinates. -/
def formSphere (κ : Type*) [Fintype κ] : Set (κ → ℝ) :=
  {x | (∑ j, x j ^ 2) = 1}

theorem isCompact_formSphere : IsCompact (formSphere κ) := by
  let box : Set (κ → ℝ) := {x | ∀ j, x j ∈ Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hs : IsClosed (formSphere κ) := isClosed_eq (by fun_prop) continuous_const
  refine hbox.of_isClosed_subset hs ?_
  intro x hx j
  have hle : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
  rw [show (∑ i, x i ^ 2) = 1 from hx] at hle
  exact abs_le.mp (by simpa using hle)

theorem nonempty_formSphere [Nonempty κ] : (formSphere κ).Nonempty := by
  classical
  let t : κ := Classical.choice ‹Nonempty κ›
  refine ⟨Pi.single t 1, ?_⟩
  change (∑ j, ((Pi.single t 1 : κ → ℝ) j) ^ 2) = 1
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end SparseMomentExtension
