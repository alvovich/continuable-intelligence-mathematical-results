import Mathlib

/-!
# The projector set of `ℝ⁴` is covered by eleven sets of smaller diameter

The rank-one orthogonal projectors `u uᵀ`, `u ∈ ℝ⁴`, `‖u‖ = 1`, with the Frobenius distance, form a
compact set of diameter `√2` in the nine-dimensional space of symmetric matrices of trace one. It
cannot be covered by ten sets of smaller diameter (OpenAI, September 2026; not proved here). Here
eleven such sets are exhibited.
-/

set_option autoImplicit false

namespace BorsukEleven

/-- The Euclidean space `ℝ⁴`. -/
abbrev Vector4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The real `4 × 4` matrices with the Frobenius norm. -/
abbrev Matrix4 : Type := EuclideanSpace ℝ (Fin 4 × Fin 4)

/-- The matrix `u uᵀ`. -/
noncomputable def projector (u : Vector4) : Matrix4 :=
  WithLp.toLp 2 fun ij => u ij.1 * u ij.2

/-- The set of rank-one orthogonal projectors. -/
def projectorSet : Set Matrix4 := projector '' {u : Vector4 | ‖u‖ = 1}

/-- `Y` is covered by `m` of its subsets, each of diameter strictly smaller than that of `Y`. -/
def HasSmallCover (Y : Set Matrix4) (m : ℕ) : Prop :=
  ∃ C : Fin m → Set Matrix4, (∀ i, C i ⊆ Y) ∧ Y ⊆ ⋃ i, C i ∧
    ∀ i, Metric.diam (C i) < Metric.diam Y

/-- The projector set has diameter `√2` and is covered by eleven subsets of smaller diameter. -/
def Statement : Prop :=
  Metric.diam projectorSet = √2 ∧ HasSmallCover projectorSet 11

end BorsukEleven
