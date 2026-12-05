import Mathlib

set_option autoImplicit false

/-!
# When the bound for unions of orthonormal bases is sharp

For a union of `L` orthonormal bases with coherence `M` and spark `Z` one has
`M Z ≥ 1 + 1 / (L - 1)` (R. Gribonval and M. Nielsen). The statement says for which `L ≥ 3` and `M`
this is sharp: equality holds for some union of `L` orthonormal bases with coherence `M`, over the
real or over the complex numbers, if and only if `1 / ((L - 1) M)` is a positive integer.
-/

namespace BasesSharp

open scoped InnerProductSpace

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {κ : Type*}

/-- `z` is the spark of the dictionary `D`: the smallest number of linearly dependent columns. -/
def IsSpark (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (D : κ → E) (z : ℕ) : Prop :=
  IsLeast {k | ∃ s : Finset κ, s.card = k ∧ ¬ LinearIndependent 𝕜 fun c : s => D c} z

/-- `μ` is the coherence of the dictionary `D`: the largest modulus of the inner product of two
different columns. -/
def IsCoherence (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (D : κ → E) (μ : ℝ) : Prop :=
  IsGreatest {r | ∃ c c', c ≠ c' ∧ r = ‖⟪D c, D c'⟫_𝕜‖} μ

/-- The dictionary that is the union of the bases `B l`. -/
noncomputable def union {L : ℕ} {ι : Type*} [Fintype ι] (B : Fin L → OrthonormalBasis ι 𝕜 E) :
    Fin L × ι → E :=
  fun c => B c.1 c.2

end Definitions

/-- Over `𝕜` there is a union of `L` orthonormal bases, in some dimension, with coherence `μ` and
with spark `z` such that `μ z = 1 + 1 / (L - 1)`. -/
def AttainsWith (𝕜 : Type) [RCLike 𝕜] (L : ℕ) (μ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : Fin L → OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (z : ℕ),
    IsSpark 𝕜 (union B) z ∧ IsCoherence 𝕜 (union B) μ ∧ μ * z = 1 + 1 / ((L : ℝ) - 1)

/-- The values of the coherence for which the bound is sharp. -/
def Statement : Prop :=
  ∀ L : ℕ, 3 ≤ L → ∀ μ : ℝ,
    (AttainsWith ℝ L μ ↔ ∃ m : ℕ, 0 < m ∧ μ = 1 / (((L : ℝ) - 1) * m)) ∧
    (AttainsWith ℂ L μ ↔ ∃ m : ℕ, 0 < m ∧ μ = 1 / (((L : ℝ) - 1) * m))

end BasesSharp
