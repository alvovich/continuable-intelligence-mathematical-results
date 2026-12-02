import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace EvolutionDilation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `Δ = {(t, s) : 0 ≤ s ≤ t ≤ b}`. -/
def Delta (b : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

/-- An evolution family with joint strong continuity on `Δ`. -/
structure IsEvolutionFamily (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) : Prop where
  diag : ∀ t ∈ Set.Icc 0 b, T t t = 1
  comp : ∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ b → T t s ∘L T s r = T t r
  sot : ∀ v : H, ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2 v) (Delta b)

/-- Contractivity on `Δ`. -/
def IsContractiveOn (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) : Prop :=
  ∀ p ∈ Delta b, ‖T p.1 p.2‖ ≤ 1

end EvolutionDilation
