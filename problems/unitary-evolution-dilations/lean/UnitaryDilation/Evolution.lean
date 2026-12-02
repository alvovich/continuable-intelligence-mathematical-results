import Mathlib.Analysis.InnerProductSpace.Adjoint
import UnitaryDilation.AdjointContinuity

open ContinuousLinearMap Filter Topology

namespace UnitaryDilation

universe u

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `Δ = {(t, s) : 0 ≤ s ≤ t ≤ b}`. -/
def Delta (b : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

/-- Evolution family on `Δ`: laws (i), (ii) and sot-continuity (iii). -/
structure IsEvolutionFamily (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) : Prop where
  diag : ∀ t ∈ Set.Icc 0 b, T t t = 1
  comp : ∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ b → T t s ∘L T s r = T t r
  sot : ∀ v : H, ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2 v) (Delta b)

/-- Contractivity on `Δ`. -/
def IsContractiveOn (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) : Prop :=
  ∀ p ∈ Delta b, ‖T p.1 p.2‖ ≤ 1

variable [CompleteSpace H]

/-- A unitary dilation: a Hilbert space `H'`, an isometry `r : H → H'` and an
evolution family `U` of unitaries on `H'` with `T (t, s) = r† U (t, s) r` on `Δ`. -/
def HasUnitaryDilation (b : ℝ) (T : ℝ → ℝ → H →L[𝕜] H) : Prop :=
  ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace 𝕜 H') (_ : CompleteSpace H')
    (r : H →ₗᵢ[𝕜] H') (U : ℝ → ℝ → H' →L[𝕜] H'),
    IsEvolutionFamily b U ∧ (∀ p ∈ Delta b, U p.1 p.2 ∈ unitary (H' →L[𝕜] H')) ∧
    ∀ p ∈ Delta b,
      T p.1 p.2 = r.toContinuousLinearMap.adjoint ∘L U p.1 p.2 ∘L r.toContinuousLinearMap

/-- A family with a unitary dilation has a norm continuous adjoint family
`s ↦ T (c, s)† v` on `[0, c]`, for every `c ∈ (0, b]` and every `v`. -/
theorem adjoint_continuousOn_of_hasUnitaryDilation {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (h : HasUnitaryDilation.{u} b T) (c : ℝ) (hc : 0 < c) (hcb : c ≤ b) (v : H) :
    ContinuousOn (fun s => (T c s).adjoint v) (Set.Icc 0 c) := by
  obtain ⟨H', _, _, _, r, U, hU, hUn, hdil⟩ := h
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) c, ((c, s) : ℝ × ℝ) ∈ Delta b := fun s hs => ⟨hs.1, hs.2, hcb⟩
  have hV : ∀ x : H', ContinuousOn (fun s => U c s x) (Set.Icc 0 c) := by
    intro x
    have h1 : ContinuousOn (fun s : ℝ => ((c, s) : ℝ × ℝ)) (Set.Icc 0 c) :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hU.sot x).comp h1 hmem
  have h := lemma_N c hc (fun s => U c s) (fun s hs => hUn (c, s) (hmem s hs)) hV
    r.toContinuousLinearMap v
  refine h.congr ?_
  intro s hs
  simp only []
  rw [hdil (c, s) (hmem s hs)]

end UnitaryDilation

/-! Evolution families and their unitary dilations. -/
