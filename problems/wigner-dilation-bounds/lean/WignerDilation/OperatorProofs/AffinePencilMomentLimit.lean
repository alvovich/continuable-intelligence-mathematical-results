import WignerDilation.OperatorProofs.PencilWordListLimit
import WignerDilation.OperatorProofs.PencilNormalizedTraceExpansion
import WignerDilation.OperatorProofs.FockPencilTrace
import WignerDilation.OperatorProofs.FockSchur

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace CStarAlgebra

/-- All literal normalized trace moments of every fixed affine GUE pencil converge
almost surely to the exact amplified free vacuum moments. -/
theorem ae_tendsto_normalizedTrace_gueAffinePencil
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d k : ℕ} (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ)
    (hI : ∀ N, iIndepFun (g N) μ) (hg : ∀ N j, HasLaw (g N j) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ p : ℕ,
      Tendsto (fun N ↦ normalizedTrace (gueAffinePencil C A (fun q ↦ g N q ω) ^ p)) atTop
        (𝓝 (fockMatrixVacuumFunctional (fockAffinePencil C A ^ p))) := by
  let coeff : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ
    | none => C
    | some i => A i
  filter_upwards [ae_tendsto_normalizedGUEWordList g hI hg] with ω hWord
  intro p
  let w (c : Fin p → Option (Fin d)) := (List.ofFn c).filterMap id
  let T (c : Fin p → Option (Fin d)) := Matrix.trace (List.ofFn fun j ↦ coeff (c j)).prod
  let L (c : Fin p → Option (Fin d)) := (T c * fockWordVacuumList (w c)).re / (k : ℝ)
  let M (N : ℕ) (c : Fin p → Option (Fin d)) :=
    (T c * normalizedGUEWordList (fun q ↦ g N q ω) (w c)).re / (k : ℝ)
  have hSample (N : ℕ) :
      normalizedTrace (gueAffinePencil C A (fun q ↦ g N q ω) ^ p) = ∑ c, M N c :=
    normalizedTrace_gueAffinePencil_pow coeff (fun q ↦ g N q ω) p
  have hFree : fockMatrixVacuumFunctional (fockAffinePencil C A ^ p) = ∑ c, L c := by
    unfold fockAffinePencil
    change fockMatrixVacuumFunctional (affineMatrixPencil semicircular coeff ^ p) = _
    rw [fockMatrixVacuumFunctional_affine_pencil_pow]
    apply Finset.sum_congr rfl
    intro c _
    simp only [L, fockWordVacuumList, w, T, fockWord_filter_optional]
  simp only [hSample, hFree]
  apply tendsto_finsetSum
  intro c _
  have h := (tendsto_const_nhds (x := T c)).mul (hWord (w c))
  have h' := Complex.continuous_re.continuousAt.tendsto.comp h
  exact h'.div_const _

end WignerDilation.OperatorProofs
