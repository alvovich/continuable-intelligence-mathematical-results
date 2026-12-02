import WignerDilation.OperatorProofs.FockWickCorrespondence
import WignerDilation.OperatorProofs.PencilWordAlmostSure
import WignerDilation.OperatorProofs.PencilOddVariance

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace

/-- Normalized trace of a list of actual ensemble coordinates, in the given order. -/
noncomputable def normalizedGUEWordList {d N : ℕ} (g : Fin d × (Fin N × Fin N) → ℝ)
    (w : List (Fin d)) : ℂ :=
  (N : ℂ)⁻¹ * Matrix.trace (w.map (fun i ↦ gueMatrix (fun q ↦ g (i, q)))).prod

/-- Complex vacuum value of an ordered word in the original semicircular family. -/
noncomputable def fockWordVacuumList {d : ℕ} (w : List (Fin d)) : ℂ :=
  ⟪vacuumVector, (w.map semicircular).prod vacuumVector⟫_ℂ

private theorem ae_tendsto_odd_normalizedGUEWord
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} (hm : Odd (m + 1))
    (g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ)
    (hI : ∀ N, iIndepFun (g N) μ) (hg : ∀ N j, HasLaw (g N j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ normalizedGUEWord (fun q ↦ g N q ω) c) atTop (𝓝 0) := by
  exact ae_tendsto_zero_of_square_deviation_bound _ _
    (fun N ↦ (normalizedGUEWord_odd_square_bound (Nat.succ_pos N) hm (g N) (hI N) (hg N) c).1)
    (fun N ↦ by
      simpa only [Nat.cast_succ] using
        (normalizedGUEWord_odd_square_bound (Nat.succ_pos N) hm (g N) (hI N) (hg N) c).2)

/-- Simultaneously for every finite ordered word, actual GUE normalized traces
converge almost surely to the corresponding free vacuum expectations. -/
theorem ae_tendsto_normalizedGUEWordList
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ)
    (hI : ∀ N, iIndepFun (g N) μ) (hg : ∀ N j, HasLaw (g N j) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ w : List (Fin d),
      Tendsto (fun N ↦ normalizedGUEWordList (fun q ↦ g N q ω) w) atTop
        (𝓝 (fockWordVacuumList w)) := by
  apply ae_all_iff.2
  intro w
  cases w with
  | nil =>
    have hv : fockWordVacuumList (d := d) [] = 1 := by
      simp [fockWordVacuumList, inner_self_eq_norm_sq_to_K, norm_vacuumVector]
    filter_upwards with ω
    have hG (N : ℕ) : normalizedGUEWordList (fun q ↦ g N q ω) [] = 1 := by
      have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      simp [normalizedGUEWordList, Matrix.trace_one, hN]
    simp only [hG, hv, tendsto_const_nhds]
  | cons a w =>
    let c : Fin (w.length + 1) → Fin d := (a :: w).get
    have hF {β : Type} (f : Fin d → β) : (List.ofFn fun j ↦ f (c j)) = (a :: w).map f := by
      rw [List.ofFn_comp' c f]
      exact congrArg (List.map f) (List.ofFn_get (a :: w))
    have hv : fockWordVacuum c = fockWordVacuumList (a :: w) := by
      unfold fockWordVacuum fockWordVacuumList
      rw [hF]
    have hG (N : ℕ) (ω : Ω) :
        normalizedGUEWord (fun q ↦ g N q ω) c =
          normalizedGUEWordList (fun q ↦ g N q ω) (a :: w) := by
      unfold normalizedGUEWord normalizedGUEWordList
      rw [hF (fun i ↦ gueMatrix (fun q ↦ g N (i,q) ω))]
    rcases Nat.even_or_odd (w.length + 1) with ⟨p, hp⟩ | ho
    · have hp' : w.length + 1 = 2 * p := by omega
      have h := ae_tendsto_normalizedTrace_coloredWord hp' g hI hg c
      have hlim := fockWordVacuum_even_eq_maximalColoredWickCount hp' c
      simpa only [hG, ← hlim, hv] using h
    · have h := ae_tendsto_odd_normalizedGUEWord ho g hI hg c
      have hlim := fockWordVacuum_odd_eq_zero ho c
      simpa only [hG, ← hlim, hv] using h

end WignerDilation.OperatorProofs
