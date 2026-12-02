import WignerDilation.OperatorProofs.PencilWordMoment
import WignerDilation.OperatorProofs.PencilWordOrbitBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Equiv Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

open Classical in
/-- Number of color-compatible Wick matchings with the maximal orbit count. -/
noncomputable def maximalColoredWickCount {d m : ℕ} (p : ℕ) (c : Fin (m + 1) → Fin d) : ℂ :=
  ∑ a : {a : Perm (Fin (m + 1)) // IsWickPair a},
    if (∀ j, c (a.1 j) = c j) ∧
        Nat.card (RotationVertex (finRotate (m + 1) * a.1)) = p + 1 then 1 else 0

private theorem gaussianTraceWick_normalized_weight {x : ℂ} (hx : x ≠ 0) {p v : ℕ}
    (hv : v ≤ p + 1) :
    x⁻¹ * (x ^ v * (x⁻¹) ^ p) = (x⁻¹) ^ (p + 1 - v) := by
  calc
    _ = x ^ v * (x⁻¹) ^ (p + 1) := by rw [pow_succ]; ring
    _ = x ^ v * ((x⁻¹) ^ v * (x⁻¹) ^ (p + 1 - v)) := by
      rw [← pow_add, Nat.add_sub_of_le hv]
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]

open Classical in
/-- The finite expected normalized even-word traces of the actual Gaussian
ensemble converge to the color-compatible maximal Wick term count. -/
theorem tendsto_expected_normalizedTrace_coloredWord
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d m p : ℕ} (hm : m + 1 = 2 * p)
    (g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ)
    (hI : ∀ N, iIndepFun (g N) μ) (hg : ∀ N j, HasLaw (g N j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ((N + 1 : ℕ) : ℂ)⁻¹ *
      Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun q ↦ g N (c j, q) ω)).prod ∂μ)
      atTop (𝓝 (maximalColoredWickCount p c)) := by
  classical
  let P := {a : Perm (Fin (m + 1)) // IsWickPair a}
  let v (a : P) := Nat.card (RotationVertex (finRotate (m + 1) * a.1))
  let label (a : P) := ∀ j, c (a.1 j) = c j
  let w (N : ℕ) (a : P) : ℂ :=
    if label a then (((N + 1 : ℕ) : ℂ)⁻¹) ^ (p + 1 - v a) else 0
  let wLim (a : P) : ℂ := if label a ∧ v a = p + 1 then 1 else 0
  have hInv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hterm (a : P) : Tendsto (fun N : ℕ ↦ w N a) atTop (𝓝 (wLim a)) := by
    have hV : v a ≤ p + 1 := card_coloredTrace_wick_rotation_orbits_le hm a.2
    by_cases hl : label a
    · by_cases hEq : v a = p + 1
      · simp [w, wLim, hl, hEq]
      · have hDiff : p + 1 - v a ≠ 0 := by omega
        simpa [w, wLim, hl, hEq, zero_pow hDiff] using hInv.pow (p + 1 - v a)
    · simp [w, wLim, hl]
  change Tendsto _ atTop (𝓝 (∑ a : P, wLim a))
  apply (tendsto_finsetSum Finset.univ (fun a _ ↦ hterm a)).congr'
  filter_upwards with N
  rw [integral_normalizedTrace_colored_evenWord hm (g N) (hI N) (hg N) c, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hV : v a ≤ p + 1 := card_coloredTrace_wick_rotation_orbits_le hm a.2
  have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  change w N a = ((N + 1 : ℕ) : ℂ)⁻¹ *
    (if label a then ((N + 1 : ℕ) : ℂ) ^ (v a) * (((N + 1 : ℕ) : ℂ)⁻¹) ^ p else 0)
  by_cases hl : label a
  · simp only [w, hl, if_true]
    exact (gaussianTraceWick_normalized_weight hN hV).symm
  · simp [w, hl]

end WignerDilation.OperatorProofs
