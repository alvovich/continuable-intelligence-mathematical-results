import OjaSubspaceTracking.UniformTracking
import Mathlib.Analysis.Asymptotics.Defs

/-! # Tracking from exact alignment

From exact alignment, `Z₀ = 0`, the bound (A3) of Theorem 1 gives
`d(ran U(t), E₊(t)) ≤ κ b / μ` with `μ = g/ε - k(2+R)`, and for a fixed frame and a fixed
radius `R` this bound is `O(ε)`: once `2 ε k (2 + R) ≤ g` it is at most `(2 κ b / g) ε`.
-/

namespace OjaSubspaceTracking

open Matrix Set Filter Asymptotics
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- The condition-number supremum `κ` is nonnegative. -/
theorem frameConditionSup_nonneg (P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ) (a : ℝ) :
    0 ≤ sSup ((frameConditionNumber ∘ P) '' Ici a) := by
  apply Real.sSup_nonneg
  rintro _ ⟨t, -, rfl⟩
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Theorem 1 from exact alignment: the angle to the moving dominant subspace is at most
`κ b / μ` on the whole half-line. -/
theorem tracking_from_exact_alignment
    [Nonempty r] [Nonempty s]
    (A P P' : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (top : ℝ → r → ℂ) (bot : ℝ → s → ℂ)
    {a ε g k b R : ℝ} (hε : 0 < ε) (hg : 0 < g) (hk : 0 ≤ k) (hb : 0 ≤ b) (hR : 0 < R)
    (hμ : 0 < g / ε - k * (2 + R)) (hin : b < (g / ε - k * (2 + R)) * R)
    (hcA : ContinuousOn A (Ici a)) (hcP' : ContinuousOn P' (Ici a))
    (hP : ∀ t ≥ a, EntryDerivativeOnHalfLine P (P' t) a t)
    (hInv : ∀ t ≥ a, IsUnit (P t).det)
    (hBP : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)‖ ≤ M)
    (hBI : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)⁻¹‖ ≤ M)
    (hBP' : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P' t)‖ ≤ M)
    (hDiag : ∀ t ≥ a, (P t)⁻¹ * A t * P t =
      fromBlocks (diagonal (top t)) 0 0 (diagonal (bot t)))
    (hgap : ∀ t ≥ a, ∀ i j, g ≤ (top t j - bot t i).re)
    (h11 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₁₁‖ ≤ k)
    (h12 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₁₂‖ ≤ k)
    (h21 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₂₁‖ ≤ b)
    (h22 : ∀ t ≥ a, ‖(frameConnection P P' t).toBlocks₂₂‖ ≤ k)
    (U₀ : Matrix (r ⊕ s) r ℂ) (hU₀ : U₀ᴴ * U₀ = 1)
    (hT₀ : IsUnit (initialLeading P a U₀).det) (hZ₀ : initialGraph P a U₀ = 0) :
    ∃ U : ℝ → Matrix (r ⊕ s) r ℂ,
      U a = U₀ ∧
      ∀ t ≥ a,
        EntryDerivativeOnHalfLine U (ε⁻¹ • ((1 - U t * (U t)ᴴ) * A t * U t)) a t ∧
        (U t)ᴴ * U t = 1 ∧
        directedPlaneSine (euclideanColumnSpace (U t)) (leadingPlane (P t)) ≤
          sSup ((frameConditionNumber ∘ P) '' Ici a) * (b / (g / ε - k * (2 + R))) := by
  have hZR : ‖initialGraph P a U₀‖ ≤ R := by rw [hZ₀, norm_zero]; exact hR.le
  obtain ⟨U, Z, hUa, -, hU⟩ := uniform_tracking_of_moving_dominant_subspace A P P' top bot
    hε hg hk hb hR hμ hin hcA hcP' hP hInv hBP hBI hBP' hDiag hgap h11 h12 h21 h22
    U₀ hU₀ hT₀ hZR
  refine ⟨U, hUa, fun t ht => ?_⟩
  obtain ⟨hder, hstiefel, -, -, hexp, hsine⟩ := hU t ht
  refine ⟨hder, hstiefel, hsine.trans (mul_le_mul_of_nonneg_left ?_ (frameConditionSup_nonneg P a))⟩
  rw [hZ₀, norm_zero, mul_zero, zero_add] at hexp
  have hq : 0 ≤ b / (g / ε - k * (2 + R)) := div_nonneg hb hμ.le
  have he : 0 < Real.exp (-(g / ε - k * (2 + R)) * (t - a)) := Real.exp_pos _
  nlinarith

/-- The exact-alignment bound is `O(ε)`, explicitly: once `2 ε k (2 + R) ≤ g`,
`κ b / μ ≤ (2 κ b / g) ε`. -/
theorem exactAlignment_bound_le {κ ε g k b R : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hg : 0 < g)
    (hb : 0 ≤ b) (hsmall : 2 * ε * (k * (2 + R)) ≤ g) :
    κ * (b / (g / ε - k * (2 + R))) ≤ 2 * κ * b / g * ε := by
  have hμ : g / (2 * ε) ≤ g / ε - k * (2 + R) := by
    rw [div_le_iff₀ (by positivity)]
    have : (g / ε - k * (2 + R)) * (2 * ε) = 2 * g - 2 * ε * (k * (2 + R)) := by
      field_simp
    linarith
  have hμpos : 0 < g / (2 * ε) := by positivity
  have hdiv : b / (g / ε - k * (2 + R)) ≤ b / (g / (2 * ε)) :=
    div_le_div_of_nonneg_left hb hμpos hμ
  calc
    κ * (b / (g / ε - k * (2 + R))) ≤ κ * (b / (g / (2 * ε))) :=
      mul_le_mul_of_nonneg_left hdiv hκ
    _ = 2 * κ * b / g * ε := by field_simp

/-- For a fixed frame and a fixed radius `R`, the exact-alignment bound `κ b / μ` is
`O(ε)` as `ε → 0⁺`. -/
theorem exactAlignment_bound_isBigO {κ g k b R : ℝ} (hκ : 0 ≤ κ) (hg : 0 < g) (hb : 0 ≤ b)
    (hk : 0 ≤ k * (2 + R)) :
    (fun ε : ℝ => κ * (b / (g / ε - k * (2 + R)))) =O[𝓝[>] 0] fun ε => ε := by
  apply IsBigO.of_bound (2 * κ * b / g)
  have hδ : 0 < g / (2 * (k * (2 + R)) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hsmall : 2 * ε * (k * (2 + R)) ≤ g := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k * (2 + R)) + 1)).1 hε.2
    nlinarith
  have hμ : 0 < g / ε - k * (2 + R) := by
    rw [sub_pos, lt_div_iff₀ hε.1]
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ (div_nonneg hb hμ.le)),
    abs_of_pos hε.1]
  exact exactAlignment_bound_le hκ hε.1 hg hb hsmall

end

end OjaSubspaceTracking
