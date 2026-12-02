import PositiveRealizationOrder.LiteralCompanion

/-! # Positive rescaling preserves all three notion-of-order tests -/

namespace PositiveRealizationOrder

open Matrix

/-- Multiply the time-`j` impulse by the positive geometric factor `ρ^j`. -/
def rescaledImpulse (ρ : ℝ) (h : ℕ → ℝ) : ℕ → ℝ :=
  fun j => ρ ^ j * h j

private theorem rescaledImpulse_inv {ρ : ℝ} (hρ : ρ ≠ 0) (h : ℕ → ℝ) :
    rescaledImpulse ρ⁻¹ (rescaledImpulse ρ h) = h := by
  funext j
  simp only [rescaledImpulse, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ, one_pow, one_mul]

private theorem hasPositiveOrder_rescaled {ρ : ℝ} {h : ℕ → ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hh : HasPositiveOrder h n) : HasPositiveOrder (rescaledImpulse ρ h) n := by
  obtain ⟨A, b, c, hA, hb, hc, ha⟩ := hh
  refine ⟨ρ • A, b, c, fun i j => mul_nonneg hρ.le (hA i j), hb, hc, fun j => ?_⟩
  unfold moment rescaledImpulse
  rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul]
  exact congrArg (fun z : ℝ => ρ ^ j * z) (ha j)

theorem hasPositiveOrder_rescale_iff {ρ : ℝ} (hρ : 0 < ρ) (h : ℕ → ℝ) (n : ℕ) :
    HasPositiveOrder (rescaledImpulse ρ h) n ↔ HasPositiveOrder h n := by
  refine ⟨fun hs => ?_, hasPositiveOrder_rescaled hρ⟩
  simpa only [rescaledImpulse_inv hρ.ne' h] using hasPositiveOrder_rescaled (inv_pos.mpr hρ) hs

private theorem positiveRecurrence_rescaled {ρ : ℝ} {h : ℕ → ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hh : PositiveRecurrence h n) :
    PositiveRecurrence (rescaledImpulse ρ h) n := by
  obtain ⟨hin, a, ha, hrec⟩ := hh
  refine ⟨fun i => mul_nonneg (pow_nonneg hρ.le _) (hin i),
    fun i => ρ ^ (n - i.val) * a i, fun i => mul_nonneg (pow_nonneg hρ.le _) (ha i), ?_⟩
  intro j
  simp only [rescaledImpulse]
  rw [hrec j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : n - i.val + (j + i.val) = j + n := by omega
  rw [← hi, pow_add]
  ring

theorem positiveCompanion_rescale_iff {ρ : ℝ} (hρ : 0 < ρ) (h : ℕ → ℝ) (n : ℕ) :
    PositiveCompanion (rescaledImpulse ρ h) n ↔ PositiveCompanion h n := by
  rw [positiveCompanion_iff_recurrence, positiveCompanion_iff_recurrence]
  refine ⟨fun hs => ?_, positiveRecurrence_rescaled hρ⟩
  simpa only [rescaledImpulse_inv hρ.ne' h] using positiveRecurrence_rescaled (inv_pos.mpr hρ) hs

private theorem hasNonnegFactor_rescaled {ρ : ℝ} {h : ℕ → ℝ} {m n k : ℕ}
    (hρ : 0 < ρ) (hh : HasNonnegFactor (hankel h m n) k) :
    HasNonnegFactor (hankel (rescaledImpulse ρ h) m n) k := by
  obtain ⟨L, R, hL, hR, hEq⟩ := hh
  let L' : Matrix (Fin m) (Fin k) ℝ := fun i a => ρ ^ i.val * L i a
  let R' : Matrix (Fin k) (Fin n) ℝ := fun a j => ρ ^ j.val * R a j
  refine ⟨L', R', fun i a => mul_nonneg (pow_nonneg hρ.le _) (hL i a),
    fun a j => mul_nonneg (pow_nonneg hρ.le _) (hR a j), ?_⟩
  ext i j
  have hij := congrArg (fun B : Matrix (Fin m) (Fin n) ℝ => B i j) hEq
  change (L * R) i j = h (i.val + j.val) at hij
  change (L' * R') i j = ρ ^ (i.val + j.val) * h (i.val + j.val)
  rw [← hij, mul_apply, mul_apply, pow_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [L', R']
  ring

theorem hankel_nonnegFactor_rescale_iff {ρ : ℝ} (hρ : 0 < ρ) (h : ℕ → ℝ) (m n k : ℕ) :
    HasNonnegFactor (hankel (rescaledImpulse ρ h) m n) k ↔ HasNonnegFactor (hankel h m n) k := by
  refine ⟨fun hs => ?_, hasNonnegFactor_rescaled hρ⟩
  simpa only [rescaledImpulse_inv hρ.ne' h] using hasNonnegFactor_rescaled (inv_pos.mpr hρ) hs

end PositiveRealizationOrder
