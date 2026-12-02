import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder

/-- The nonzero block of the Choi matrix of a qubit coherence multiplier. -/
theorem coherence_block_psd {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    (!![1, z; star z, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  let v : Fin 2 → ℂ := ![1, star z]
  let w : Fin 2 → ℂ := ![0, (1 - Complex.normSq z : ℝ)]
  have hw : 0 ≤ w := by
    intro i
    refine Fin.cases (by simp [w]) (fun j => ?_) i
    rw [Subsingleton.elim j 0]
    change 0 ≤ ((1 - Complex.normSq z : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr hz
  have h := (posSemidef_vecMulVec_self_star v).add (PosSemidef.diagonal hw)
  have he : vecMulVec v (star v) + diagonal w = !![1, z; star z, 1] := by
    rw [Matrix.eta_fin_two (vecMulVec v (star v) + diagonal w)]
    have hs : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    simp [v, w, Matrix.vecMulVec, hs]
  rwa [he] at h

theorem dephasing_normSq_le_one {t : ℝ} (ht : 0 ≤ t) (hthird : t ≤ 1 / 3) (sgn : ℝ)
    (hs : sgn ^ 2 = 1) :
    Complex.normSq ((1 - 3 * t ^ 2 : ℝ) + (sgn * (2 * t) : ℝ) * Complex.I) ≤ 1 := by
  rw [Complex.normSq_add_mul_I]
  have ht₂ := pow_le_pow_left₀ ht hthird 2
  have hm := mul_nonneg (sq_nonneg t) (show 0 ≤ 2 - 9 * t ^ 2 by linarith)
  calc
    (1 - 3 * t ^ 2) ^ 2 + (sgn * (2 * t)) ^ 2 =
        (1 - 3 * t ^ 2) ^ 2 + sgn ^ 2 * (2 * t) ^ 2 := by rw [mul_pow]
    _ ≤ 1 := by rw [hs]; nlinarith only [hm]

theorem dephasing_coherence_psd {t : ℝ} (ht : 0 ≤ t) (hthird : t ≤ 1 / 3) (sgn : ℝ)
    (hs : sgn ^ 2 = 1) :
    let z : ℂ := (1 - 3 * t ^ 2 : ℝ) + (sgn * (2 * t) : ℝ) * Complex.I
    (!![1, z; star z, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef :=
  coherence_block_psd (dephasing_normSq_le_one ht hthird sgn hs)

/-- The two off-diagonal equations for the dispersive two-qubit reduction. -/
theorem dephasing_residual (t : ℂ) (τ : ℂ) (hτ : τ ^ 2 = -4) :
    let S := 1 - 3 * t ^ 2
    let Y := t * τ
    let G := -4 * t ^ 2
    t * τ * Y - S * G = -12 * t ^ 4 ∧ -Y + t * τ * S - Y * G = t ^ 3 * τ := by
  dsimp only
  constructor
  · calc
      t * τ * (t * τ) - (1 - 3 * t ^ 2) * (-4 * t ^ 2) =
          t ^ 2 * τ ^ 2 - (1 - 3 * t ^ 2) * (-4 * t ^ 2) := by ring
      _ = -12 * t ^ 4 := by rw [hτ]; ring
  · ring

theorem dephasing_left_inverse_residual (t : ℂ) :
    (1 + 3 * t ^ 2) * (1 - 3 * t ^ 2) - 1 = -9 * t ^ 4 := by ring

end AdiabaticPositivity
