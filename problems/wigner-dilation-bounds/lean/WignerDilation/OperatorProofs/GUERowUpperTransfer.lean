import WignerDilation.OperatorProofs.TraceMomentTail
import WignerDilation.OperatorProofs.PositiveTraceMoment

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Exact positive GUE square-sum tail transfer -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The positive square sum of the original normalized Hermitian coordinates. -/
noncomputable def gueSquareSum {d N : ℕ} (g : Fin d → Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, gueMatrix (g i) * gueMatrix (g i)

theorem gueSquareSum_posSemidef {d N : ℕ} (g : Fin d → Fin N × Fin N → ℝ) :
    (gueSquareSum g).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (gueColumn g)
  simpa only [gueSquareSum, gueColumn, conjTranspose_columnStack_mul_self,
    fun i => (gueMatrix_isHermitian (g i)).eq] using h

/-- The logarithmic moment bound gives precisely the original square-sum upper edge. -/
theorem ae_eventually_gue_row_upper_edge_of_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d)
    (g : (N : ℕ) → Fin d → Fin (N + 1) × Fin (N + 1) → Ω → ℝ)
    (hInt : ∀ N p : ℕ,
      Integrable (fun ω => (Matrix.trace (gueSquareSum (fun i a => g N i a ω) ^ p)).re) μ)
    (hMoment : ∀ N p : ℕ, 0 < p →
      8 * (d : ℝ) ^ 2 * (2 * (p : ℝ) + 1) ^ 10 / ((N : ℝ) + 1) ≤ 1 / 2 →
      (∫ ω, (Matrix.trace (gueSquareSum (fun i a => g N i a ω) ^ p)).re ∂μ) ≤
        2 * ((N : ℝ) + 1) * (1 + Real.sqrt d) ^ (2 * p)) :
    ∀ᵐ ω ∂μ, ∀ u > 1 + Real.sqrt d, ∀ᶠ N : ℕ in atTop,
      Real.sqrt ‖gueSquareSum (fun i a => g N i a ω)‖ < u := by
  let Q (N : ℕ) (ω : Ω) := gueSquareSum (fun i a => g N i a ω)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let L : ℝ := 1 + Real.sqrt d
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < 8 * (d : ℝ) ^ 2 := by positivity
  have hDom (N p : ℕ) (ω : Ω) : ‖Q N ω‖ ^ p ≤ (Matrix.trace (Q N ω ^ p)).re :=
    opNorm_pow_le_realTrace_pow (gueSquareSum_posSemidef _) p
  obtain h := ae_eventually_trace_moment_upper_edge (μ := μ)
    (fun N ω => ‖Q N ω‖) (fun N p ω => (Matrix.trace (Q N ω ^ p)).re)
    (pow_pos hL 2) hA 10 (fun _ _ => norm_nonneg _) hInt hDom (fun N p hp hb => by
      rw [← pow_mul]
      exact hMoment N p hp hb)
  filter_upwards [h] with ω hω
  intro u hu
  have hu' : 0 < u := hL.trans hu
  have hs : L ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu hL.le (by decide)
  exact (hω (u ^ 2) hs).mono fun N hN => (Real.sqrt_lt' hu').mpr hN

end WignerDilation.OperatorProofs
