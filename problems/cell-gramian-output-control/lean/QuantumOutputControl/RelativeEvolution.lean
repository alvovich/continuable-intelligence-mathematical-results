import QuantumOutputControl.SchrodingerFlow

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The interaction-picture coefficient built from the actual nominal evolution. -/
def relativeCoefficient {A : ℝ → Matrix n n ℂ} {a b : ℝ}
    (U : FundamentalSolution A a b) (Δ : ℝ → Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ := U.inv t * Δ t * U.sol t

theorem relativeCoefficient_integrable {A Δ : ℝ → Matrix n n ℂ} {a b : ℝ}
    (U : FundamentalSolution A a b) (hΔ : IntervalIntegrable Δ volume a b) :
    IntervalIntegrable (relativeCoefficient U Δ) volume a b :=
  (hΔ.continuousOn_mul U.inv_absCont.continuousOn).mul_continuousOn U.sol_absCont.continuousOn

/-- The interaction-picture propagator is an actual fundamental solution for the conjugated
coefficient, and composes exactly with the nominal propagator. -/
theorem exists_relative_evolution
    {A Δ : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) (Y : FundamentalSolution (fun t ↦ A t + Δ t) a b)
    (hΔ : IntervalIntegrable Δ volume a b) :
    ∃ W : FundamentalSolution (relativeCoefficient U Δ) a b,
      ∀ t ∈ Icc a b, Y.sol t = U.sol t * W.sol t := by
  obtain ⟨W⟩ := exists_fundamentalSolution hab (relativeCoefficient_integrable U hΔ)
  let Z (t : ℝ) := U.sol t * W.sol t
  have hZ : AbsolutelyContinuousOnInterval Z a b := U.sol_absCont.mul_ring W.sol_absCont
  have hG := Y.inv_absCont.mul_ring hZ
  have hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun s ↦ Y.inv s * Z s) 0 t := by
    filter_upwards [U.sol_hasDerivAt, W.sol_hasDerivAt, Y.inv_hasDerivAt] with t hu hw hy ht
    rw [uIcc_of_le hab] at ht
    have hz := (hu ht).mul (hw ht)
    change HasDerivAt Z (-(A t * U.sol t) * W.sol t +
      U.sol t * -(relativeCoefficient U Δ t * W.sol t)) t at hz
    have hrel : U.sol t * (relativeCoefficient U Δ t * W.sol t) =
        Δ t * (U.sol t * W.sol t) := by
      unfold relativeCoefficient
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (U.sol t), ← Matrix.mul_assoc (U.sol t),
        U.sol_mul_inv t ht, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have hderiv : -(A t * U.sol t) * W.sol t +
        U.sol t * -(relativeCoefficient U Δ t * W.sol t) = -((A t + Δ t) * Z t) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, hrel, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [hderiv] at hz
    have hh := (hy ht).mul hz
    change HasDerivAt (fun s ↦ Y.inv s * Z s)
      (Y.inv t * (A t + Δ t) * Z t + Y.inv t * -((A t + Δ t) * Z t)) t at hh
    rw [show Y.inv t * (A t + Δ t) * Z t + Y.inv t * -((A t + Δ t) * Z t) = 0 by
      noncomm_ring] at hh
    exact hh
  obtain ⟨c, hc⟩ := hG.const_of_ae_hasDerivAt_zero hd
  have hc₀ : c = 1 := by
    have h := hc a left_mem_uIcc
    simp only [Z, fundamental_initial hab U, fundamental_initial hab W,
      fundamental_inverse_initial hab Y, Matrix.one_mul] at h
    exact h.symm
  refine ⟨W, fun t ht ↦ ?_⟩
  have htu : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hId : Y.inv t * Z t = 1 := (hc t htu).trans hc₀
  calc
    Y.sol t = Y.sol t * (Y.inv t * Z t) := by rw [hId, Matrix.mul_one]
    _ = Z t := by rw [← Matrix.mul_assoc, Y.sol_mul_inv t ht, Matrix.one_mul]

end

end QuantumOutputControl
