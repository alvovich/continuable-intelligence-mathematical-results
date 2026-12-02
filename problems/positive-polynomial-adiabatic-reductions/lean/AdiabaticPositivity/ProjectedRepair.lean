import AdiabaticPositivity.CompressionShift
import AdiabaticPositivity.Repair

/-! # Additive analytic repair on the support of a Choi compression -/

namespace AdiabaticPositivity

open Matrix Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {n E : Type*} [Fintype n] [DecidableEq n]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compression_lower_bound (Q H : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hH : Q * H * Q = H)
    (b : ℝ) (hlo : -(b • (1 : Matrix n n ℂ)) ≤ H) :
    -(b • Q) ≤ H := by
  have h := Matrix.le_iff.mp hlo
  have hp := h.mul_mul_conjTranspose_same Q
  apply Matrix.le_iff.mpr
  simpa only [hQ.eq, Matrix.mul_sub, Matrix.sub_mul, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hQQ, hH] using hp

section
omit [DecidableEq n]
set_option maxHeartbeats 600000 in
-- The composed Taylor series and matrix norm use nested scalar restrictions.
/-- A positive direction on the support repairs the matching Taylor coefficients. -/
theorem eventually_additive_projection_repair
    {F : ℝ → E} {P : FormalMultilinearSeries ℝ ℝ E} (hF : HasFPowerSeriesAt F P 0)
    (p : ℕ) (D : E) (T : E →L[ℝ] Matrix n n ℂ)
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hfixed : ∀ x, Q * T x * Q = T x)
    (hPS : ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 ≤ T (F t))
    (r : ℝ) (hr : 0 < r) (hD : T D = r • Q) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ ∀ a ≥ a₀,
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 ≤ T (jet P.coeff p t + (a * t^(p+1)) • D) := by
  classical
  have hFT := hF.elim fun _ h => (T.comp_hasFPowerSeriesOnBall h).hasFPowerSeriesAt
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp (hFT.isBigO_sub_partialSum_pow (p+1))
  let B := max M 0
  refine ⟨B / r, div_nonneg (le_max_right _ _) hr.le, ?_⟩
  intro a ha
  have har : B ≤ a * r := (div_le_iff₀ hr).mp ha
  filter_upwards [hPS, hM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hFt hMt ht
  have ht₀ : 0 ≤ t := ht
  have hterm : (T.compFormalMultilinearSeries P).coeff = T ∘ P.coeff := by rfl
  have hTeq : T (jet P.coeff p t) = jet (T.compFormalMultilinearSeries P).coeff p t := by
    change T.toLinearMap (jet P.coeff p t) = jet (T.compFormalMultilinearSeries P).coeff p t
    rw [map_jet T.toLinearMap, hterm]
    rfl
  have hself : IsSelfAdjoint (T (jet P.coeff p t)) := by
    rw [hTeq]
    exact jet_hermitian _ (analytic_psd_coeff_hermitian hFT hPS) _ _
  have happ : ‖T (F t) - T (jet P.coeff p t)‖ ≤ B * t ^ (p+1) := by
    rw [hTeq, jet_eq_partialSum]
    simp only [zero_add, Real.norm_eq_abs, abs_of_nonneg ht₀, norm_pow] at hMt
    exact hMt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht₀ _))
  have hlo := lower_of_approximation hFt hself happ
  have hcomp := compression_lower_bound Q (T (jet P.coeff p t)) hQ hQQ
    (hfixed _) _ hlo
  have hQpsd : 0 ≤ Q := by
    exact Matrix.PosSemidef.nonneg (by
      simpa only [hQ.eq, hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q)
  have hscalar : 0 ≤ (a * t^(p+1))*r - B*t^(p+1) := by
    have hmul := mul_le_mul_of_nonneg_right har (pow_nonneg ht₀ (p+1))
    nlinarith only [hmul]
  rw [map_add, map_smul, hD, smul_smul]
  have hsum := add_le_add hcomp (le_refl (((a * t^(p+1))*r) • Q))
  have hpos : 0 ≤ -((B*t^(p+1)) • Q) + ((a*t^(p+1))*r) • Q := by
    rw [← neg_smul, ← add_smul]
    exact smul_nonneg (by linarith only [hscalar]) hQpsd
  exact hpos.trans hsum

end

end AdiabaticPositivity
