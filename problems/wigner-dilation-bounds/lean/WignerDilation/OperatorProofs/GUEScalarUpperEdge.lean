import WignerDilation.OperatorProofs.GUESafeEnergy
import WignerDilation.OperatorProofs.GUESweepTails
import WignerDilation.OperatorProofs.GUETailTransfer

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

noncomputable section

private theorem summable_gueSweepFailureCost (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ (n : ℝ) * gueSweepFailureCost n a δ) := by
  have hr₁ : 0 < a ^ 2 / 4 := by positivity
  have hr₂ : 0 < δ / (2 * (2 + δ)) * δ := by positivity
  have h₁ := (Real.summable_pow_mul_exp_neg_nat_mul 1 hr₁).mul_right
    (Real.sqrt (1 - 2 * (1 / 4)))⁻¹
  have h₂ := Real.summable_pow_mul_exp_neg_nat_mul 1 hr₂
  unfold gueSweepFailureCost
  simpa only [pow_one, mul_add, ← mul_assoc] using h₁.add h₂

/-- The sharp scalar upper edge of the literal Hermitian GUE: for every (r>2),
the probabilities of exceeding (r) have finite sum over all positive dimensions.
The proof is the exact Gaussian sweep and a uniform quadratic estimate. -/
theorem summable_gueNormUpperTail_of_two_lt {r : ℝ} (hr : 2 < r) :
    (∑' N, gueNormUpperTail (N + 1) r) ≠ ∞ := by
  let a := (r - 2) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have he : a + 2 * (1 + a) < r := by dsimp [a]; linarith
  have hb : 0 ≤ 1 + a := by positivity
  have hTail (n : ℕ) : gueNormUpperTail (n + 1) r ≤
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * gueSweepFailureCost (n + 1) a a) := by
    change standardGaussianCoordinates (Fin (n + 1) × Fin (n + 1)) {g | r ≤ ‖gueMatrix g‖} ≤ _
    have hSub : {g : Fin (n + 1) × Fin (n + 1) → ℝ | r ≤ ‖gueMatrix g‖} ⊆
        (gueSafeSweep (n + 1) a (1 + a) (n + 1))ᶜ := by
      intro g hg hs
      have hl := norm_gueMatrix_le_of_gueSafeSweep a (1 + a) ha.le hb g hs
      exact (not_lt_of_ge hg) (hl.trans_lt he)
    have h := measure_gueSafeSweep_compl_le (n + 1) a a ha.le ha (n + 1) le_rfl
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact (measure_mono hSub).trans h
  have hSummable := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) *
    gueSweepFailureCost n a a) 1).mpr (summable_gueSweepFailureCost a a ha ha)
  exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum hTail) hSummable.tsum_ofReal_lt_top).ne

/-- The exact signed-maximum endpoint for the original independent normalized GUE tuple. -/
theorem ae_eventually_signNormMax_gue_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N p, HasLaw (g N p) (gaussianReal 0 1) μ)
    {r : ℝ} (hr : 2 < r) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      signNormMax (fun i ↦ gueMatrix (fun p ↦ g N (i, p) ω)) < Real.sqrt d * r :=
  ae_eventually_signNormMax_gue_lt_of_summable_tail hd hi hg
    (summable_gueNormUpperTail_of_two_lt hr)

end

end WignerDilation.OperatorProofs
