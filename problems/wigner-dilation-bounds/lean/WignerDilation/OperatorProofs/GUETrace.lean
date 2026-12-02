import WignerDilation.OperatorProofs.GaussianSquare
import WignerDilation.OperatorProofs.GUEModel
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Gaussian coordinates of a finite GUE family. Independence is used within each matrix. -/
def HasGUECoordinates {N : ℕ} (g : (Fin N × Fin N) → Ω → ℝ) (μ : Measure Ω) : Prop :=
  iIndepFun g μ ∧ ∀ p, HasLaw (g p) (gaussianReal 0 1) μ

omit [IsProbabilityMeasure μ] in
private theorem trace_memLp {N : ℕ} {g : Fin N × Fin N → Ω → ℝ}
    (hN : 0 < N) (hg : HasGUECoordinates g μ) :
    MemLp (fun ω ↦ normalizedTrace (gueMatrix (fun p ↦ g p ω) * gueMatrix (fun p ↦ g p ω)))
      2 μ := by
  simp_rw [normalizedTrace_gueMatrix_sq hN]
  have hsum : MemLp (fun ω ↦ ∑ p, g p ω ^ 2) 2 μ :=
    memLp_finsetSum Finset.univ fun p _ ↦ memLp_sq_of_standardGaussian (hg.2 p)
  simpa only [div_eq_inv_mul] using hsum.const_mul ((N : ℝ) ^ 2)⁻¹

/-- The normalized quadratic trace of a finite GUE has mean one. -/
theorem integral_normalizedTrace_gue_sq {N : ℕ} {g : Fin N × Fin N → Ω → ℝ}
    (hN : 0 < N) (hg : HasGUECoordinates g μ) :
    ∫ ω, normalizedTrace (gueMatrix (fun p ↦ g p ω) * gueMatrix (fun p ↦ g p ω)) ∂μ = 1 := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  simp_rw [normalizedTrace_gueMatrix_sq hN]
  rw [integral_div, integral_finsetSum _ fun p _ ↦
    (memLp_sq_of_standardGaussian (hg.2 p)).integrable (by norm_num)]
  have hm : ∀ p, ∫ ω, g p ω ^ 2 ∂μ = 1 := fun p ↦ integral_sq_of_standardGaussian (hg.2 p)
  simp [hm, Fintype.card_prod, ← pow_two, hNreal.ne']

/-- The normalized quadratic trace of a finite GUE has variance `2 / N²`. -/
theorem variance_normalizedTrace_gue_sq {N : ℕ} {g : Fin N × Fin N → Ω → ℝ}
    (hN : 0 < N) (hg : HasGUECoordinates g μ) :
    Var[fun ω ↦ normalizedTrace (gueMatrix (fun p ↦ g p ω) * gueMatrix (fun p ↦ g p ω)); μ] =
      2 / (N : ℝ) ^ 2 := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  let X : (Fin N × Fin N) → Ω → ℝ := fun p ω ↦ g p ω ^ 2
  have hp : ∀ p, MemLp (X p) 2 μ := fun p ↦ memLp_sq_of_standardGaussian (hg.2 p)
  have hs : (fun ω ↦ normalizedTrace (gueMatrix (fun p ↦ g p ω) * gueMatrix (fun p ↦ g p ω))) =
      fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * (∑ p, X p) ω := by
    funext ω
    rw [normalizedTrace_gueMatrix_sq hN, Finset.sum_apply, div_eq_inv_mul]
  have hi : Set.Pairwise (↑(Finset.univ : Finset (Fin N × Fin N))) fun p q ↦ X p ⟂ᵢ[μ] X q := by
    intro p _ q _ hpq
    have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
    exact (hg.1.indepFun hpq).comp hsq hsq
  rw [hs, variance_const_mul, IndepFun.variance_sum (fun p _ ↦ hp p) hi]
  have hvar : ∀ p, Var[X p; μ] = 2 := fun p ↦ variance_sq_of_standardGaussian (hg.2 p)
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp

private theorem summable_chebyshev_trace (ε : ℝ) :
    Summable (fun N : ℕ ↦ (2 / ((N : ℝ) + 1) ^ 2) / ε ^ 2) := by
  have h : Summable (fun N : ℕ ↦ (((N : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 (by decide))
  have hEq : (fun N : ℕ ↦ (2 / ((N : ℝ) + 1) ^ 2) / ε ^ 2) =
      fun N : ℕ ↦ (2 / ε ^ 2) * (((N : ℝ) + 1) ^ 2)⁻¹ := by
    funext N
    ring
  rw [hEq]
  exact h.mul_left _

private theorem ae_eventually_trace_deviation_lt
    {g : (N : ℕ) → Fin (N + 1) × Fin (N + 1) → Ω → ℝ}
    (hg : ∀ N, HasGUECoordinates (g N) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      |normalizedTrace (gueMatrix (fun p ↦ g N p ω) * gueMatrix (fun p ↦ g N p ω)) - 1| < ε := by
  let Z (N : ℕ) (ω : Ω) :=
    normalizedTrace (gueMatrix (fun p ↦ g N p ω) * gueMatrix (fun p ↦ g N p ω))
  let s (N : ℕ) : Set Ω := {ω | ε ≤ |Z N ω - 1|}
  let r (N : ℕ) : ℝ≥0 :=
    ((2 / ((N : ℝ) + 1) ^ 2) / ε ^ 2).toNNReal
  have hb (N : ℕ) : μ (s N) ≤ (r N : ℝ≥0∞) := by
    have h := meas_ge_le_variance_div_sq (trace_memLp (Nat.succ_pos N) (hg N)) hε
    rw [integral_normalizedTrace_gue_sq (Nat.succ_pos N) (hg N),
      variance_normalizedTrace_gue_sq (Nat.succ_pos N) (hg N), Nat.cast_succ] at h
    simpa only [s, Z, r, ENNReal.ofReal] using h
  have hrReal (N : ℕ) : (r N : ℝ) = (2 / ((N : ℝ) + 1) ^ 2) / ε ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hr : (∑' N, (r N : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.2 (by
      simpa only [hrReal] using summable_chebyshev_trace ε)
  have he : (∑' N, μ (s N)) ≠ ∞ :=
    ne_top_of_le_ne_top hr (ENNReal.tsum_le_tsum hb)
  simpa only [s, Z, Set.mem_ofPred_eq, not_le] using
    (MeasureTheory.ae_eventually_notMem he : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ω ∉ s N)

/-- The normalized trace of a squared GUE matrix converges to one almost surely.
Each size uses independent standard real Gaussian coordinates. -/
theorem ae_tendsto_normalizedTrace_gue_sq
    {g : (N : ℕ) → Fin (N + 1) × Fin (N + 1) → Ω → ℝ}
    (hg : ∀ N, HasGUECoordinates (g N) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N ↦ normalizedTrace (gueMatrix (fun p ↦ g N p ω) * gueMatrix (fun p ↦ g N p ω)))
      atTop (𝓝 1) := by
  have h : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ N in atTop,
      |normalizedTrace (gueMatrix (fun p ↦ g N p ω) * gueMatrix (fun p ↦ g N p ω)) - 1| <
        1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k ↦ ae_eventually_trace_deviation_lt hg (by positivity)
  filter_upwards [h] with ω hω
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  simpa only [Real.dist_eq] using (hω k).mono fun _ hN ↦ hN.trans hk

/-- The sum of the normalized quadratic traces of a (d)-tuple tends almost surely to (d). -/
theorem ae_tendsto_squareTraceSum_gue {d : ℕ}
    {g : (N : ℕ) → Fin d → Fin (N + 1) × Fin (N + 1) → Ω → ℝ}
    (hg : ∀ N i, HasGUECoordinates (g N i) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N ↦ squareTraceSum (fun i ↦ gueMatrix (fun p ↦ g N i p ω)))
      atTop (𝓝 (d : ℝ)) := by
  have h := ae_all_iff.2 fun i ↦ ae_tendsto_normalizedTrace_gue_sq (fun N ↦ hg N i)
  filter_upwards [h] with ω hω
  simpa [squareTraceSum] using tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ ↦ hω i)

end WignerDilation.OperatorProofs
