import WignerDilation.OperatorProofs.DirectedLimit
import WignerDilation.OperatorProofs.GUETailTransfer

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Dilation bounds and the all-level directed gap from upper spectral estimates -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable def gueFamily {Ω : Type*} {d : ℕ}
    (g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ)
    (N : ℕ) (ω : Ω) (i : Fin d) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  gueMatrix (fun p => g N (i, p) ω)

theorem matrixDilationConstant_nonneg {d n : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ matrixDilationConstant Y := by
  unfold matrixDilationConstant operatorDilationConstant
  exact Real.sInf_nonneg fun _ h => h.1.le

theorem directed_gap_of_dilation_lower {d : ℕ} (hd : 0 < d)
    (X : (N : ℕ) → Fin d → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ N i, (X N i).IsHermitian)
    (hM : ∀ b > 2 * Real.sqrt d, ∀ᶠ N in atTop, signNormMax (X N) < b)
    (hlo : Real.sqrt d / 4 ≤ liminf (fun N =>
      matrixDilationConstant (fun i => (2 : ℝ)⁻¹ • X N i)) atTop) :
    (Real.sqrt d / 4 - 1) / Real.sqrt d ≤
      liminf (fun N => directedSemicircularDistance (fun i => (2 : ℝ)⁻¹ • X N i)) atTop := by
  let Y (N : ℕ) (i : Fin d) := (2 : ℝ)⁻¹ • X N i
  let c := fun N => matrixDilationConstant (Y N)
  let δ := fun N => directedSemicircularDistance (Y N)
  have hd' : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hY (N : ℕ) (i : Fin d) : (Y N i).IsHermitian :=
    (hX N i).smul (IsSelfAdjoint.all _)
  have hupper : ∀ᶠ N in atTop, δ N ≤ 3 * (2 * Real.sqrt d + 1) := by
    filter_upwards [hM _ (lt_add_one _)] with N hN
    have hn := half_tuple_norm_le_signNormMax (X N)
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (directedMatrixRangeDistance_to_semicircular_le (fun i => (hY N i).isSelfAdjoint))
    rw [ENNReal.toReal_ofReal (by positivity)] at he
    exact he.trans (by dsimp [Y] at *; linarith)
  apply le_of_forall_lt
  intro x hx
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  have hy' : 1 + y * Real.sqrt d < Real.sqrt d / 4 := by
    have h := (lt_div_iff₀ hd').mp hy
    linarith
  apply hxy.trans_le
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hupper)
  have he := eventually_lt_of_lt_liminf (hy'.trans_le hlo)
    (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (fun N => matrixDilationConstant_nonneg (Y N))))
  filter_upwards [he] with N hN
  apply le_trans _ (directedSemicircularDistance_lower hd (Nat.succ_pos N) (Y N) (hY N))
  apply (le_div_iff₀ hd').mpr
  change y * Real.sqrt d ≤ c N - 1
  change 1 + y * Real.sqrt d < c N at hN
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

theorem ae_signNormMax_upper_of_scalar_summable (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N p, HasLaw (g N p) (gaussianReal 0 1) μ)
    (hTail : ∀ r > 2, (∑' N, gueNormUpperTail (N + 1) r) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ b > 2 * Real.sqrt d, ∀ᶠ N in atTop, signNormMax (gueFamily g N ω) < b := by
  have hd' : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have part {b : ℝ} (hb : 2 * Real.sqrt d < b) :
      ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, signNormMax (gueFamily g N ω) < b := by
    have hr : 2 < b / Real.sqrt d := (lt_div_iff₀ hd').mpr hb
    have hscale : Real.sqrt d * (b / Real.sqrt d) = b := by field_simp
    have he := ae_eventually_signNormMax_gue_lt_of_summable_tail hd hi hg (hTail _ hr)
    filter_upwards [he] with ω hω
    filter_upwards [hω] with N hN
    rw [hscale] at hN
    exact hN
  have hcount : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ N in atTop, signNormMax (gueFamily g N ω) <
      2 * Real.sqrt d + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => part (lt_add_of_pos_right _ (by positivity))
  filter_upwards [hcount] with ω hω
  intro b hb
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  exact (hω k).mono fun N h => h.trans (by linarith)
end WignerDilation.OperatorProofs
