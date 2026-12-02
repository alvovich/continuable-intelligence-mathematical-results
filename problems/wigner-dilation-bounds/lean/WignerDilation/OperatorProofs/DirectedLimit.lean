import WignerDilation.OperatorProofs.RangeFiniteness
import WignerDilation.OperatorProofs.DeterministicLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter FiniteTuples
open scoped BigOperators Topology ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The real value of the finite one-sided matrix range distance to the actual
half-scaled Fock tuple. -/
noncomputable def directedSemicircularDistance {d n : ℕ}
    (X : Fin d → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (directedMatrixRangeDistance X (fun i : Fin d ↦ (2 : ℝ)⁻¹ • semicircular i)).toReal

/-- The original lower bound for a finite Hermitian tuple and the real directed distance. -/
theorem directedSemicircularDistance_lower {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (X : Fin d → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i, (X i).IsHermitian) :
    (matrixDilationConstant X - 1) / Real.sqrt d ≤ directedSemicircularDistance X := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs := directedMatrixRangeDistance_to_semicircular_le
    (fun i ↦ (hX i).isSelfAdjoint)
  have h := directedMatrixRangeDistance_to_semicircular_lower hn X hX
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  exact (ENNReal.ofReal_le_iff_le_toReal ht).mp (by
    simpa only [Fintype.card_fin] using h)

private theorem signedNorm_le_signNormMax {d n : ℕ}
    (X : Fin d → Matrix (Fin n) (Fin n) ℂ) (ε : Signs (Fin d)) :
    ‖signedSum X ε‖ ≤ signNormMax X := by
  unfold signNormMax
  exact Finset.le_sup' (f := fun ε ↦ ‖signedSum X ε‖) (Finset.mem_univ ε)

private theorem coord_norm_le_signNormMax {d n : ℕ}
    (X : Fin d → Matrix (Fin n) (Fin n) ℂ) (i : Fin d) :
    ‖X i‖ ≤ signNormMax X := by
  let ε : Signs (Fin d) := fun _ ↦ true
  have hdif : signedSum X ε - signedSum X (flip i ε) = (2 : ℝ) • X i := by
    simp only [signedSum, ← Finset.sum_sub_distrib, ← sub_smul]
    have ht : ∀ j, (sign ε j - sign (flip i ε) j) • X j =
        if j = i then (2 : ℝ) • X i else 0 := by
      intro j
      by_cases h : j = i
      · subst j
        rw [if_pos rfl, sign_flip_self]
        norm_num [ε, BinarySigns.sign]
      · rw [if_neg h, sign_flip_of_ne ε h, sub_self, zero_smul]
    simp_rw [ht]
    simp
  have hp := norm_sub_le (signedSum X ε) (signedSum X (flip i ε))
  rw [hdif, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
  linarith [signedNorm_le_signNormMax X ε, signedNorm_le_signNormMax X (flip i ε)]

theorem half_tuple_norm_le_signNormMax {d n : ℕ}
    (X : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ‖fun i ↦ (2 : ℝ)⁻¹ • X i‖ ≤ signNormMax X := by
  have hp : 0 ≤ signNormMax X :=
    (norm_nonneg _).trans (signedNorm_le_signNormMax X (fun _ ↦ false))
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  have h := coord_norm_le_signNormMax X i
  linarith [norm_nonneg (X i)]

/-- The deterministic limiting implication in the original directed-distance statement.
The source uses the true all-level directed matrix range distance. -/
theorem directedSemicircularDistance_liminf {d : ℕ} (hd : 17 ≤ d)
    (X : (N : ℕ) → Fin d → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ N i, (X N i).IsHermitian)
    (ha : Tendsto (fun N ↦ squareTraceSum (X N)) atTop (𝓝 (d : ℝ)))
    (hb : Tendsto (fun N ↦ signNormMax (X N)) atTop (𝓝 (2 * Real.sqrt d))) :
    (Real.sqrt d / 4 - 1) / Real.sqrt d ≤
      Filter.liminf (fun N ↦ directedSemicircularDistance (fun i ↦ (2 : ℝ)⁻¹ • X N i)) atTop := by
  let Y := fun (N : ℕ) (i : Fin d) ↦ (2 : ℝ)⁻¹ • X N i
  let u := fun N ↦ directedSemicircularDistance (Y N)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd := Real.sqrt_pos.mpr hd'
  have hY (N : ℕ) (i : Fin d) : (Y N i).IsHermitian :=
    (hX N i).smul (IsSelfAdjoint.all _)
  have hupper : ∀ᶠ N in atTop, u N ≤ 3 * (2 * Real.sqrt d + 1) := by
    filter_upwards [(tendsto_order.1 hb).2 _ (lt_add_one _)] with N hN
    have hnorm := half_tuple_norm_le_signNormMax (X N)
    have hh := directedMatrixRangeDistance_to_semicircular_le (fun i ↦ (hY N i).isSelfAdjoint)
    have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (by positivity)] at hf
    exact hf.trans (by dsimp [Y] at *; linarith)
  have hcb := isCoboundedUnder_ge_of_eventually_le atTop hupper
  have hs : ∀ᶠ N in atTop, X N ≠ 0 := by
    filter_upwards [(tendsto_order.1 ha).1 0 hd'] with N hN
    intro h
    simp [h, squareTraceSum, normalizedTrace] at hN
  have hvalue : (d : ℝ) / (2 * (2 * Real.sqrt d)) = Real.sqrt d / 4 := by
    have hn : 2 * (2 * Real.sqrt (d : ℝ)) ≠ 0 := by positivity
    apply (div_eq_iff hn).mpr
    nlinarith [Real.sq_sqrt hd'.le]
  have ht := ha.div (tendsto_const_nhds.mul hb) (show 2 * (2 * Real.sqrt (d : ℝ)) ≠ 0 by positivity)
  rw [hvalue] at ht
  apply le_of_forall_lt
  intro q hq
  obtain ⟨p, hqp, hp⟩ := exists_between hq
  have hpm : 1 + Real.sqrt d * p < Real.sqrt d / 4 := by
    have hh := (lt_div_iff₀ hsd).mp hp
    nlinarith
  apply hqp.trans_le
  apply Filter.le_liminf_of_le hcb
  filter_upwards [hs, (tendsto_order.1 ht).1 _ hpm] with N hN hlt
  have h₁ := (matrix_dilation_constant_bounds (hX N) hN).1
  have h₂ := directedSemicircularDistance_lower (by omega : 0 < d) (Nat.succ_pos N)
    (Y N) (hY N)
  have h₃ : p ≤ (matrixDilationConstant (Y N) - 1) / Real.sqrt (d : ℝ) := by
    apply (le_div_iff₀ hsd).mpr
    change squareTraceSum (X N) / (2 * signNormMax (X N)) ≤ matrixDilationConstant (Y N) at h₁
    change 1 + Real.sqrt (d : ℝ) * p < squareTraceSum (X N) / (2 * signNormMax (X N)) at hlt
    nlinarith
  exact h₃.trans h₂

end WignerDilation.OperatorProofs
