import QuantumOutputControl.RelativeEvolution

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem norm_left_right_le (U A V : Matrix n n ℂ) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖U * A * V‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖U * A‖ * ‖V‖ := norm_mul_le _ _
    _ ≤ ‖U * A‖ := mul_le_of_le_one_right (norm_nonneg _) hV
    _ ≤ ‖U‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hU

/-- The actual interaction Hamiltonian preserves the Euclidean operator norm at every time. -/
theorem relativeCoefficient_norm {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) (hA : ∀ᵐ t, t ∈ Icc a b → (A t)ᴴ = -A t)
    (H : ℝ → Matrix n n ℂ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖relativeCoefficient U H t‖ = ‖H t‖ := by
  have hu := fundamental_norm_le_one hab U hA ht
  have hi : ‖U.inv t‖ ≤ 1 := by
    rw [fundamental_inverse_eq_conjTranspose hab U hA ht, Matrix.l2_opNorm_conjTranspose]
    exact hu
  apply le_antisymm (norm_left_right_le _ _ _ hi hu)
  have he : U.sol t * relativeCoefficient U H t * U.inv t = H t := by
    unfold relativeCoefficient
    calc
      _ = (U.sol t * U.inv t) * H t * (U.sol t * U.inv t) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [U.sol_mul_inv t ht, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = ‖U.sol t * relativeCoefficient U H t * U.inv t‖ := congrArg norm he.symm
    _ ≤ _ := norm_left_right_le _ _ _ hu hi

omit [Fintype n] [DecidableEq n] in
/-- The actual evolution under a Hermitian coefficient uses the Schrödinger sign convention. -/
theorem schrodinger_coefficient_skew {H : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hH : ∀ᵐ t, t ∈ Icc a b → (H t)ᴴ = H t) :
    ∀ᵐ t, t ∈ Icc a b → (Complex.I • H t)ᴴ = -(Complex.I • H t) := by
  filter_upwards [hH] with t ht hmem
  rw [Matrix.conjTranspose_smul, ht hmem, Complex.star_def, Complex.conj_I, neg_smul]

private theorem conjugated_skew {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) (hA : ∀ᵐ t, t ∈ Icc a b → (A t)ᴴ = -A t)
    {D : ℝ → Matrix n n ℂ} (hD : ∀ᵐ t, t ∈ Icc a b → (D t)ᴴ = -D t) :
    ∀ᵐ t, t ∈ Icc a b → (relativeCoefficient U D t)ᴴ = -relativeCoefficient U D t := by
  filter_upwards [hD] with t ht hmem
  unfold relativeCoefficient
  rw [fundamental_inverse_eq_conjTranspose hab U hA hmem, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ht hmem]
  noncomm_ring

private theorem interaction_eq {A H : ℝ → Matrix n n ℂ} {T : ℝ}
    (U : FundamentalSolution A 0 T) {t : ℝ} :
    relativeCoefficient U (fun s ↦ Complex.I • H s) t =
      Complex.I • relativeCoefficient U H t := by
  unfold relativeCoefficient
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact relative propagator and first-order remainder from the actual unitary trajectories. -/
theorem schrodinger_relative_bounds
    {A H : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (U : FundamentalSolution A 0 T)
    (Y : FundamentalSolution (fun s ↦ A s + Complex.I • H s) 0 T)
    (hA : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t)
    (hiH : IntervalIntegrable H volume 0 T)
    (hhH : ∀ᵐ t, t ∈ Icc 0 T → (H t)ᴴ = H t) :
    ∃ W : FundamentalSolution (relativeCoefficient U (fun s ↦ Complex.I • H s)) 0 T,
      (∀ t ∈ Icc 0 T, Y.sol t = U.sol t * W.sol t) ∧
      (∀ t ∈ Icc 0 T, ‖W.sol t - 1‖ ≤ ∫ s in 0..t, ‖H s‖) ∧
      ‖W.sol T - 1 - (∫ s in 0..T, (-Complex.I) • relativeCoefficient U H s)‖ ≤
        (∫ s in 0..T, ‖H s‖) ^ 2 / 2 := by
  obtain ⟨W, hW⟩ := exists_relative_evolution hT U Y (hiH.smul Complex.I)
  let V := relativeCoefficient U H
  have hV : IntervalIntegrable V volume 0 T := relativeCoefficient_integrable U hiH
  have hskew := conjugated_skew hT U hA (schrodinger_coefficient_skew hhH)
  have hInteg (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable V volume 0 t := hV.mono_set
    (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in 0..t, ‖V s‖) = ∫ s in 0..t, ‖H s‖ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact relativeCoefficient_norm hT U hA H ⟨hs.1, hs.2.trans ht.2⟩
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) :
      W.sol t - 1 = ∫ s in 0..t, (-Complex.I) • (V s * W.sol s) := by
    rw [W.sol_eq t ht, sub_right_comm, sub_self, zero_sub, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    change -(relativeCoefficient U (fun s ↦ Complex.I • H s) s * W.sol s) =
      (-Complex.I) • (relativeCoefficient U H s * W.sol s)
    rw [interaction_eq, Matrix.smul_mul, neg_smul]
  have hdisp (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖W.sol t - 1‖ ≤ ∫ s in 0..t, ‖V s‖ := by
    refine propagator_displacement V W.sol t ht.1 (hEq t ht) ?_ (hInteg t ht).norm
    intro s hs
    exact fundamental_norm_le_one hT W hskew ⟨hs.1.le, hs.2.trans ht.2⟩
  refine ⟨W, hW, fun t ht ↦ (hdisp t ht).trans_eq (hn t ht), ?_⟩
  have hSub (s : ℝ) :
      (-Complex.I) • (V s * W.sol s) - (-Complex.I) • V s =
        (-Complex.I) • (V s * (W.sol s - 1)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, smul_sub]
  have hVw : IntervalIntegrable (fun s ↦ V s * W.sol s) volume 0 T :=
    hV.mul_continuousOn W.sol_absCont.continuousOn
  have hIVw : IntervalIntegrable (fun s ↦ (-Complex.I) • (V s * W.sol s)) volume 0 T :=
    hVw.smul (-Complex.I)
  have hIV : IntervalIntegrable (fun s ↦ (-Complex.I) • V s) volume 0 T :=
    hV.smul (-Complex.I)
  have hSE : W.sol T - 1 - (∫ s in 0..T, (-Complex.I) • V s) =
      ∫ s in 0..T, (-Complex.I) • (V s * (W.sol s - 1)) := by
    rw [hEq T ⟨hT, le_rfl⟩, ← intervalIntegral.integral_sub hIVw hIV]
    exact intervalIntegral.integral_congr (fun s _ ↦ hSub s)
  exact (propagator_quadratic V W.sol T hT hSE
    (fun s hs ↦ hdisp s ⟨hs.1.le, hs.2⟩) hV.norm).trans_eq
      (by rw [hn T ⟨hT, le_rfl⟩])

/-- First-order stability in the action integrable norm for the actual propagator. -/
theorem schrodinger_terminal_stability
    {A H : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (U : FundamentalSolution A 0 T)
    (Y : FundamentalSolution (fun s ↦ A s + Complex.I • H s) 0 T)
    (hA : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t)
    (hiH : IntervalIntegrable H volume 0 T)
    (hhH : ∀ᵐ t, t ∈ Icc 0 T → (H t)ᴴ = H t) :
    ‖Y.sol T - U.sol T‖ ≤ ∫ s in 0..T, ‖H s‖ := by
  obtain ⟨W, hW, hdisp, _⟩ := schrodinger_relative_bounds hT U Y hA hiH hhH
  have hTerm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rw [hW T hTerm, show U.sol T * W.sol T - U.sol T = U.sol T * (W.sol T - 1) by
    rw [Matrix.mul_sub, Matrix.mul_one]
  ]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (fundamental_norm_le_one hT U hA hTerm))).trans (hdisp T hTerm)

end

end QuantumOutputControl
