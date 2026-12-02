import WignerDilation.OperatorProofs.GUEBosonOrder
import WignerDilation.OperatorProofs.BosonSquareTransfer
import WignerDilation.OperatorProofs.BosonMomentBound
import WignerDilation.OperatorProofs.PositiveTraceMoment
import WignerDilation.OperatorProofs.TraceMomentTail

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The upper norm edge for the actual normalized Gaussian affine pencils -/

namespace WignerDilation.OperatorProofs

open BigOperators Filter MeasureTheory ProbabilityTheory Matrix
open scoped Kronecker ENNReal MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d k : ℕ}
variable {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

private theorem complex_smul_eq_real_smul {I J : Type*} (a : ℝ) (B : Matrix I J ℂ) :
    (a : ℂ) • B = a • B := algebraMap_smul ℂ a B

private theorem gueAffinePencil_hermitian {N : ℕ} (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (hC : C.IsHermitian)
    (hA : ∀ i, (A i).IsHermitian) (z : Fin d × (Fin N × Fin N) → ℝ) :
    (gueAffinePencil C A z).IsHermitian := by
  change (gueAffinePencil C A z)ᴴ = gueAffinePencil C A z
  simp only [gueAffinePencil, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    hC.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_sum, fun j => (hA j).eq,
    fun f => (gueMatrix_isHermitian f).eq]

private theorem trace_pencil_dom {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (T : Matrix I I ℂ) (hT : T.IsHermitian) (p : ℕ) :
    (‖T‖ ^ 2) ^ p ≤ (Matrix.trace (T ^ (2 * p))).re := by
  have heq : T ^ 2 = Tᴴ * T := by rw [pow_two, hT.eq]
  have hpos : (T ^ 2).PosSemidef := by
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self T
  have hnorm : ‖T ^ 2‖ = ‖T‖ ^ 2 := by
    rw [heq, Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
  simpa only [hnorm, pow_mul T 2 p] using opNorm_pow_le_realTrace_pow hpos p

private theorem ae_eventually_gue_pencil_norm_lt_radius (hk : 0 < k)
    (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (hC : C.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ)
    {b : ℝ} (hb : ‖fockAffinePencil C A‖ < b) :
    ∀ᵐ ω ∂μ, ∀ u > b, ∀ᶠ N in atTop, ‖gueAffinePencil C A (fun q => g N q ω)‖ < u := by
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let f := ‖fockAffinePencil C A‖
  let r := (f + b) / 2
  have hfr : f < r := by dsimp [r, f]; linarith
  have hrb : r < b := by dsimp [r, f]; linarith
  have hb0 : 0 < b := (norm_nonneg _).trans_lt hb
  obtain ⟨K, hK, bound⟩ := norm_bosonSquare_gue_le C A hC hA hfr
  let D : ℝ := 1 + K / (b - r)
  have hbr : 0 < b - r := sub_pos.mpr hrb
  have hD : 0 < D := by dsimp [D]; positivity
  let T (N : ℕ) (ω : Ω) := gueAffinePencil C A (fun q => g N q ω)
  let Z (N p : ℕ) (ω : Ω) := (Matrix.trace (T N ω ^ (2 * p))).re
  have hint (N p : ℕ) : Integrable (Z N p) μ := by
    unfold Z T
    simp_rw [gueAffinePencil_eq_sum, ← complex_smul_eq_real_smul]
    exact integrable_boson_pencil_realTrace (C ⊗ₖ (1 : Matrix (Fin (N+1)) _ ℂ))
      (guePencilCoefficient A) (hg N) (2 * p)
  have hmoment (N p : ℕ) (_hp : 0 < p)
      (hbudget : D * (2 * (p : ℝ) + 1) ^ 1 / ((N : ℝ) + 1) ≤ 1 / 2) :
      (∫ ω, Z N p ω ∂μ) ≤ 2 * ((k : ℝ) * ((N : ℝ) + 1)) * (b ^ 2) ^ p := by
    have hsize : 0 < (N : ℝ) + 1 := by positivity
    have hratio : K / (b - r) ≤ D := by dsimp [D]; linarith
    have hbgt := (div_le_iff₀ hsize).mp hbudget
    rw [pow_one] at hbgt
    have hlim (j : ℕ) (hj : j < 2 * p) : K * ((N : ℝ) + 1)⁻¹ * (j + 1) ≤ b - r := by
      have hjReal : (j : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
      have hmul := mul_le_mul hratio (show (j : ℝ) + 1 ≤ 2 * (p : ℝ) + 1 by linarith)
        (by positivity : 0 ≤ (j : ℝ) + 1) hD.le
      have hKj : K * ((j : ℝ) + 1) ≤ (b - r) * ((N : ℝ) + 1) := by
        have hbound : K / (b - r) * ((j : ℝ) + 1) ≤ (N : ℝ) + 1 := by linarith
        rw [mul_comm, ← mul_div_assoc] at hbound
        have q := (div_le_iff₀ hbr).mp hbound
        linarith only [q, mul_comm K ((j : ℝ) + 1), mul_comm (b - r) ((N : ℝ) + 1)]
      rw [mul_comm K _, mul_assoc, ← div_eq_inv_mul]
      exact (div_le_iff₀ hsize).mpr (by linarith only [hKj])
    have each (j : ℕ) (hj : j < 2 * p) :
        ‖bosonStep (C ⊗ₖ (1 : Matrix (Fin (N+1)) _ ℂ)) (guePencilCoefficient A) j‖ ≤ b := by
      have hnorm := (norm_bosonStep_le_square (C ⊗ₖ (1 : Matrix (Fin (N+1)) _ ℂ))
        (guePencilCoefficient A) j).trans (bound (N+1) (Nat.succ_pos N) (j+1))
      simp only [Nat.cast_add, Nat.cast_one] at hnorm
      exact hnorm.trans (by linarith only [hlim j hj])
    have h := integral_gaussian_pencil_realTrace_le (C ⊗ₖ (1 : Matrix (Fin (N+1)) _ ℂ))
      (guePencilCoefficient A) (hi N) (hg N) (2 * p) hb0.le each
    simp_rw [complex_smul_eq_real_smul, ← gueAffinePencil_eq_sum] at h
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_mul b 2 p] at h
    exact h.trans (by
      rw [mul_assoc (2 : ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have hor := ae_eventually_trace_moment_upper_edge_scaled (fun N ω => ‖T N ω‖ ^ 2) Z
    (pow_pos hb0 2) hD (Nat.cast_pos.mpr hk) 1 (fun _ _ => sq_nonneg _) hint
      (fun N p ω => trace_pencil_dom _ (gueAffinePencil_hermitian C A hC hA _) p) hmoment
  filter_upwards [hor] with ω hall
  intro u hu
  have hu0 := hb0.trans hu
  exact (hall (u ^ 2) (pow_lt_pow_left₀ hu hb0.le (by decide))).mono fun N hN =>
    lt_of_pow_lt_pow_left₀ 2 hu0.le hN

/-- No outliers above the actual free affine-pencil norm, simultaneously for every threshold. -/
theorem ae_eventually_gue_pencil_norm_lt (hk : 0 < k)
    (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (hC : C.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ u > ‖fockAffinePencil C A‖, ∀ᶠ N in atTop,
      ‖gueAffinePencil C A (fun q => g N q ω)‖ < u := by
  let f := ‖fockAffinePencil C A‖
  let b (j : ℕ) := f + (1 : ℝ) / ((j : ℝ) + 1)
  have hb (j : ℕ) : f < b j := lt_add_of_pos_right _ (by positivity)
  have h : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ u > b j, ∀ᶠ N in atTop,
      ‖gueAffinePencil C A (fun q => g N q ω)‖ < u :=
    ae_all_iff.2 fun j => ae_eventually_gue_pencil_norm_lt_radius hk C A hC hA hi hg (hb j)
  filter_upwards [h] with ω hw
  intro u hu
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hu)
  exact hw j u (by dsimp [b, f]; linarith)

end

end WignerDilation.OperatorProofs
