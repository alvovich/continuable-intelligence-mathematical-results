import MetzlerReachableReduction.Positivity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped Polynomial

namespace MetzlerReachableReduction

private def e (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

/-- Rank-one square-zero perturbation of the nominal matrix. -/
def nilpotentDirection : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (e 1) (e 0)

def generator (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • nilpotentDirection

noncomputable def impulse (ε t : ℝ) : ℝ :=
  (1 : Fin 2 → ℝ) ⬝ᵥ (NormedSpace.exp (t • generator ε) *ᵥ e 0)

private theorem direction_mul_self : nilpotentDirection * nilpotentDirection = 0 := by
  rw [nilpotentDirection, vecMulVec_mul_vecMulVec]
  simp [e]

private theorem generator_entries (ε : ℝ) : generator ε = !![-1, 0; ε, -1] := by
  rw [Matrix.eta_fin_two (generator ε)]
  simp [generator, nilpotentDirection, e, Matrix.vecMulVec_apply]

theorem generator_metzler {ε : ℝ} (hε : 0 ≤ ε) : Metzler (generator ε) := by
  intro i j hij
  have hN : 0 ≤ nilpotentDirection i j := by
    simp only [nilpotentDirection, Matrix.vecMulVec_apply, e, Pi.single_apply]
    exact mul_nonneg (by split <;> norm_num) (by split <;> norm_num)
  simpa [generator, Matrix.one_apply_ne hij] using mul_nonneg hε hN

/-- The nominal input column is also the inclusion of the reachable line. -/
def nominalInput : Matrix (Fin 2) Unit ℝ := Matrix.replicateCol Unit (e 0)

def nominalReadout : Matrix Unit (Fin 2) ℝ := Matrix.replicateRow Unit 1

def nominalProjection : Matrix Unit (Fin 2) ℝ := Matrix.replicateRow Unit (e 0)

theorem nominal_retraction :
    Nonnegative nominalInput ∧ Nonnegative nominalReadout ∧ Nonnegative nominalProjection ∧
      nominalProjection * nominalInput = 1 ∧
      LinearMap.range nominalInput.mulVecLin = reachable (generator 0) nominalInput := by
  have hnonneg (i : Fin 2) : 0 ≤ e 0 i := by
    simp only [e, Pi.single_apply]
    split <;> norm_num
  refine ⟨fun i _ ↦ hnonneg i, fun _ _ ↦ zero_le_one, fun _ i ↦ hnonneg i, ?_, ?_⟩
  · ext i j
    rw [nominalProjection, nominalInput, Matrix.replicateRow_mul_replicateCol_apply]
    simp [e]
  · apply le_antisymm
    · rintro x ⟨u, rfl⟩
      exact reachSpan_input _ _ u
    · apply reachSpan_le_of_invariant
      · exact fun u ↦ ⟨u, rfl⟩
      · intro x hx
        have h : (generator 0).mulVecLin x = (-1 : ℝ) • x := by
          rw [Matrix.mulVecLin_apply, generator, zero_smul, add_zero, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        rw [h]
        exact Submodule.smul_mem _ _ hx

theorem example_compressed_triple (ε : ℝ) :
    (nominalProjection * generator ε * nominalInput) () () = -1 ∧
      (nominalProjection * nominalInput) () () = 1 ∧
      (nominalReadout * nominalInput) () () = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nominalProjection, nominalInput, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
      Matrix.replicateRow_mul_replicateCol_apply]
    simp [generator_entries, e]
  · rw [nominalProjection, nominalInput, Matrix.replicateRow_mul_replicateCol_apply]
    simp [e]
  · rw [nominalReadout, nominalInput, Matrix.replicateRow_mul_replicateCol_apply]
    simp [e]

theorem generator_charpoly (ε : ℝ) :
    (generator ε).charpoly = (Polynomial.X + 1) ^ 2 := by
  rw [generator_entries, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  norm_num [Polynomial.C_ofNat]
  ring

theorem generator_hurwitz (ε : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((generator ε).map Complex.ofRealHom)) :
    z.re < 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, generator_charpoly,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at hz
  have h : z + 1 = 0 := eq_zero_of_pow_eq_zero hz
  have hreal := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hreal
  linarith

open scoped Matrix.Norms.Operator in
theorem generator_arbitrarily_close (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ‖generator ε - generator 0‖ < δ := by
  have hden : 0 < ‖nilpotentDirection‖ + 1 := by
    linarith [norm_nonneg nilpotentDirection]
  let ε := δ / (‖nilpotentDirection‖ + 1)
  have hε : 0 < ε := div_pos hδ hden
  refine ⟨ε, hε, ?_⟩
  have hdiff : generator ε - generator 0 = ε • nilpotentDirection := by
    simp [generator]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hscaled : ε * (‖nilpotentDirection‖ + 1) = δ :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  linarith [mul_add ε ‖nilpotentDirection‖ 1, mul_one ε]

private theorem exp_of_square_zero (N : Matrix (Fin 2) (Fin 2) ℝ) (h : N * N = 0) :
    NormedSpace.exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • N ^ k) = 1 + N
  have hsq : N ^ 2 = 0 := by rw [pow_two, h]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hk' : 2 ≤ k := Nat.le_of_not_gt fun hlt ↦ hk (Finset.mem_range.mpr hlt)
    rw [← Nat.add_sub_of_le hk', pow_add, hsq, zero_mul, smul_zero]

private theorem generator_exp (ε t : ℝ) :
    NormedSpace.exp (t • generator ε) =
      Real.exp (-t) • (1 + (t * ε) • nilpotentDirection) := by
  have hcomm : Commute ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((t * ε) • nilpotentDirection) := (Commute.one_left _).smul_left _
  have hsq : ((t * ε) • nilpotentDirection) * ((t * ε) • nilpotentDirection) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, direction_mul_self, smul_zero, smul_zero]
  have hscalar : NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  rw [generator, smul_add, smul_smul, mul_neg, mul_one, smul_smul,
    Matrix.exp_add_of_commute _ _ hcomm, hscalar, exp_of_square_zero _ hsq,
    Matrix.smul_mul, Matrix.one_mul]

theorem impulse_formula (ε t : ℝ) : impulse ε t = Real.exp (-t) * (1 + ε * t) := by
  have hN : nilpotentDirection *ᵥ e 0 = e 1 := by
    rw [nilpotentDirection, Matrix.vecMulVec_mulVec]
    simp [e]
  rw [impulse, generator_exp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hN, dotProduct_smul, dotProduct_add, dotProduct_smul]
  simp only [e, dotProduct_single, Pi.one_apply, mul_one]
  ring

theorem impulse_is_nominal_io (ε t : ℝ) :
    impulse ε t = (nominalReadout * NormedSpace.exp (t • generator ε) * nominalInput) () () := by
  rw [impulse, nominalReadout, nominalInput, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
    Matrix.replicateRow_mul_replicateCol_apply]

theorem no_scalar_impulse {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ a b c : ℝ, ∀ t : ℝ, 0 ≤ t → impulse ε t = c * Real.exp (t * a) * b := by
  rintro ⟨a, b, c, h⟩
  have hidentity : impulse ε 0 * impulse ε 2 = impulse ε 1 ^ 2 := by
    rw [h 0 (by norm_num), h 2 (by norm_num), h 1 (by norm_num)]
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul, pow_two]
    rw [two_mul, Real.exp_add]
    ring
  simp only [impulse_formula, neg_zero, Real.exp_zero, mul_zero, add_zero, one_mul,
    mul_one, pow_two] at hidentity
  have hexp : Real.exp (-(2 : ℝ)) = Real.exp (-(1 : ℝ)) * Real.exp (-(1 : ℝ)) := by
    rw [← Real.exp_add]
    norm_num
  rw [hexp] at hidentity
  nlinarith [mul_pos (sq_pos_of_pos hε) (mul_pos (Real.exp_pos (-1)) (Real.exp_pos (-1)))]

/-- The scalar transfer function evaluated through the actual complex matrix resolvent. -/
noncomputable def transfer (ε : ℝ) (s : ℂ) : ℂ :=
  (1 : Fin 2 → ℂ) ⬝ᵥ
    (((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (generator ε).map Complex.ofRealHom)⁻¹) *ᵥ
      Pi.single 0 1)

theorem transfer_formula (ε : ℝ) (s : ℂ) (hs : s + 1 ≠ 0) :
    transfer ε s = 1 / (s + 1) + (ε : ℂ) / (s + 1) ^ 2 := by
  have hmat : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (generator ε).map Complex.ofRealHom =
      !![s + 1, 0; -(ε : ℂ), s + 1] := by
    rw [generator_entries, Matrix.eta_fin_two
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (!![-1, 0; ε, -1] : Matrix _ _ ℝ).map
        Complex.ofRealHom)]
    simp [sub_eq_add_neg]
  have hinv : (!![s + 1, 0; -(ε : ℂ), s + 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![1 / (s + 1), 0; (ε : ℂ) / (s + 1) ^ 2, 1 / (s + 1)] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    have hdiag : (s + 1) * (1 / (s + 1)) = 1 := by field_simp
    have hoff : -(ε : ℂ) * (1 / (s + 1)) + (s + 1) * ((ε : ℂ) / (s + 1) ^ 2) = 0 := by
      field_simp
      ring
    rw [hdiag, hoff]
  rw [transfer, hmat, hinv, Matrix.mulVec_single_one, dotProduct, Fin.sum_univ_two]
  simp

theorem transfer_cleared_numerator (ε : ℝ) (s : ℂ) (hs : s + 1 ≠ 0) :
    (s + 1) ^ 2 * transfer ε s = s + 1 + (ε : ℂ) := by
  rw [transfer_formula ε s hs]
  field_simp

theorem double_pole_numerator_nonzero {ε : ℝ} (hε : 0 < ε) :
    (-1 : ℂ) + 1 + (ε : ℂ) ≠ 0 := by
  simpa using ne_of_gt hε

end MetzlerReachableReduction
