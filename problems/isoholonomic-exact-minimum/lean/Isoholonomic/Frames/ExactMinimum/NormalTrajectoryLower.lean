import Isoholonomic.Frames.ExactMinimum.NormalControl
import Isoholonomic.Frames.ExactMinimum.ControlModel
import Isoholonomic.Frames.ExactMinimum.IsoholonomicNormalLower
import Isoholonomic.Frames.ExactMinimum.IsoholonomicCandidateIdentity
import Isoholonomic.Frames.ExactMinimum.MatrixControlFlow

/-! # The finite spectral lower bound on explicit normal trajectories -/

namespace Isoholonomic.NormalTrajectoryLower

open Matrix NormedSpace MeasureTheory Filter
open Isoholonomic.NormalControl Isoholonomic.ControlModel Isoholonomic.BlockEnergy
open Isoholonomic.NormalLower Isoholonomic.ResidueChains Isoholonomic.SpectralChain
open Isoholonomic.ExactLength Isoholonomic.MatrixControlFlow
open Isoholonomic.Frames.IsoholonomicHomogeneous
open Isoholonomic.Frames.IsoholonomicWitness
open scoped BigOperators Matrix.Norms.L2Operator unitInterval ENNReal

noncomputable section

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

private theorem exp_apply_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    (exp A) i j = ∑' k : ℕ, ((k.factorial : ℚ)⁻¹) • (A ^ k) i j := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A).summable
  have hi := (Pi.summable.mp hs) i
  rw [exp_eq_tsum_rat]
  exact (congrArg (fun r : ι → ℂ => r j) (tsum_apply (x := i) hs)).trans (tsum_apply hi)

/-- The exponential of a two-block diagonal matrix is block diagonal. -/
theorem exp_twoBlocks (A : Matrix κ κ ℂ) (D : Matrix ν ν ℂ) :
    exp (fromBlocks A 0 0 D) = fromBlocks (exp A) 0 0 (exp D) := by
  ext (i | i) (j | j) <;>
    simp [exp_apply_series, Matrix.fromBlocks_diagonal_pow]

/-- The flow of a top-block generator acts identically on the normal coordinates. -/
theorem flow_topBlock (K : Matrix κ κ ℂ) (t : ℝ) :
    flow (fromBlocks K (0 : Matrix κ ν ℂ) 0 0) t =
      fromBlocks (flow K t) 0 0 (1 : Matrix ν ν ℂ) := by
  rw [flow, Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_zero, exp_twoBlocks, exp_zero, flow]

omit [DecidableEq κ] [DecidableEq ν] in
private theorem hs_coupling (x : Coupling κ ν) :
    hilbertSchmidtSq (couplingMatrix x) = ‖x‖ ^ 2 := by
  rw [hilbertSchmidtSq, coupling_norm_sq, Finset.sum_comm]
  simp only [Complex.sq_norm]

omit [DecidableEq ν] in
private theorem hs_mul_flow (K : Matrix κ κ ℂ) (hK : Kᴴ = -K)
    (B : Matrix κ ν ℂ) (t : ℝ) :
    hilbertSchmidtSq (flow K t * B) = hilbertSchmidtSq B := by
  have hstar : (flow K t)ᴴ = flow (-K) t := by
    simp only [flow, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hK]
  rw [← trace_gram_re, ← trace_gram_re, Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc Bᴴ,
    ← Matrix.mul_assoc (flow (-K) t) (flow K t) B, opposite_mul_flow, Matrix.one_mul]

/-- The explicit normal control has constant coupling energy in the Euclidean coordinates. -/
theorem control_coupling_norm_sq (K : Matrix κ κ ℂ) (hK : Kᴴ = -K)
    (x : Coupling κ ν) (t : ℝ) :
    ‖couplingCoordinates (control (fromBlocks K 0 0 0) (body x) t).toBlocks₁₂‖ ^ 2 = ‖x‖ ^ 2 := by
  have hneg : -(fromBlocks K 0 0 (0 : Matrix ν ν ℂ)) = fromBlocks (-K) 0 0 0 := by
    rw [Matrix.fromBlocks_neg]
    simp
  have h12 : (control (fromBlocks K 0 0 0) (body x) t).toBlocks₁₂ =
      flow K t * couplingMatrix x := by
    rw [NormalControl.control, flow_topBlock, hneg, flow_topBlock, body]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₂]
  rw [← hs_coupling, couplingMatrix_coordinates, h12, hs_mul_flow K hK, hs_coupling]

private def z : ℂ := 2 * Real.pi * Complex.I

private theorem z_ne_zero : z ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem z_star_inv : star z⁻¹ = -z⁻¹ := by
  have hz : star z = -z := by
    change (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I) =
      -(2 * (Real.pi : ℂ) * Complex.I)
    rw [map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [star_inv₀, hz, inv_neg]

private theorem z_norm : ‖z‖ = 2 * Real.pi := by
  simp [z, Real.pi_pos.le]

omit [DecidableEq κ] [DecidableEq ν] in
private theorem scaled_hs (B : Matrix κ ν ℂ) :
    (2 * Real.pi) ^ 2 * hilbertSchmidtSq (z⁻¹ • B) = hilbertSchmidtSq B := by
  have h : hilbertSchmidtSq (z⁻¹ • B) = ‖z⁻¹‖ ^ 2 * hilbertSchmidtSq B := by
    unfold hilbertSchmidtSq
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.norm_mul, mul_pow, Finset.mul_sum]
  rw [h, norm_inv, z_norm, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]

/-- Apply the sharp finite spectral bound to the endpoint of an explicit normal trajectory. -/
theorem normal_trajectory_lower_bound (K Γ : Matrix κ κ ℂ) (x : Coupling κ ν)
    (D : Matrix ν ν ℂ) (hK : Kᴴ = -K) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hD : D ∈ unitary (Matrix ν ν ℂ)) (hd : 0 < Fintype.card ν)
    (he : trajectory 1 (fromBlocks K 0 0 0) (body x) 1 = fromBlocks Γ 0 0 D)
    {m : ℕ} (Q : Fin m → ℝ) (hQ : Monotone Q) (hQmem : ∀ i, 0 < Q i ∧ Q i < 1)
    (hQroots : Γ.charpoly.roots = Multiset.replicate (Fintype.card κ - m) (1 : ℂ) +
      Finset.univ.val.map (fun i => Complex.exp (-(2 * Real.pi * Complex.I) * (Q i : ℂ)))) :
    (∑ r : Fin (Fintype.card ν), (2 * Real.pi) ^ 2 * symmetricPhaseCost (chainPhases Q r)) ≤
      ‖x‖ ^ 2 := by
  let K' := fromBlocks K 0 0 (0 : Matrix ν ν ℂ)
  let A := z⁻¹ • K
  let B := z⁻¹ • couplingMatrix x
  have hA : A.IsHermitian := by
    change (z⁻¹ • K)ᴴ = z⁻¹ • K
    rw [Matrix.conjTranspose_smul, z_star_inv, hK, neg_smul, smul_neg, neg_neg]
  have hza : z • A = K := by
    dsimp only [A]
    rw [smul_smul, mul_inv_cancel₀ z_ne_zero, one_smul]
  have hzB : z • B = couplingMatrix x := by
    dsimp only [B]
    rw [smul_smul, mul_inv_cancel₀ z_ne_zero, one_smul]
  have hZ : z • fromBlocks A B Bᴴ 0 = K' + body x := by
    have hzBc : z • Bᴴ = -(couplingMatrix x)ᴴ := by
      dsimp only [B]
      rw [Matrix.conjTranspose_smul, z_star_inv, smul_smul, mul_neg,
        mul_inv_cancel₀ z_ne_zero, neg_smul, one_smul]
    rw [Matrix.fromBlocks_smul, hza, hzB, hzBc, smul_zero]
    dsimp only [K', body]
    rw [Matrix.fromBlocks_add, add_zero, zero_add, zero_add, add_zero]
  have hflow : flow (K' + body x) 1 = fromBlocks Γ 0 0 D * flow K' 1 := by
    have h := congrArg (fun M => M * flow K' 1) he
    change (1 * (flow (K' + body x) 1 * flow (-K') 1)) * flow K' 1 = _ at h
    rw [one_mul, mul_assoc, opposite_mul_flow, mul_one] at h
    exact h
  have hExp : exp (z • fromBlocks A B Bᴴ 0) = fromBlocks (Γ * exp (z • A)) 0 0 D := by
    rw [hZ, hza]
    have ht : flow K' 1 = fromBlocks (exp K) 0 0 (1 : Matrix ν ν ℂ) := by
      rw [show K' = fromBlocks K 0 0 (0 : Matrix ν ν ℂ) from rfl, flow_topBlock, flow, one_smul]
    rw [ht, Matrix.fromBlocks_multiply] at hflow
    simpa only [flow, one_smul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero,
      zero_add] using hflow
  have hb := normal_generator_lower_bound A Γ B D hA hΓ hD hd hExp Q hQ hQmem hQroots
  rw [scaled_hs, hs_coupling] at hb
  exact hb


/-- The norm of an actual (L^2) control agrees with the norm of its initial normal coupling
when its representative equals the explicit normal control almost everywhere. -/
theorem control_norm_eq_of_ae_normal (K : Matrix κ κ ℂ) (x : Coupling κ ν)
    (u : Control κ ν) (hK : Kᴴ = -K)
    (hu : (fun t : I => u t) =ᵐ[(volume : Measure I)] fun t : I =>
      couplingCoordinates (NormalControl.control (fromBlocks K 0 0 0) (body x) (t :
        ℝ)).toBlocks₁₂) :
    ‖u‖ = ‖x‖ := by
  have hnorm : ∀ᵐ t : I ∂(volume : Measure I), ‖u t‖ = ‖(fun _ : I => x) t‖ := by
    filter_upwards [hu] with t ht
    rw [ht]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      (control_coupling_norm_sq K hK x (t : ℝ))
  rw [Lp.norm_def, eLpNorm_congr_norm_ae hnorm, eLpNorm_const' x (by norm_num) (by norm_num)]
  simp

/-- The canonical candidate cost is bounded by the constant energy of the normal trajectory. -/
theorem candidateSq_le_initial_normal_energy (K Γ : Matrix κ κ ℂ) (x : Coupling κ ν)
    (D : Matrix ν ν ℂ) (hK : Kᴴ = -K) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hD : D ∈ unitary (Matrix ν ν ℂ)) (hd : 0 < Fintype.card ν)
    (he : trajectory 1 (fromBlocks K 0 0 0) (body x) 1 = fromBlocks Γ 0 0 D) :
    candidateSq (Fintype.card ν) (nonunitPhases Γ) ≤ ‖x‖ ^ 2 := by
  have hN : Fintype.card κ < Fintype.card (κ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  obtain ⟨m, q, horder, hq, hroots, _⟩ :=
    exists_residue_phase_loop_of_gate (ι := κ ⊕ ν) Γ hΓ hN
  have hphases := nonunitPhases_of_roots Γ q horder hq hroots
  have hcomplex (i : Fin m) :
      E (-(2 * Real.pi * q i)) 1 = Complex.exp (-(2 * Real.pi * Complex.I) * (q i : ℂ)) := by
    rw [E_eq]
    push_cast
    congr 1
    ring
  simp_rw [hcomplex] at hroots
  have hlower := normal_trajectory_lower_bound K Γ x D hK hΓ hD hd he q horder hq hroots
  change residuePhaseCost q (Fintype.card ν) ≤ ‖x‖ ^ 2 at hlower
  rw [residuePhaseCost_eq_candidateSq hd q horder, ← hphases] at hlower
  exact hlower

/-- The canonical lower bound for the energy of a Hilbert-space control with a normal
representative and a unitary endpoint of the prescribed block form. -/
theorem candidateSq_le_normal_control_energy (K Γ : Matrix κ κ ℂ) (x : Coupling κ ν)
    (D : Matrix ν ν ℂ) (u : Control κ ν) (hK : Kᴴ = -K) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hd : 0 < Fintype.card ν)
    (he : trajectory 1 (fromBlocks K 0 0 0) (body x) 1 = fromBlocks Γ 0 0 D)
    (hEnd : fromBlocks Γ 0 0 D ∈ unitary (Ambient κ ν))
    (hu : (fun t : I => u t) =ᵐ[(volume : Measure I)] fun t : I =>
      couplingCoordinates (NormalControl.control (fromBlocks K 0 0 0) (body x) (t :
        ℝ)).toBlocks₁₂) :
    candidateSq (Fintype.card ν) (nonunitPhases Γ) ≤ ‖u‖ ^ 2 := by
  have hGram := Unitary.star_mul_self_of_mem hEnd
  change (fromBlocks Γ 0 0 D)ᴴ * fromBlocks Γ 0 0 D = 1 at hGram
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at hGram
  have h22 := congrArg Matrix.toBlocks₂₂ hGram
  have hone : (1 : Ambient κ ν).toBlocks₂₂ = (1 : Matrix ν ν ℂ) := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]
  have hD : D ∈ unitary (Matrix ν ν ℂ) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add,
      Matrix.toBlocks_fromBlocks₂₂, hone] using h22
  rw [control_norm_eq_of_ae_normal K x u hK hu]
  exact candidateSq_le_initial_normal_energy K Γ x D hK hΓ hD hd he

#print axioms candidateSq_le_normal_control_energy
#print axioms control_norm_eq_of_ae_normal
#print axioms exp_twoBlocks
#print axioms control_coupling_norm_sq
#print axioms normal_trajectory_lower_bound

end

end Isoholonomic.NormalTrajectoryLower
