import QuantumOutputControl.MeshGramian
import QuantumOutputControl.Cells

namespace QuantumOutputControl

open MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {j m : Type*} [Fintype j] [Fintype m] [DecidableEq m]

private def matrixActionCLM (h : EuclideanSpace ℝ m) : Matrix m m ℝ →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M ↦ toLp 2 (M *ᵥ h.ofLp)
    map_add' := fun M N ↦ by simp only [Matrix.add_mulVec, WithLp.toLp_add]
    map_smul' := fun r M ↦ by simp only [Matrix.smul_mulVec, WithLp.toLp_smul]; rfl }

omit [DecidableEq m] in
private theorem matrixActionCLM_apply (h : EuclideanSpace ℝ m) (M : Matrix m m ℝ) :
    matrixActionCLM h M = toLp 2 (M *ᵥ h.ofLp) := rfl

omit [DecidableEq m] in
private theorem matrixActionCLM_outer (h k : EuclideanSpace ℝ m) :
    matrixActionCLM h (kernelOuter k) = (inner ℝ h k) • k := by
  rw [matrixActionCLM_apply, kernelOuter, Matrix.vecMulVec_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.toLp_smul]
  rw [toLp_ofLp]
  apply (WithLp.equiv 2 (m → ℝ)).injective
  funext i
  change MulOpposite.op (k.ofLp ⬝ᵥ h.ofLp) • k i = (k.ofLp ⬝ᵥ h.ofLp) • k i
  rw [op_smul_eq_smul]

/-- The continuous Gramian acts by the exact synthesis integral. -/
theorem continuous_gramian_action (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m)
    (hK : ∀ k, Continuous (K k)) (h : EuclideanSpace ℝ m) :
    (toLp 2 (continuousKernelGramian T K *ᵥ h.ofLp) : EuclideanSpace ℝ m) =
      ∑ k, ∫ t in 0..T, (inner ℝ h (K k t)) • K k t := by
  change matrixActionCLM h (continuousKernelGramian T K) = _
  rw [continuousKernelGramian, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hI : IntervalIntegrable (fun t ↦ kernelOuter (K k t)) volume 0 T :=
    (continuous_kernelOuter.comp (hK k)).intervalIntegrable _ _
  rw [← (matrixActionCLM h).intervalIntegral_comp_comm hI]
  exact intervalIntegral.integral_congr fun t _ ↦ matrixActionCLM_outer h (K k t)

/-- The exact continuous Gramian is symmetric. -/
theorem continuous_gramian_hermitian (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m)
    (hK : ∀ k, Continuous (K k)) : (continuousKernelGramian T K).IsHermitian := by
  let L := (Matrix.transposeLinearEquiv m m ℝ ℝ).toLinearMap.toContinuousLinearMap
  change L (continuousKernelGramian T K) = _
  rw [continuousKernelGramian, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hI : IntervalIntegrable (fun t ↦ kernelOuter (K k t)) volume 0 T :=
    (continuous_kernelOuter.comp (hK k)).intervalIntegrable _ _
  rw [← L.intervalIntegral_comp_comm hI]
  apply intervalIntegral.integral_congr
  intro t _
  ext a b
  exact mul_comm _ _

/-- The original coercivity condition makes the continuous output Gramian invertible. -/
theorem continuous_gramian_det_unit {T w : ℝ} (hw : 0 < w)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k))
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (continuousKernelGramian T K *ᵥ x)) :
    IsUnit (continuousKernelGramian T K).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨continuous_gramian_hermitian T K hK, fun x hx ↦ ?_⟩
  exact (mul_pos hw (pow_pos (norm_pos_iff.mpr (fun he ↦ hx (congrArg WithLp.ofLp he))) 2)
    ).trans_le (hG x)

/-- The continuous right lift, with the exact Gramian inverse. -/
def continuousRightLift (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m)
    (z : EuclideanSpace ℝ m) (t : ℝ) : EuclideanSpace ℝ j :=
  let h : EuclideanSpace ℝ m := toLp 2 ((continuousKernelGramian T K)⁻¹ *ᵥ z.ofLp)
  toLp 2 (fun k ↦ inner ℝ h (K k t))

theorem continuous_continuousRightLift (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m)
    (hK : ∀ k, Continuous (K k)) (z : EuclideanSpace ℝ m) :
    Continuous (continuousRightLift T K z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : j ↦ ℝ)).comp
  exact continuous_pi fun k ↦ continuous_const.inner (hK k)

theorem continuousRightLift_sub (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m)
    (z z' : EuclideanSpace ℝ m) (t : ℝ) :
    continuousRightLift T K (z - z') t =
      continuousRightLift T K z t - continuousRightLift T K z' t := by
  apply (WithLp.equiv 2 (j → ℝ)).injective
  funext k
  simp only [continuousRightLift, ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub, inner_sub_left]
  rfl

/-- The unrestricted right lift realizes the prescribed derivative output. -/
theorem continuousRightLift_synthesis (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m)
    (hK : ∀ k, Continuous (K k)) (hG : IsUnit (continuousKernelGramian T K).det)
    (z : EuclideanSpace ℝ m) :
    (∑ k, ∫ t in 0..T, (continuousRightLift T K z t k) • K k t) = z := by
  let G := continuousKernelGramian T K
  let h : EuclideanSpace ℝ m := toLp 2 (G⁻¹ *ᵥ z.ofLp)
  change (∑ k, ∫ t in 0..T, inner ℝ h (K k t) • K k t) = z
  rw [← continuous_gramian_action T K hK h]
  change toLp 2 (G *ᵥ (G⁻¹ *ᵥ z.ofLp)) = z
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, toLp_ofLp]

/-- The exact continuous lift energy and the lower-Gramian bound. -/
theorem continuousRightLift_energy_le {T w : ℝ} (hw : 0 < w)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k))
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (continuousKernelGramian T K *ᵥ x)) (z : EuclideanSpace ℝ m) :
    (∫ t in 0..T, ‖continuousRightLift T K z t‖ ^ 2) ≤ ‖z‖ ^ 2 / w := by
  let G := continuousKernelGramian T K
  let h : EuclideanSpace ℝ m := toLp 2 (G⁻¹ *ᵥ z.ofLp)
  let V := continuousRightLift T K z
  have hU := continuous_gramian_det_unit hw K hK hG
  have hSyn := continuousRightLift_synthesis T K hK hU z
  have hEnergy : (∫ t in 0..T, ‖V t‖ ^ 2) = inner ℝ h z := by
    rw [← hSyn]
    change (∫ t in 0..T, ‖V t‖ ^ 2) = (innerSL ℝ h) (∑ k, ∫ t in 0..T, V t k • K k t)
    rw [map_sum]
    have hSq (k : j) : Continuous (fun t ↦ (V t k) ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : j ↦ ℝ) k).comp
        (continuous_continuousRightLift T K hK z)).pow 2
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hSq k).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro k _
    have hc : Continuous (fun t ↦ V t k • K k t) :=
      ((PiLp.continuous_apply 2 (fun _ : j ↦ ℝ) k).comp
        (continuous_continuousRightLift T K hK z)).smul (hK k)
    rw [← (innerSL ℝ h).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    change (V t k) ^ 2 = inner ℝ h (V t k • K k t)
    rw [inner_smul_right]
    change (V t k) ^ 2 = V t k * V t k
    rw [sq]
  rw [hEnergy]
  have hz : (toLp 2 (G *ᵥ h.ofLp) : EuclideanSpace ℝ m) = z := by
    change toLp 2 (G *ᵥ (G⁻¹ *ᵥ z.ofLp)) = z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec, toLp_ofLp]
  have hlow := hG h.ofLp
  rw [dot_as_inner, toLp_ofLp, hz] at hlow
  have hu := real_inner_le_norm h z
  by_cases he : ‖h‖ = 0
  · have hh : h = 0 := norm_eq_zero.mp he
    rw [hh, inner_zero_left]
    positivity
  have hh : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have hc : ‖h‖ ≤ ‖z‖ / w := by
    apply (le_div_iff₀ hw).mpr
    apply le_of_mul_le_mul_right _ hh
    nlinarith only [hlow.trans hu, mul_comm ‖h‖ ‖z‖]
  exact hu.trans (by
    simpa only [div_mul_eq_mul_div, ← sq] using mul_le_mul_of_nonneg_right hc (norm_nonneg z))

end

end QuantumOutputControl
