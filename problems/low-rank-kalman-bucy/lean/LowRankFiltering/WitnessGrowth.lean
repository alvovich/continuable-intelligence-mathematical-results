import LowRankFiltering.OptimalCovariance
import Mathlib.Analysis.Calculus.MeanValue

/-! # The actual implemented propagator has the stated growing adjoint mode -/

namespace LowRankFiltering

open Matrix Set ProbabilityTheory MeasureTheory
open scoped Matrix.Norms.L2Operator ProbabilityTheory NNReal

noncomputable def coRotatingMode (t : ℝ) : Column := rotation t * unstableMode

noncomputable def witnessImplementedTransition {T : ℝ}
    (E : HorizonFrame implementedDrift T) (t s : ℝ) : Mat3 := E.forward t * E.backward s

private theorem movingRow_derivative {T : ℝ} (E : HorizonFrame implementedDrift T)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    EntryDerivative (fun t => (coRotatingMode t)ᵀ * witnessImplementedTransition E t s)
      ((coRotatingMode t)ᵀ * witnessImplementedTransition E t s) t := by
  have hMode := (rotation_derivative t).mul
    (show EntryDerivative (fun _ => unstableMode) 0 t from fun i j => by
      simpa only [Matrix.zero_apply] using (hasDerivAt_const t (unstableMode i j)))
  have hMode' :
      EntryDerivative coRotatingMode (rotation t * rotationGenerator * unstableMode) t := by
    unfold coRotatingMode
    simpa only [Matrix.mul_zero,add_zero] using hMode
  have hF := (E.derivative t ht).mul
    (show EntryDerivative (fun _ => E.backward s) 0 t from fun i j => by
      simpa only [Matrix.zero_apply] using (hasDerivAt_const t (E.backward s i j)))
  have hF' : EntryDerivative (fun r => witnessImplementedTransition E r s)
      (implementedDrift t * witnessImplementedTransition E t s) t := by
    simpa only [witnessImplementedTransition,Matrix.mul_zero,add_zero,Matrix.mul_assoc] using hF
  have h := hMode'.transpose.mul hF'
  let V := witnessImplementedTransition E t s
  have hm : (rotation t * rotationGenerator * unstableMode)ᵀ +
      (coRotatingMode t)ᵀ * implementedDrift t = (coRotatingMode t)ᵀ := by
    have h := congrArg Matrix.transpose (mode_transport t (reducedSolution t))
    simpa only [coRotatingMode,implementedDrift,implementedGain,Matrix.transpose_add,
      Matrix.transpose_mul,Matrix.transpose_transpose] using h
  have he : (rotation t * rotationGenerator * unstableMode)ᵀ * V +
      (coRotatingMode t)ᵀ * (implementedDrift t * V) = (coRotatingMode t)ᵀ * V := by
    rw [← Matrix.mul_assoc,← Matrix.add_mul,hm]
  exact he ▸ h

set_option maxHeartbeats 1400000 in
-- The scalar entries of the exponentially rescaled moving row have zero derivative.
theorem witness_implemented_growing_row {T : ℝ} (E : HorizonFrame implementedDrift T)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    (coRotatingMode t)ᵀ * witnessImplementedTransition E t s =
      Real.exp (t - s) • (coRotatingMode s)ᵀ := by
  ext i j
  let R (r : ℝ) := ((coRotatingMode r)ᵀ * witnessImplementedTransition E r s) i j
  let f (r : ℝ) := Real.exp (s - r) * R r
  have hD (r : ℝ) (hr : r ∈ Icc s t) : HasDerivAt f 0 r := by
    have hr' : r ∈ Icc 0 T := ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩
    have h := (((hasDerivAt_id r).const_sub s).exp).mul (movingRow_derivative E s hr' i j)
    apply h.congr_deriv
    change Real.exp (s - r) * (-1) * R r + Real.exp (s - r) * R r = 0
    ring
  have hI := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hD r hr).hasDerivWithinAt)
    (fun r _ => by simp : ∀ r ∈ Icc s t, ‖(0 : ℝ)‖ ≤ (0 : ℝ))
    (show s ∈ Icc s t from ⟨le_rfl,hst⟩) ⟨hst,le_rfl⟩
  rw [zero_mul] at hI
  have he : f t = f s := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hI (norm_nonneg _)))
  have hz : R s = (coRotatingMode s)ᵀ i j := by
    unfold R witnessImplementedTransition
    rw [E.inverse s hs,Matrix.mul_one]
  have h := congrArg (fun k => Real.exp (t - s) * k) he
  change Real.exp (t - s) * (Real.exp (s - t) * R t) =
    Real.exp (t - s) * (Real.exp (s - s) * R s) at h
  rw [← mul_assoc,← Real.exp_add,show t - s + (s - t)=0 by ring,sub_self s,Real.exp_zero,
    one_mul,one_mul,hz] at h
  exact h

private theorem movingMode_norm (t : ℝ) : ‖(coRotatingMode t)ᵀ‖ = Real.sqrt 5 := by
  let w := coRotatingMode t
  have h : wᴴ = wᵀ := by ext; rfl
  have hg : wᵀ * w = Matrix.diagonal (fun _ : Fin 1 => (5 : ℝ)) := by
    have he : wᵀ * w = unstableModeᵀ * unstableMode := by
      simp only [w,coRotatingMode,Matrix.transpose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc (rotation t)ᵀ,rotation_transpose_mul,Matrix.one_mul]
    rw [he]
    ext i j
    fin_cases i
    fin_cases j
    simpa using unstable_mode_initial_variance
  have hn : ‖w‖ * ‖w‖ = 5 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,h,hg,Matrix.l2_opNorm_diagonal,pi_norm_const]
    norm_num
  change ‖wᵀ‖ = Real.sqrt 5
  rw [← h,Matrix.l2_opNorm_conjTranspose,← Real.sqrt_sq (norm_nonneg w),pow_two,hn]

theorem witness_implemented_transition_norm_lower {T : ℝ} (E : HorizonFrame implementedDrift T)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    Real.exp (t - s) ≤ ‖witnessImplementedTransition E t s‖ := by
  have h := Matrix.l2_opNorm_mul (coRotatingMode t)ᵀ (witnessImplementedTransition E t s)
  rw [witness_implemented_growing_row E hs ht hst,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),movingMode_norm,movingMode_norm] at h
  exact le_of_mul_le_mul_right (by simpa only [mul_comm (Real.sqrt 5)] using h)
    (Real.sqrt_pos.mpr (by norm_num))

theorem witness_covariance_gap_from_bounds (V P : Mat3) (t B : ℝ)
    (hV : Real.exp (2 * t) ≤ ‖V‖) (hP : ‖P‖ ≤ B) :
    Real.exp (2 * t) - B ≤ ‖V - P‖ := by
  have h := norm_add_le (V - P) P
  rw [sub_add_cancel] at h
  linarith

end LowRankFiltering
