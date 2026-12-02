import LowRankFiltering.CovarianceEvolution
import LowRankFiltering.OperatorBounds
import LowRankFiltering.FundamentalSolution

/-! # An actual normalized transition with pointwise derivatives on every finite horizon -/

namespace LowRankFiltering

open Matrix MeasureTheory Set Filter intervalIntegral LowRankFiltering
open scoped Matrix.Norms.L2Operator Topology

structure HorizonFrame (F : ℝ → Mat3) (T : ℝ) where
  forward : ℝ → Mat3
  backward : ℝ → Mat3
  forwardContinuous : Continuous forward
  backwardContinuous : Continuous backward
  forwardZero : forward 0 = 1
  inverse : ∀ t ∈ Icc 0 T, forward t * backward t = 1
  derivative : ∀ t ∈ Icc 0 T, EntryDerivative forward (F t * forward t) t

set_option maxHeartbeats 1500000 in
-- The absolutely continuous frame upgrades to a derivative from continuity of the drift.
theorem exists_horizonFrame (F : ℝ → Mat3) (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T) :
    Nonempty (HorizonFrame F T) := by
  let a : ℝ := -1
  let b := T + 1
  have hab : a ≤ b := by dsimp [a,b]; linarith
  obtain ⟨S⟩ := exists_fundamentalSolution (A := fun s => -F s) hab
    (hF.neg.intervalIntegrable (μ := volume) _ _)
  let clip (t : ℝ) := max a (min b t)
  have hc : Continuous clip := by unfold clip; fun_prop
  have hclip (t : ℝ) : clip t ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hclip_id (t : ℝ) (ht : t ∈ Icc a b) : clip t = t := by
    dsimp [clip]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let A (t : ℝ) := S.sol (clip t)
  let B (t : ℝ) := S.inv (clip t)
  have hAc : Continuous A := by
    have h := S.sol_absCont.continuousOn
    rw [uIcc_of_le hab] at h
    exact h.comp_continuous hc hclip
  have hBc : Continuous B := by
    have h := S.inv_absCont.continuousOn
    rw [uIcc_of_le hab] at h
    exact h.comp_continuous hc hclip
  have hAB (t : ℝ) : A t * B t = 1 := S.sol_mul_inv _ (hclip t)
  have hBA (t : ℝ) : B t * A t = 1 := S.inv_mul_sol _ (hclip t)
  let U (t : ℝ) := A t * B 0
  let L (t : ℝ) := A 0 * B t
  have hu : Continuous U := hAc.mul continuous_const
  have hl : Continuous L := continuous_const.mul hBc
  have hInv (t : ℝ) : U t * L t = 1 := by
    change (A t * B 0) * (A 0 * B t) = 1
    calc
      _ = A t * (B 0 * A 0) * B t := by noncomm_ring
      _ = 1 := by rw [hBA,Matrix.mul_one,hAB]
  refine ⟨⟨U,L,hu,hl,hAB 0,fun t _ => hInv t,?_⟩⟩
  intro t ht
  have ht' : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [ht.1],by dsimp [b]; linarith [ht.2]⟩
  have hEq (x : ℝ) (hx : x ∈ Icc a b) :
      A x = 1 + ∫ r in a..x, F r * A r := by
    have hG := S.sol_eq x hx
    have hI : (∫ r in a..x, F r * A r) = ∫ r in a..x, F r * S.sol r := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc a b := by
        rw [uIcc_of_le hx.1] at hr
        exact ⟨hr.1,hr.2.trans hx.2⟩
      change F r * S.sol (clip r) = F r * S.sol r
      rw [hclip_id _ hr']
    change S.sol (clip x) = _
    rw [hclip_id _ hx,hI,hG]
    simp only [Matrix.neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add]
  have hI : Continuous (fun r => F r * A r) := hF.mul hAc
  have hD := intervalIntegral.integral_hasDerivAt_right
    (hI.intervalIntegrable (μ := volume) a t) hI.stronglyMeasurable.stronglyMeasurableAtFilter
    hI.continuousAt
  have hA' : HasDerivAt A (F t * A t) t := by
    apply (hD.const_add (1 : Mat3)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with x hx
    exact hEq x ⟨hx.1.le,hx.2.le⟩
  have hUr : HasDerivAt U (F t * U t) t := by
    exact (hA'.mul_const (B 0)).congr_deriv (Matrix.mul_assoc _ _ _)
  intro i j
  let e : Mat3 →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt t hUr

end LowRankFiltering
