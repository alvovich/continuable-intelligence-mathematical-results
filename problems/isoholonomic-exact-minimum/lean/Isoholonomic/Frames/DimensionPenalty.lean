import Isoholonomic.Frames.BinaryDimensionGram
import Isoholonomic.Frames.CircleCorrelation
import Isoholonomic.Frames.ClosedFrameEnergy

/-! # Energy forced by insufficient external dimension for actual closed frames -/

namespace Isoholonomic.Frames.DimensionPenalty

open Matrix MatrixTracePairing CircleFrames BinaryDimensionGram
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

/-- The sharper inverse of the quantitative Gram-error estimate, without a unit upper bound. -/
theorem sharp_scalar_penalty {sigma eta : ℝ} (hs : 0 ≤ sigma) (he : 0 ≤ eta)
    (hb : sigma ≤ Real.sqrt (2 * eta) + 3 * eta / 2) :
    ((Real.sqrt (2 + 6 * sigma) - Real.sqrt 2) / 3) ^ 2 ≤ eta := by
  have hs2 := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have het := Real.sq_sqrt he
  have hst := Real.sq_sqrt (show 0 ≤ 2 + 6 * sigma by linarith)
  rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)] at hb
  have hdiff : 0 ≤ Real.sqrt (2 + 6 * sigma) - Real.sqrt 2 :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hle : Real.sqrt (2 + 6 * sigma) ≤ Real.sqrt 2 + 3 * Real.sqrt eta := by
    nlinarith [Real.sqrt_nonneg (2 + 6 * sigma), Real.sqrt_nonneg 2,
      Real.sqrt_nonneg eta]
  have ht : 0 ≤ (Real.sqrt (2 + 6 * sigma) - Real.sqrt 2) / 3 := by positivity
  have hh : (Real.sqrt (2 + 6 * sigma) - Real.sqrt 2) / 3 ≤ Real.sqrt eta := by linarith
  nlinarith

/-- On the unit spectral interval, the dimension penalty has the simpler universal constant. -/
theorem scalar_penalty {sigma eta : ℝ} (hs : 0 ≤ sigma) (hs1 : sigma ≤ 1)
    (he : 0 ≤ eta) (hb : sigma ≤ Real.sqrt (2 * eta) + 3 * eta / 2) :
    sigma ^ 2 / 9 ≤ eta := by
  by_cases he1 : eta ≤ 1
  · have heq := Real.sq_sqrt he
    have h2 := Real.sq_sqrt (show 0 ≤ 2 * eta by positivity)
    have he_sqrt : eta ≤ Real.sqrt eta := by
      nlinarith [Real.sqrt_nonneg eta]
    have hroot : Real.sqrt (2 * eta) ≤ 3 * Real.sqrt eta / 2 := by
      nlinarith [Real.sqrt_nonneg eta, Real.sqrt_nonneg (2 * eta)]
    have hbound : sigma ≤ 3 * Real.sqrt eta := by linarith
    nlinarith [Real.sqrt_nonneg eta]
  · have hsig : sigma ^ 2 ≤ 1 := by nlinarith
    linarith

variable {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N] [DecidableEq Q]

/-- All genuine frame identities needed for the quantitative rank obstruction.
A continuous curve and derivative suffice for the estimate. -/
theorem frame_excess_estimate (P : Matrix Q Q ℂ) (hP : P.IsHermitian)
    (X G : Curve N Q) (hd : IsDerivative X G)
    (hn : ∀ s, (value X s).conjTranspose * value X s = 1)
    (hc : ∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P) :
    let eta := tr (gramIntegral (normalizedDerivative G) (normalizedDerivative G) - P)
    0 ≤ eta ∧
      MatrixRankShortage.excludedEigenvalue (target P) (target_hermitian P hP)
        (Fintype.card N) ≤ Real.sqrt (2 * eta) + 3 * eta / 2 ∧
      tr (FrameEnergy.energy X G) =
        (4 * Real.pi ^ 2) * (tr (P - P * P) + eta) := by
  dsimp only
  have hconn := FrameEnergy.normalized_connection X G P hc
  have h0 := hasSum_gram X X
  rw [gramIntegral_eq_of_pointwise X X 1 hn] at h0
  have h1 := hasSum_first_moment X G hd
  rw [gramIntegral_eq_of_pointwise X (normalizedDerivative G) P hconn] at h1
  have hcost := FrequencyGramBounds.hasSum_cost (coefficient X) P _ h1
    (hasSum_second_moment X G hd)
  have he0 : 0 ≤ tr (gramIntegral (normalizedDerivative G) (normalizedDerivative G) - P) :=
    HasSum.nonneg (fun n => mul_nonneg
      (by exact_mod_cast LatticeCost.cost_nonneg n)
      (RCLike.nonneg_iff.mp
        (Matrix.posSemidef_conjTranspose_mul_self (coefficient X n)).trace_nonneg).1) hcost
  refine ⟨he0, excluded_le_excess (coefficient X) P hP h0 h1 hcost
    (CircleCorrelation.hasSum_neighbor X hn), ?_⟩
  rw [FrameEnergy.physical_energy_eq X G P hP hconn, map_smul, smul_eq_mul]
  congr 1
  simp only [normalizedEnergy, map_sub]
  ring

/-- Quantitative energy bound for dimension shortage, with a sharper inverse estimate.
The proof uses the physical normal-motion integral and the actual periodic Fourier coefficients. -/
theorem dimension_shortage_energy (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) (X G : Curve N Q)
    (hX : ClosedFrameEnergy.SmoothFrame P X G) :
    let sigma := MatrixRankShortage.excludedEigenvalue (target P)
      (target_hermitian P hP.isHermitian) (Fintype.card N)
    (4 * Real.pi ^ 2) * (tr (P - P * P) + sigma ^ 2 / 9) ≤
      tr (FrameEnergy.energy X G) ∧
    (4 * Real.pi ^ 2) * (tr (P - P * P) +
      ((Real.sqrt (2 + 6 * sigma) - Real.sqrt 2) / 3) ^ 2) ≤
        tr (FrameEnergy.energy X G) := by
  dsimp only
  obtain ⟨he0, hb, heq⟩ := frame_excess_estimate P hP.isHermitian X G
    hX.2.1 hX.2.2.1 hX.2.2.2
  obtain ⟨hs0, hs1⟩ := excluded_bounds P hP hI (Fintype.card N)
  rw [heq]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (scalar_penalty hs0 hs1 he0 hb)) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (sharp_scalar_penalty hs0 he0 hb)) (by positivity)

end

end Isoholonomic.Frames.DimensionPenalty
