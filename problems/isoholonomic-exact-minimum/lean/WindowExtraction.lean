import FourModeWitness
import Weighted
import Isoholonomic.Frames.DimensionPenalty

/-! # The four-mode matrix equations for actual periodic frames -/

namespace IsoholonomicVerification.FourMode

open Isoholonomic.Frames
open Matrix CircleFrames MatrixTracePairing
open scoped BigOperators

private def window : Finset ℤ := {-1, 0, 1, 2}

private theorem sum_window {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    (∑ j ∈ window, f j) = f (-1) + f 0 + f 1 + f 2 := by
  unfold window
  norm_num [Finset.sum_insert, add_assoc]

private theorem sum_window_of_hasSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [T2Space M] {f : ℤ → M} {s : M} (hs : HasSum f s)
    (hzero : ∀ j ∉ window, f j = 0) :
    f (-1) + f 0 + f 1 + f 2 = s := by
  rw [← sum_window]
  exact (hasSum_sum_of_ne_finset_zero hzero).unique hs

/-- Finite harmonic conditions follow from the pointwise frame equations and Fourier support. -/
theorem conditions_of_frame (X G : Curve (Fin 3) (Fin 2))
    (hX : ClosedFrameEnergy.SmoothFrame ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) X G)
    (hsupp : ∀ j ∉ ({-1, 0, 1, 2} : Finset ℤ), coefficient X j = 0) :
    Conditions (coefficient X (-1)) (coefficient X 0) (coefficient X 1) (coefficient X 2) := by
  have hconn := FrameEnergy.normalized_connection X G _ hX.2.2.2
  have hcoeff (j : ℤ) (hj : 2 < j) : coefficient X j = 0 :=
    hsupp j (by simp; omega)
  have hgram := hasSum_gram X X
  rw [gramIntegral_eq_of_pointwise X X 1 hX.2.2.1] at hgram
  have hmoment := hasSum_first_moment X G hX.2.1
  rw [gramIntegral_eq_of_pointwise X (normalizedDerivative G) _ hconn] at hmoment
  have hshift (k : ℤ) (hk : k ≠ 0) :=
    sum_window_of_hasSum (CircleCorrelation.hasSum_shifted X hX.2.2.1 k hk)
      (fun j hj => by simp [hsupp j hj])
  have hweighted (k : ℤ) (hk : k ≠ 0) :=
    sum_window_of_hasSum (CircleCorrelation.hasSum_connection_shifted X G _
      hX.2.1 hconn k hk) (fun j hj => by simp [hsupp j hj])
  refine ⟨sum_window_of_hasSum hgram (fun j hj => by simp [hsupp j hj]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Int.cast_smul_eq_zsmul, neg_one_zsmul, zero_zsmul, one_zsmul, add_zero]
      using sum_window_of_hasSum hmoment (fun j hj => by simp [hsupp j hj])
  · have h := hshift 1 (by decide)
    norm_num [hcoeff 3 (by decide)] at h
    exact h
  · have h := hshift 2 (by decide)
    norm_num [hcoeff 3 (by decide), hcoeff 4 (by decide)] at h
    exact h
  · have h := hshift 3 (by decide)
    norm_num [hcoeff 3 (by decide), hcoeff 4 (by decide), hcoeff 5 (by decide)] at h
    exact h
  · have h := hweighted 1 (by decide)
    norm_num [Matrix.mul_smul, hcoeff 3 (by decide)] at h
    simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using h
  · have h := hweighted 2 (by decide)
    norm_num [Matrix.mul_smul, hcoeff 3 (by decide), hcoeff 4 (by decide)] at h
    simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using h

/-- The actual normal-motion energy equals the baseline and the two endpoint costs. -/
theorem frame_energy_of_window (X G : Curve (Fin 3) (Fin 2))
    (hX : ClosedFrameEnergy.SmoothFrame ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) X G)
    (hsupp : ∀ j ∉ ({-1, 0, 1, 2} : Finset ℤ), coefficient X j = 0) :
    tr (FrameEnergy.energy X G) = (4 * Real.pi ^ 2) *
      (1 / 2 + 2 * tr ((coefficient X (-1))ᴴ * coefficient X (-1) +
        (coefficient X 2)ᴴ * coefficient X 2)) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
  have hP : P.IsHermitian := by
    change Pᴴ = P
    simp [P]
  have hconn := FrameEnergy.normalized_connection X G P hX.2.2.2
  have hmoment := hasSum_first_moment X G hX.2.1
  rw [gramIntegral_eq_of_pointwise X (normalizedDerivative G) P hconn] at hmoment
  have hcost := FrequencyGramBounds.hasSum_cost (coefficient X) P _ hmoment
    (hasSum_second_moment X G hX.2.1)
  have hsum := sum_window_of_hasSum hcost (fun j hj => by simp [hsupp j hj])
  have hbase : tr (P - P * P) = 1 / 2 := by
    rw [show P - P * P = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [P, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]]
    norm_num
  have he := (DimensionPenalty.frame_excess_estimate P hP X G hX.2.1 hX.2.2.1 hX.2.2.2).2.2
  rw [he, hbase, ← hsum]
  simp only [LatticeCost.cost, map_add]
  norm_num
  ring

end IsoholonomicVerification.FourMode
