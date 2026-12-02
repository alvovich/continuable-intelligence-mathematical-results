import Isoholonomic.Frames.ExactMinimum.ExactLengthFromEnergy
import Isoholonomic.Frames.ExactMinimum.MatrixAdjoint
import Isoholonomic.Frames.ExactMinimum.NormalTrajectoryLower
import Isoholonomic.Frames.ExactMinimum.AbnormalControlCompression

/-! The minimum-energy endpoint control satisfies the canonical lower bound. -/

namespace Isoholonomic.ExactLength

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ENNReal unitInterval
open Isoholonomic.ControlModel Isoholonomic.MatrixControlFlow
open Isoholonomic.MatrixControlMinimizer Isoholonomic.MatrixStationarity
open Isoholonomic.MatrixAdjoint Isoholonomic.TerminalTangent Isoholonomic.TerminalPairing

universe u v

variable {κ : Type u} {ν : Type v} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem endpoint_block_form (Γ : Matrix κ κ ℂ) (u : Control κ ν)
    (hu : matrixEndpoint 1 u ∈ gateEndpoint Γ) :
    matrixEndpoint 1 u = Matrix.fromBlocks Γ 0 0 (matrixEndpoint 1 u).toBlocks₂₂ := by
  have hM := matrixEndpoint_unitary 1 (one_mem _) u
  have hB := upper_mixed_eq_zero_of_gateEndpoint hM hu
  rw [← hu.1, ← hu.2, ← hB, Matrix.fromBlocks_toBlocks]

private theorem candidateSq_le_of_normal_min (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (hd : 0 < Fintype.card ν)
    (u : Control κ ν) (hu : matrixEndpoint 1 u ∈ gateEndpoint Γ)
    (z : space (κ := κ) (ν := ν))
    (hz : ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath 1 u) z)) :
    candidateSq (Fintype.card ν) (nonunitPhases Γ) ≤ ‖u‖ ^ 2 := by
  obtain ⟨K, x, hK, he, hrep⟩ := normal_trajectory_of_kernel u z hz
  let D := (matrixEndpoint 1 u).toBlocks₂₂
  have hb : matrixEndpoint 1 u = Matrix.fromBlocks Γ 0 0 D := endpoint_block_form Γ u hu
  have hM : Matrix.fromBlocks Γ 0 0 D ∈ unitary (Ambient κ ν) :=
    hb ▸ matrixEndpoint_unitary 1 (one_mem _) u
  exact NormalTrajectoryLower.candidateSq_le_normal_control_energy K Γ x D u hK hΓ hd
    (he.symm.trans hb) hM hrep

omit [DecidableEq ν] in
private theorem candidateSq_le_of_card_zero (Γ : Matrix κ κ ℂ)
    (hκ : Fintype.card κ = 0) (u : Control κ ν) :
    candidateSq (Fintype.card ν) (nonunitPhases Γ) ≤ ‖u‖ ^ 2 := by
  have hpoly : Γ.charpoly = 1 := by
    unfold Matrix.charpoly
    exact Matrix.det_eq_one_of_card_eq_zero hκ
  have hphase : nonunitPhases Γ = [] := by simp [nonunitPhases, hpoly]
  rw [hphase]
  have hzero : candidateSq (Fintype.card ν) [] = 0 := by
    unfold candidateSq
    dsimp only [List.length_nil]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero]
  rw [hzero]
  exact sq_nonneg _

/-- The canonical phase formula bounds every concrete control with the prescribed gate. -/
theorem canonicalEnergyLower : CanonicalEnergyLower κ ν := by
  let P (n : ℕ) : Prop :=
    ∀ (τ : Type u) [Fintype τ] [DecidableEq τ],
      Fintype.card τ = n → CanonicalEnergyLower τ ν
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro τ instF instD hn Γ hΓ hν w hw
      obtain ⟨u, hu, hmin⟩ := exists_matrix_endpoint_energy_minimizer Γ ⟨w, hw⟩
      apply le_trans ?_ (hmin w hw)
      by_cases hzero : n = 0
      · exact candidateSq_le_of_card_zero Γ (hn.trans hzero) u
      have hd : 0 < Fintype.card ν := Fintype.card_pos_iff.mpr hν
      have hl := local_min_of_first_columns (1 : Ambient τ ν) u Γ (one_mem _) hu
        (fun v htop hbot => hmin v ⟨htop, hbot⟩)
      rcases normal_or_abnormal_of_local_min 1 u (one_mem _) hl with
        ⟨z, hz⟩ | ⟨z, hznz, hz⟩
      · exact candidateSq_le_of_normal_min Γ hΓ hd u hu z hz
      · obtain ⟨A, hA, hAnz, hAB⟩ := abnormal_annihilator_of_kernel u z hznz hz
        let τ' := ULift.{u} (Fin (n - 1))
        have hτ' : Fintype.card τ' = n - 1 := by
          simp [τ']
        have hcard : Fintype.card τ = 1 + Fintype.card τ' := by
          rw [hn, hτ']
          omega
        obtain ⟨Γ', u', hΓ', hu', hphases, henergy⟩ :=
          AbnormalControlCompression.exists_compressed_control (κ' := τ')
            hcard Γ u hu A hA hAnz hAB
        have hlow := ih (n - 1) (by omega) τ' hτ' Γ' hΓ' hν u' hu'
        rwa [hphases, henergy] at hlow
  exact hP (Fintype.card κ) κ rfl

/-- The formula is attained and bounds all supplied horizontal loops in positive codimension. -/
theorem exactMinimumStatement {ι : Type*} [Fintype ι] :
    ExactMinimumStatement (κ := κ) (ι := ι) :=
  exactMinimumStatement_of_energy canonicalEnergyLower

end Isoholonomic.ExactLength

#print axioms Isoholonomic.ExactLength.canonicalEnergyLower
#print axioms Isoholonomic.ExactLength.exactMinimumStatement

