import Isoholonomic.Frames.ExactMinimum.AdaptFixedDirection
import Isoholonomic.Frames.ExactMinimum.MatrixAdjoint
import Isoholonomic.Frames.ExactMinimum.MatrixControlMinimizer
import Isoholonomic.Frames.ExactMinimum.MatrixFlowFromDerivative

/-! Transfer an abnormal admissible control to one fewer top coordinate. -/

namespace Isoholonomic.AbnormalControlCompression

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius unitInterval
open Isoholonomic.ControlModel Isoholonomic.MatrixControlFlow
open Isoholonomic.MatrixControlMinimizer Isoholonomic.MatrixFlowFromDerivative
open Isoholonomic.VolterraControlPath IsoholonomicDirectMinimizer
open Isoholonomic.AbnormalReduction Isoholonomic.DeleteFixedDirection
open Isoholonomic.AdaptFixedDirection Isoholonomic.ExactLength

private theorem norm_compLp_eq_of_ae {T E F : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (u : Lp E 2 μ) (h : ∀ᵐ t ∂μ, ‖L (u t)‖ ^ 2 = ‖u t‖ ^ 2) :
    ‖L.compLp u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hn : ∀ᵐ t ∂μ, ‖(L.compLp u) t‖ = ‖u t‖ := by
    filter_upwards [h, L.coeFn_compLp u] with t ht hcoe
    rw [hcoe]
    nlinarith only [ht, norm_nonneg (L (u t)), norm_nonneg (u t)]
  have hn' : ‖L.compLp u‖ = ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae hn]
  rw [hn']

variable {κ κ' ν : Type*} [Fintype κ] [Fintype κ'] [Fintype ν]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq ν]

set_option maxHeartbeats 1200000 in
-- Scope the existing control-compression elaboration budget to its sole theorem.
/-- A nonzero abnormal top annihilator permits deletion of one top coordinate
while keeping the normal dimension, the nonunit phases, and the control energy. -/
theorem exists_compressed_control
    (hcard : Fintype.card κ = 1 + Fintype.card κ')
    (Γ : Matrix κ κ ℂ) (u : Control κ ν)
    (hu : matrixEndpoint 1 u ∈ gateEndpoint Γ)
    (A : Matrix κ κ ℂ) (hA : Aᴴ = -A) (hA0 : A ≠ 0)
    (hAB : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 →
      A * couplingMatrix (unitIntervalToRestrictedL2 u t) = 0) :
    ∃ (Γ' : Matrix κ' κ' ℂ) (u' : Control κ' ν),
      Γ' ∈ unitary (Matrix κ' κ' ℂ) ∧ matrixEndpoint 1 u' ∈ gateEndpoint Γ' ∧
        nonunitPhases Γ' = nonunitPhases Γ ∧ ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
  let Q := Isoholonomic.MatrixAdjoint.path u
  let x : ℝ → Coupling κ ν := fun t => unitIntervalToRestrictedL2 u t
  have hQ0 : Q 0 = 1 := extendedSolution_initial _ _
  have hQ1 : Q 1 = matrixEndpoint 1 u := extendedSolution_terminal _ _
  have hU (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : (Q t)ᴴ * Q t = 1 :=
    (Unitary.mem_iff.mp (Isoholonomic.MatrixAdjoint.path_unitary u t ht)).1
  have hAC : AbsolutelyContinuousOnInterval Q 0 1 := (solution_ac_ae (ambientControl u) 1).1
  have hD : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 → HasDerivAt Q (Q t * body (x t)) t := by
    filter_upwards [(solution_ac_ae (ambientControl u) 1).2,
      unitIntervalCoupling_ae (bodyCLM (κ := κ) (ν := ν)) u] with t hd hrep ht
    have hmem : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hbody : ambientControl u t = body (x t) := hrep.trans (indicator_of_mem hmem _)
    rw [← hbody]
    exact hd ht
  obtain ⟨w, hw, hfixed, hrow⟩ := exists_nonzero_fixed_top A hA hA0 hQ0 hAC hD hAB
  obtain ⟨U, c, _, hUL, hUR, hcol⟩ := exists_adapted_top_basis_of_card w hw hcard
  let Q₁ (t : ℝ) := changeCLM (ν := ν) U (Q t)
  let y (t : ℝ) := changeControl U (x t)
  let Γ₁ := Uᴴ * Γ * U
  let D := (Q 1).toBlocks₂₂
  have hGate : Q 1 = Matrix.fromBlocks Γ 0 0 D := by
    have hgate : Q 1 ∈ gateEndpoint Γ := hQ1.symm ▸ hu
    have hqu := Isoholonomic.MatrixAdjoint.path_unitary u 1 right_mem_uIcc
    have hz := upper_mixed_eq_zero_of_gateEndpoint hqu hgate
    obtain ⟨h11, h21⟩ := hgate
    exact (fromBlocks_toBlocks (Q 1)).symm.trans (by rw [h11, hz, h21])
  have hΓ : Γᴴ * Γ = 1 := by
    have h := hU 1 right_mem_uIcc
    rw [hGate, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ←
      Matrix.fromBlocks_one] at h
    simpa using (Matrix.fromBlocks_inj.mp h).1
  have hΓ₁ : Γ₁ᴴ * Γ₁ = 1 := by
    change (Uᴴ * Γ * U)ᴴ * (Uᴴ * Γ * U) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Uᴴ * Γᴴ * (U * Uᴴ) * Γ * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Γᴴ * Γ) * U := by simp [hUR, Matrix.mul_assoc]
      _ = 1 := by simp [hΓ, hUL]
  have hΓfix : Γ₁ *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1 :=
    change_gate_fixes_first U hUL w c hcol Γ (gate_fixes_of_endpoint hGate hfixed)
  have hQ₁U (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : (Q₁ t)ᴴ * Q₁ t = 1 :=
    change_unitary U hUL hUR (Q t) (hU t ht)
  have hQ₁fix (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      Q₁ t *ᵥ Pi.single (Sum.inl (Sum.inl ())) 1 =
        Pi.single (Sum.inl (Sum.inl ())) 1 :=
    change_fixes_first U hUL w c hcol (Q t) (hfixed t ht)
  have hyrow : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 →
      ∀ j : ν, couplingMatrix (y t) (Sum.inl ()) j = 0 := by
    filter_upwards [hrow] with t h ht j
    exact change_control_zero_row U w c hcol (x t) (h ht) j
  let Γ' := Γ₁.toBlocks₂₂
  let Q' (t : ℝ) := compress (Q₁ t)
  let x' (t : ℝ) := compressControl (y t)
  let L : Coupling κ ν →L[ℝ] Coupling κ' ν :=
    compressControlCLM.comp (changeControlCLM U)
  let u' : Control κ' ν := L.compLp u
  have hL (z : Coupling κ ν) : L z = compressControl (changeControl U z) := rfl
  have hrep' : (fun t : I => u' t) =ᵐ[(volume : Measure I)] fun t : I => x' (t : ℝ) := by
    filter_upwards [L.coeFn_compLp u, unitIntervalToRestrictedL2_ae u] with t hcomp hx
    exact hcomp.trans (congrArg L hx.symm)
  have hQ'0 : Q' 0 = 1 := by
    change compress (changeCLM U (Q 0)) = 1
    rw [hQ0, change_one U hUL, compress_one]
  have hQ'ac : AbsolutelyContinuousOnInterval Q' 0 1 :=
    compress_path_ac Q₁ (change_path_ac U Q hAC)
  have hQ'd : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 →
      HasDerivAt Q' (Q' t * body (x' t)) t :=
    compress_path_deriv hQ₁U hQ₁fix hyrow (change_path_deriv U hUR hD)
  have hEnd' : Q' 1 = matrixEndpoint 1 u' := endpoint_eq_of_ae_deriv u' hQ'0 hQ'ac hQ'd hrep'
  have hEndBlock : Q' 1 = Matrix.fromBlocks Γ' 0 0 D := by
    change compress (changeCLM U (Q 1)) = _
    rw [hGate, change_endpoint, compress_endpoint]
  have hΓ' : Γ' ∈ unitary (Matrix κ' κ' ℂ) := by
    have h := compress_unitary (Q₁ 1) (hQ₁U 1 right_mem_uIcc) (hQ₁fix 1 right_mem_uIcc)
    change (Q' 1)ᴴ * Q' 1 = 1 at h
    rw [hEndBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] at h
    have hg : Γ'ᴴ * Γ' = 1 := by simpa using (Matrix.fromBlocks_inj.mp h).1
    exact Unitary.mem_iff.mpr ⟨hg, mul_eq_one_comm.mp hg⟩
  refine ⟨Γ', u', hΓ', ?_, ?_, ?_⟩
  · rw [← hEnd', hEndBlock]
    exact ⟨rfl, rfl⟩
  · rw [← nonunitPhases_compress_gate Γ₁ hΓ₁ hΓfix]
    have hc : Fintype.card (Unit ⊕ κ') = Fintype.card κ := by simpa using hcard.symm
    unfold nonunitPhases
    rw [charpoly_changeGate U hUR hc Γ]
  · have hyrowI : ∀ᵐ t : I ∂(volume : Measure I),
        ∀ j : ν, couplingMatrix (y (t : ℝ)) (Sum.inl ()) j = 0 := by
      rw [uIcc_of_le zero_le_one] at hyrow
      have hh := (ae_restrict_iff' measurableSet_Icc).mpr hyrow
      rw [← unitInterval.measurePreserving_coe.map_eq] at hh
      exact unitInterval.measurableEmbedding_coe.ae_map_iff.mp hh
    apply norm_compLp_eq_of_ae L u
    filter_upwards [hyrowI, unitIntervalToRestrictedL2_ae u] with t hrowt hxt
    change x (t : ℝ) = u t at hxt
    rw [← hxt, hL, compressControl_norm_sq (y (t : ℝ)) hrowt, changeControl_norm_sq U hUR]

end Isoholonomic.AbnormalControlCompression

#print axioms Isoholonomic.AbnormalControlCompression.exists_compressed_control
