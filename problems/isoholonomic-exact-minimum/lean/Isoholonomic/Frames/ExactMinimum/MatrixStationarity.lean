import Isoholonomic.Frames.ExactMinimum.MatrixControlFlow
import Isoholonomic.Frames.ExactMinimum.ControlStationarity
import Isoholonomic.Frames.ExactMinimum.TerminalPairing

/-! Concrete stationarity of a least-energy horizontal matrix control. -/

namespace Isoholonomic.MatrixStationarity

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ENNReal Topology unitInterval RealInnerProductSpace
open Isoholonomic.MatrixControlFlow Isoholonomic.ControlModel
open Isoholonomic.TerminalCoordinates Isoholonomic.TerminalTangent Isoholonomic.TerminalPairing
open Isoholonomic.VolterraSolution Isoholonomic.VolterraControlPath IsoholonomicDirectMinimizer

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

local notation "M" => MatrixControlFlow.Ambient κ ν
noncomputable local instance : ContinuousENorm M := SeminormedAddGroup.toContinuousENorm

set_option maxHeartbeats 1000000 in
-- Scope the existing matrix-control elaboration budget to this declaration.
/-- The trajectory in the coordinates translated by its endpoint. -/
noncomputable def translatedPath (Q₀ : M) (u : Control κ ν) : C(I, M) where
  toFun t := (matrixEndpoint Q₀ u)ᴴ * solution (ambientControl u) Q₀ t
  continuous_toFun := continuous_const.mul (solution (ambientControl u) Q₀).continuous

set_option maxHeartbeats 1000000 in
-- Scope the existing matrix-control elaboration budget to this declaration.
theorem terminalDerivative_eq_coordinate_integral (Q₀ : M) (u h : Control κ ν)
    (h₀ : Q₀ ∈ unitary M) :
    terminalDerivative Q₀ (matrixEndpoint Q₀ u) u h =
      coordinate (∫ t : I,
        translatedPath Q₀ u t * body (h t) * (translatedPath Q₀ u t)ᴴ) := by
  let Q := matrixEndpoint Q₀ u
  let V := extendedSolution (ambientControl u) Q₀
  let H := fun t : ℝ => V t * ambientControl h t * (V t)ᴴ
  let L : M →L[ℝ] M :=
    ((ContinuousLinearMap.mul ℝ M).flip Q).comp (ContinuousLinearMap.mul ℝ M Qᴴ)
  have hu : Qᴴ * Q = 1 := (Unitary.mem_iff.mp (matrixEndpoint_unitary Q₀ h₀ u)).1
  have hD := endpointDerivative_mul_star (ambientControl u) (ambientControl h) Q₀
    (ambientControl_skew u)
  change endpointDerivative (ambientControl u) Q₀ (ambientControl h) * Qᴴ =
    ∫ t in 0..1, H t at hD
  have hD' : Qᴴ * endpointDerivative (ambientControl u) Q₀ (ambientControl h) =
      L (∫ t in 0..1, H t) := by
    change _ = Qᴴ * (∫ t in 0..1, H t) * Q
    rw [← hD, mul_assoc Qᴴ, mul_assoc _ Qᴴ Q, hu, mul_one]
  have hInt : Integrable H := integrable_transport (ambientControl u) (ambientControl h) Q₀
  change coordinate (Qᴴ * endpointDerivative (ambientControl u) Q₀ (ambientControl h)) = _
  have hL : L (∫ t in (0 : ℝ)..1, H t) = ∫ t in (0 : ℝ)..1, L (H t) :=
    (L.intervalIntegral_comp_comm (hInt.intervalIntegrable (a := 0) (b := 1))).symm
  rw [hD', hL, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards [unitIntervalCoupling_ae_on_interval (bodyCLM (κ := κ) (ν := ν)) h]
    with t ht
  change Qᴴ * (V t * ambientControl h t * (V t)ᴴ) * Q =
    (Qᴴ * solution (ambientControl u) Q₀ t) * body (h t) *
      (Qᴴ * solution (ambientControl u) Q₀ t)ᴴ
  rw [show ambientControl h t = body (h t) from ht,
    show V t = solution (ambientControl u) Q₀ t from extendedSolution_eq _ _ _,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [mul_assoc]

set_option maxHeartbeats 1000000 in
-- Scope the existing matrix-control elaboration budget to this declaration.
theorem integrable_translated_variation (Q₀ : M) (u h : Control κ ν) :
    Integrable (fun t : I =>
      translatedPath Q₀ u t * body (h t) * (translatedPath Q₀ u t)ᴴ) := by
  let Q := matrixEndpoint Q₀ u
  let V := extendedSolution (ambientControl u) Q₀
  let H := fun t : ℝ => V t * ambientControl h t * (V t)ᴴ
  let L : M →L[ℝ] M :=
    ((ContinuousLinearMap.mul ℝ M).flip Q).comp (ContinuousLinearMap.mul ℝ M Qᴴ)
  have hInt : Integrable H := integrable_transport (ambientControl u) (ambientControl h) Q₀
  have h' : Integrable (fun t : I => L (H t)) :=
    (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).mpr
      (L.integrable_comp hInt).integrableOn
  apply h'.congr
  filter_upwards [unitIntervalCoupling_ae_on_interval (bodyCLM (κ := κ) (ν := ν)) h]
    with t ht
  change Qᴴ * (V t * ambientControl h t * (V t)ᴴ) * Q =
    (Qᴴ * solution (ambientControl u) Q₀ t) * body (h t) *
      (Qᴴ * solution (ambientControl u) Q₀ t)ᴴ
  rw [show ambientControl h t = body (h t) from ht,
    show V t = solution (ambientControl u) Q₀ t from extendedSolution_eq _ _ _,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [mul_assoc]

set_option maxHeartbeats 1000000 in
-- Scope the existing matrix-control elaboration budget to this declaration.
theorem normal_or_abnormal_of_local_min (Q₀ : M) (u : Control κ ν)
    (h₀ : Q₀ ∈ unitary M)
    (hmin : IsLocalMinOn (fun h : Control κ ν => ‖h‖ ^ 2)
      {h | terminalMap Q₀ (matrixEndpoint Q₀ u) h = terminalMap Q₀ (matrixEndpoint Q₀ u) u} u) :
    (∃ z, ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath Q₀ u) z)) ∨
      (∃ z, z ≠ 0 ∧ ⇑(tangentCovectorKernel (translatedPath Q₀ u) z) =ᵐ[volume] fun _ => 0) := by
  apply Isoholonomic.ControlStationarity.ae_normal_or_abnormal _
    (hasStrictFDerivAt_terminalMap _ _ _) hmin
  intro z h
  rw [terminalDerivative_eq_coordinate_integral Q₀ u h h₀]
  exact inner_coordinate_integral_eq_kernel _ z h (integrable_translated_variation Q₀ u h)

set_option maxHeartbeats 1000000 in
-- Scope the existing matrix-control elaboration budget to this declaration.
/-- Fixing the first columns locally is equivalent to the Hilbert-space constraint. -/
theorem local_min_of_first_columns (Q₀ : M) (u : Control κ ν) (Γ : Matrix κ κ ℂ)
    (h₀ : Q₀ ∈ unitary M)
    (hcols : (matrixEndpoint Q₀ u).toBlocks₁₁ = Γ ∧ (matrixEndpoint Q₀ u).toBlocks₂₁ = 0)
    (hmin : ∀ v : Control κ ν, (matrixEndpoint Q₀ v).toBlocks₁₁ = Γ →
      (matrixEndpoint Q₀ v).toBlocks₂₁ = 0 → ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) :
    IsLocalMinOn (fun h : Control κ ν => ‖h‖ ^ 2)
      {h | terminalMap Q₀ (matrixEndpoint Q₀ u) h = terminalMap Q₀ (matrixEndpoint Q₀ u) u} u := by
  let R := matrixEndpoint Q₀ u
  let E := fun v => matrixEndpoint Q₀ v
  let F := fun v => Rᴴ * E v
  have hR := Unitary.mem_iff.mp (matrixEndpoint_unitary Q₀ h₀ u)
  have hF : F u = 1 := hR.1
  have hFc : ContinuousAt F u :=
    (continuousAt_const.mul (((hasStrictFDerivAt_endpoint (ambientControl u) Q₀).comp
      u ambientControl.hasStrictFDerivAt).continuousAt))
  have hev : ∀ᶠ v in 𝓝 u, IsUnit ((F v).toBlocks₁₁ + 1) :=
    hFc (hF ▸ (top_add_one_unit_near_identity (κ := κ) (ν := ν)))
  have hI : (1 : M) = Matrix.fromBlocks (1 : Matrix κ κ ℂ) 0 0 (1 : Matrix ν ν ℂ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hc : coordinate (1 : M) = 0 := by
    rw [coordinate_eq_zero_iff, hI]
    simp only [terminalRaw, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁,
      Matrix.conjTranspose_one, sub_self, smul_zero, Matrix.conjTranspose_zero, neg_zero,
      Matrix.fromBlocks_zero]
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hterm
  change coordinate (F v) = coordinate (F u) at hterm
  rw [hF, hc, coordinate_eq_zero_iff] at hterm
  have hFv : F v ∈ unitary M :=
    (unitary M).mul_mem (Unitary.star_mem (matrixEndpoint_unitary Q₀ h₀ u))
      (matrixEndpoint_unitary Q₀ h₀ v)
  obtain ⟨htop, hbot⟩ := blocks_eq_endpoint_of_terminalRaw_eq_zero
    (Unitary.mem_iff.mp hFv).1 hv hterm
  have hEq : E v = R * F v := by
    change E v = R * (Rᴴ * E v)
    rw [← mul_assoc, show R * Rᴴ = 1 from hR.2, one_mul]
  apply hmin v
  · change (E v).toBlocks₁₁ = Γ
    rw [hEq, ← Matrix.fromBlocks_toBlocks R, ← Matrix.fromBlocks_toBlocks (F v),
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, htop, hbot,
      Matrix.mul_one, Matrix.mul_zero, add_zero]
    exact hcols.1
  · change (E v).toBlocks₂₁ = 0
    rw [hEq, ← Matrix.fromBlocks_toBlocks R, ← Matrix.fromBlocks_toBlocks (F v),
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁, htop, hbot,
      Matrix.mul_one, Matrix.mul_zero, add_zero]
    exact hcols.2

end Isoholonomic.MatrixStationarity

#print axioms Isoholonomic.MatrixStationarity.normal_or_abnormal_of_local_min

