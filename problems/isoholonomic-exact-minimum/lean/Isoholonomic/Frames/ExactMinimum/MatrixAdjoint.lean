import Isoholonomic.Frames.ExactMinimum.MatrixStationarity
import Isoholonomic.Frames.ExactMinimum.AdjointControl
import Isoholonomic.Frames.ExactMinimum.NormalRegularity

/-! From endpoint stationarity to the explicit normal and abnormal equations. -/

namespace Isoholonomic.MatrixAdjoint

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ENNReal Topology unitInterval
open Isoholonomic.MatrixControlFlow Isoholonomic.MatrixStationarity Isoholonomic.ControlModel
open Isoholonomic.TerminalCoordinates Isoholonomic.TerminalTangent Isoholonomic.TerminalPairing
open Isoholonomic.VolterraSolution Isoholonomic.VolterraControlPath IsoholonomicDirectMinimizer
open Isoholonomic.ControlPath Isoholonomic.AdjointControl

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

local notation "M" => MatrixControlFlow.Ambient κ ν

noncomputable def path (u : Control κ ν) : ℝ → M :=
  extendedSolution (ambientControl u) 1

noncomputable def covector (u : Control κ ν) (z : space (κ := κ) (ν := ν)) : ℝ → M :=
  let R := matrixEndpoint 1 u
  let Z := (2 : ℝ) • couplingMatrix (z : AmbientCoordinates κ ν)
  fun t => (path u t)ᴴ * (R * Z * Rᴴ) * path u t

theorem path_unitary (u : Control κ ν) (t : ℝ) (ht : t ∈ uIcc 0 1) :
    path u t ∈ unitary M := by
  have h := solution_right_unitary (ambientControl u) (1 : M) (ambientControl_skew u)
    (by simp) t ht
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩

theorem covector_skew (u : Control κ ν) (z : space (κ := κ) (ν := ν)) (t : ℝ) :
    (covector u z t)ᴴ = -covector u z t := by
  have hz : (couplingMatrix (z : AmbientCoordinates κ ν))ᴴ =
      -couplingMatrix (z : AmbientCoordinates κ ν) := z.property.1
  simp [covector, Matrix.conjTranspose_mul, hz, mul_assoc]

theorem covector_terminal (u : Control κ ν) (z : space (κ := κ) (ν := ν)) :
    covector u z 1 = (2 : ℝ) • couplingMatrix (z : AmbientCoordinates κ ν) := by
  let R := matrixEndpoint 1 u
  have hR : Rᴴ * R = 1 :=
    (Unitary.mem_iff.mp (matrixEndpoint_unitary 1 (one_mem _) u)).1
  change (extendedSolution (ambientControl u) (1 : M) 1)ᴴ *
    (R * ((2 : ℝ) • couplingMatrix (z : AmbientCoordinates κ ν)) * Rᴴ) *
    extendedSolution (ambientControl u) 1 1 = _
  rw [extendedSolution_terminal, ← show R = endpoint (ambientControl u) 1 from rfl]
  simp only [← mul_assoc]
  rw [hR, one_mul, mul_assoc _ Rᴴ R, hR, mul_one]

theorem covector_ac (u : Control κ ν) (z : space (κ := κ) (ν := ν)) :
    AbsolutelyContinuousOnInterval (covector u z) 0 1 := by
  let Q := path u
  let R := matrixEndpoint 1 u
  let Z := (2 : ℝ) • couplingMatrix (z : AmbientCoordinates κ ν)
  let A := R * Z * Rᴴ
  have hQ : AbsolutelyContinuousOnInterval Q 0 1 := (solution_ac_ae (ambientControl u) 1).1
  have hstar : AbsolutelyContinuousOnInterval (fun t => star (Q t)) 0 1 :=
    ac_of_dist_le hQ fun _ _ _ _ => (dist_star_star _ _).le
  have hA : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) 0 1 :=
    ac_of_dist_le hQ fun _ _ _ _ => by simp
  change AbsolutelyContinuousOnInterval (fun t => star (Q t) * A * Q t) 0 1
  exact ac_mul (ac_mul hstar hA) hQ

theorem covector_deriv (u : Control κ ν) (z : space (κ := κ) (ν := ν)) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt (covector u z)
      (covector u z t * ambientControl u t - ambientControl u t * covector u z t) t := by
  filter_upwards [(solution_ac_ae (ambientControl u) (1 : M)).2, ambientControl_skew u]
    with t ht htS htI
  exact adjoint_hasDerivAt _ (ht htI) (htS htI)

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
private theorem horizontal_eq_body (A : M) (hA : Aᴴ = -A) :
    horizontal A = body (couplingCoordinates A.toBlocks₁₂) := by
  symm
  have h : (horizontal A)ᴴ = -horizontal A := by
    ext i j
    have hs (i j) : star (A j i) = -A i j := congr_fun (congr_fun hA i) j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [horizontal, Matrix.conjTranspose_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, hs]
  exact body_of_horizontal (horizontal A) h rfl rfl

theorem kernel_eq_covector (u : Control κ ν) (z : space (κ := κ) (ν := ν)) (t : I) :
    tangentCovectorKernel (translatedPath 1 u) z t =
      couplingCoordinates (covector u z t).toBlocks₁₂ := by
  let R := matrixEndpoint 1 u
  let Z := couplingMatrix (z : AmbientCoordinates κ ν)
  let Q := solution (ambientControl u) (1 : M) t
  have hQ : path u t = Q := extendedSolution_eq _ _ _
  change (2 : ℝ) • couplingCoordinates (((Rᴴ * Q)ᴴ * Z * (Rᴴ * Q)).toBlocks₁₂) =
    couplingCoordinates ((path u t)ᴴ * (R * ((2 : ℝ) • Z) * Rᴴ) * path u t).toBlocks₁₂
  rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  let A := Qᴴ * (R * (Z * (Rᴴ * Q)))
  have hblock : ((2 : ℝ) • A).toBlocks₁₂ = (2 : ℝ) • A.toBlocks₁₂ := by
    ext i j
    rfl
  change (2 : ℝ) • couplingCoordinates A.toBlocks₁₂ =
    couplingCoordinates ((2 : ℝ) • A).toBlocks₁₂
  rw [hblock]
  exact (coordinatesCLM.map_smul (2 : ℝ) A.toBlocks₁₂).symm

private theorem normal_eq_on_ae (u : Control κ ν) (z : space (κ := κ) (ν := ν))
    (h : ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath 1 u) z)) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → ambientControl u t = horizontal (covector u z t) := by
  rw [uIcc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Icc,
    ae_restrict_iff_subtype measurableSet_Icc]
  change ∀ᵐ t : I, ambientControl u t = horizontal (covector u z t)
  filter_upwards [h, unitIntervalCoupling_ae_on_interval (bodyCLM (κ := κ) (ν := ν)) u]
    with t ht hB
  exact hB.trans ((congrArg body (ht.trans (kernel_eq_covector u z t))).trans
    (horizontal_eq_body _ (covector_skew u z t)).symm)

private theorem abnormal_horizontal_eq (u : Control κ ν) (z : space (κ := κ) (ν := ν))
    (h : ⇑(tangentCovectorKernel (translatedPath 1 u) z) =ᵐ[volume] fun _ => 0) :
    ∀ t ∈ uIcc 0 1, horizontal (covector u z t) = 0 := by
  let Q := path u
  let A := fun t => (covector u z t).toBlocks₁₂
  have hcQ : Continuous Q := Isoholonomic.VolterraOperator.continuous_extend _
  have hc : Continuous A := continuous_matrix fun i j =>
    ((hcQ.star.mul continuous_const).mul hcQ).matrix_elem (Sum.inl i) (Sum.inr j)
  have hAe : A =ᵐ[(volume : Measure ℝ).restrict (Icc 0 1)] (fun _ => 0) := by
    rw [Filter.EventuallyEq, ae_restrict_iff_subtype measurableSet_Icc]
    change ∀ᵐ t : I, A t = 0
    filter_upwards [h] with t ht
    change tangentCovectorKernel (translatedPath 1 u) z t = 0 at ht
    rw [kernel_eq_covector] at ht
    apply (Function.LeftInverse.injective
      (couplingMatrix_coordinates (κ := κ) (ν := ν)))
    change coordinatesCLM (A t) = coordinatesCLM 0
    rw [map_zero]
    exact ht
  have hD : Icc (0 : ℝ) 1 ⊆ closure (interior (Icc 0 1)) := by
    rw [closure_interior_Icc zero_ne_one]
  have hz := Measure.eqOn_of_ae_eq hAe hc.continuousOn continuousOn_const hD
  intro t ht
  have heq := hz (show t ∈ Icc (0 : ℝ) 1 by simpa only [uIcc_of_le zero_le_one] using ht)
  rw [horizontal_eq_body _ (covector_skew u z t)]
  change body (coordinatesCLM (A t)) = 0
  rw [heq, map_zero]
  exact map_zero bodyCLM

private theorem verticalCLM_ac {f : ℝ → M} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    AbsolutelyContinuousOnInterval (fun t => vertical (f t)) 0 1 := by
  let L := verticalCLM (κ := κ) (ν := ν)
  obtain ⟨C, hC, hbound⟩ := L.bound
  apply ac_of_dist_le (hf.const_smul C)
  intro a _ b _
  change dist (L (f a)) (L (f b)) ≤ dist (C • f a) (C • f b)
  rw [dist_smul₀, Real.norm_of_nonneg hC.le, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hbound _

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
private theorem vertical_skew (A : M) (hA : Aᴴ = -A) : (vertical A)ᴴ = -vertical A := by
  rw [vertical, Matrix.fromBlocks_conjTranspose]
  have h₁ := congrArg Matrix.toBlocks₁₁ hA
  have h₂ := congrArg Matrix.toBlocks₂₂ hA
  change A.toBlocks₁₁ᴴ = -A.toBlocks₁₁ at h₁
  change A.toBlocks₂₂ᴴ = -A.toBlocks₂₂ at h₂
  rw [h₁, h₂, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

private theorem normal_vertical_constant (u : Control κ ν) (z : space (κ := κ) (ν := ν))
    (h : ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath 1 u) z)) :
    ∀ t ∈ uIcc 0 1, vertical (covector u z t) = vertical (covector u z 0) := by
  apply vertical_constant (c := 1) (covector_ac u z) (covector_deriv u z)
  filter_upwards [normal_eq_on_ae u z h] with t ht htI
  rw [ht htI, one_smul]
  exact ⟨rfl, by simp [horizontal]⟩

private theorem normal_vertical_form (u : Control κ ν) (z : space (κ := κ) (ν := ν))
    (h : ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath 1 u) z)) :
    vertical (covector u z 0) = Matrix.fromBlocks (covector u z 0).toBlocks₁₁ 0 0 0 := by
  have heq := normal_vertical_constant u z h 1 right_mem_uIcc
  have hb := congrArg Matrix.toBlocks₂₂ heq
  have hZ := z.property.2
  change (couplingMatrix (z : AmbientCoordinates κ ν)).toBlocks₂₂ = 0 at hZ
  have hz : (covector u z 1).toBlocks₂₂ = 0 := by
    rw [covector_terminal]
    change (2 : ℝ) • (couplingMatrix (z : AmbientCoordinates κ ν)).toBlocks₂₂ = 0
    rw [hZ, smul_zero]
  change (covector u z 1).toBlocks₂₂ = (covector u z 0).toBlocks₂₂ at hb
  unfold vertical
  rw [← hb, hz]

private theorem normal_horizontal_equations (u : Control κ ν) (z : space (κ := κ) (ν := ν))
    (h : ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath 1 u) z)) :
    let K := vertical (covector u z 0)
    let U := fun t => horizontal (covector u z t)
    AbsolutelyContinuousOnInterval U 0 1 ∧
      (∀ᵐ t : ℝ, t ∈ Icc 0 1 → HasDerivAt U (K * U t - U t * K) t) := by
  dsimp only
  let K := vertical (covector u z 0)
  let U := fun t => horizontal (covector u z t)
  let Λ := covector u z
  have hsplit : ∀ t, U t = Λ t - vertical (Λ t) := fun t => by
    have hs := split_blocks (Λ t)
    exact eq_sub_of_add_eq' hs
  have hU : AbsolutelyContinuousOnInterval U 0 1 := by
    have hEq : U = fun t => Λ t - vertical (Λ t) := funext hsplit
    rw [hEq]
    exact (covector_ac u z).sub (verticalCLM_ac (covector_ac u z))
  refine ⟨hU, ?_⟩
  filter_upwards [normal_eq_on_ae u z h, covector_deriv u z,
    (volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1]
    with t hEq hD h0 h1 ht
  have htI : t ∈ uIcc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, U s = Λ s - K := by
    intro s hs
    rw [hsplit, normal_vertical_constant u z h s
      (by simpa only [uIcc_of_le zero_le_one] using hs)]
  have htN : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h0)) (lt_of_le_of_ne ht.2 h1)
  have hderiv := (hD htI).sub_const K
  rw [hEq htI] at hderiv
  have hΛ : Λ t = K + U t :=
    (by rw [hs t ht]; abel)
  have hd : Λ t * U t - U t * Λ t = K * U t - U t * K := by
    rw [hΛ, add_mul, mul_add]
    abel
  exact (hderiv.congr_deriv hd).congr_of_eventuallyEq
    (Filter.mem_of_superset htN fun s hs' => hs s hs')

/-- Normal stationarity gives the skew top generator, explicit trajectory,
and the almost-everywhere coupling of the explicit normal control. -/
theorem normal_trajectory_of_kernel (u : Control κ ν) (z : space (κ := κ) (ν := ν))
    (h : ⇑u =ᵐ[volume] ⇑(tangentCovectorKernel (translatedPath 1 u) z)) :
    ∃ K : Matrix κ κ ℂ, ∃ x : Coupling κ ν, Kᴴ = -K ∧
      matrixEndpoint 1 u = NormalControl.trajectory (1 : M) (Matrix.fromBlocks K 0 0 0)
        (body x) 1 ∧
      (⇑u =ᵐ[volume] fun t : I => couplingCoordinates
        (NormalControl.control (Matrix.fromBlocks K 0 0 0) (body x) (t : ℝ)).toBlocks₁₂) := by
  let Λ := covector u z
  let K := vertical (Λ 0)
  let U := fun t => horizontal (Λ t)
  let Ktop := (Λ 0).toBlocks₁₁
  let x := couplingCoordinates (Λ 0).toBlocks₁₂
  have hK := normal_vertical_form u z h
  have hKskew : Ktopᴴ = -Ktop := by
    exact congrArg Matrix.toBlocks₁₁ (covector_skew u z 0)
  have hx : U 0 = body x := horizontal_eq_body _ (covector_skew u z 0)
  obtain ⟨hU, hDU⟩ := normal_horizontal_equations u z h
  have hpath := solution_ac_ae (ambientControl u) (1 : M)
  have h0 : path u 0 = 1 := extendedSolution_initial _ _
  have hrep : ∀ᵐ t : ℝ, t ∈ Icc 0 1 → ambientControl u t = U t := by
    simpa only [uIcc_of_le zero_le_one] using normal_eq_on_ae u z h
  have hcont : @ContinuousOn ℝ M inferInstance
      (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace
        (self := MetricSpace.toPseudoMetricSpace (self := NormedAddCommGroup.toMetricSpace))))
      U (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hU.continuousOn
  have hdQc (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (path u) (path u t * U t) (Icc 0 1) t :=
    NormalRegularity.hasDerivWithinAt_of_ae_control hpath.1 hpath.2 hrep hcont t ht
  have hdUc (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt U (K * U t - U t * K) (Icc 0 1) t :=
    NormalRegularity.hasDerivWithinAt_of_ac_ae_continuousOn hU hDU
      ((continuousOn_const.mul hcont).sub (hcont.mul continuousOn_const)) t ht
  have htraj := NormalControl.trajectory_eq_of_hasDerivWithinAt (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) K U (path u) hdUc hdQc
    (right_mem_Icc.mpr zero_le_one)
  have htraj' : matrixEndpoint 1 u = NormalControl.trajectory (1 : M) K (U 0) 1 := by
    rw [h0] at htraj
    exact (extendedSolution_terminal _ _).symm.trans htraj
  refine ⟨Ktop, x, hKskew, ?_, ?_⟩
  · rw [← hK, ← hx]
    exact htraj'
  · filter_upwards [h] with t ht
    have hctrl := NormalControl.control_eq_of_hasDerivWithinAt (convex_Icc (0 : ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) K U hdUc t.property
    rw [← hK, ← hx, ← hctrl]
    exact ht.trans (kernel_eq_covector u z t)

/-- Abnormal stationarity gives a nonzero constant top generator
annihilating the horizontal coupling. -/
theorem abnormal_annihilator_of_kernel (u : Control κ ν)
    (z : space (κ := κ) (ν := ν)) (hz : z ≠ 0)
    (h : ⇑(tangentCovectorKernel (translatedPath 1 u) z) =ᵐ[volume] fun _ => 0) :
    ∃ A : Matrix κ κ ℂ, Aᴴ = -A ∧ A ≠ 0 ∧
      ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
        A * couplingMatrix (unitIntervalToRestrictedL2 u t) = 0 := by
  let Λ := covector u z
  let A := (Λ 1).toBlocks₁₁
  have hHor := abnormal_horizontal_eq u z h
  have hHor' : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
      horizontal (Λ t) = (0 : ℝ) • ambientControl u t ∧
      horizontal (ambientControl u t) = ambientControl u t := by
    filter_upwards [unitIntervalCoupling_ae (bodyCLM (κ := κ) (ν := ν)) u] with t ht htI
    have htI' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using htI
    have hrep : ambientControl u t = body (unitIntervalToRestrictedL2 u t) :=
      ht.trans (indicator_of_mem htI' _)
    rw [zero_smul, hrep]
    exact ⟨hHor t htI, by simp [horizontal, body]⟩
  have hVert := vertical_constant (covector_ac u z) (covector_deriv u z) hHor'
  have hV (t : ℝ) (ht : t ∈ uIcc 0 1) : Λ t = Λ 1 := by
    have hs := split_blocks (Λ t)
    have hs1 := split_blocks (Λ 1)
    rw [hHor t ht, add_zero] at hs
    rw [hHor 1 right_mem_uIcc, add_zero] at hs1
    exact hs.symm.trans ((hVert t ht).trans ((hVert 1 right_mem_uIcc).symm.trans hs1))
  have hBot : (Λ 1).toBlocks₂₂ = 0 := by
    change (covector u z 1).toBlocks₂₂ = 0
    rw [covector_terminal]
    change (2 : ℝ) • (couplingMatrix (z : AmbientCoordinates κ ν)).toBlocks₂₂ = 0
    rw [z.property.2, smul_zero]
  have hDiag : Λ 1 = Matrix.fromBlocks A 0 0 0 := by
    have hsplit := split_blocks (Λ 1)
    rw [hHor 1 right_mem_uIcc, add_zero] at hsplit
    rw [← hsplit]
    unfold vertical
    rw [hBot]
  have hNonzero : A ≠ 0 := by
    intro hzero
    have hΛ0 : Λ 1 = 0 := by rw [hDiag, hzero, Matrix.fromBlocks_zero]
    rw [show Λ 1 = covector u z 1 from rfl, covector_terminal, smul_eq_zero] at hΛ0
    have hCM := hΛ0.resolve_left (by norm_num)
    apply hz
    apply Subtype.ext
    apply (Function.LeftInverse.injective
      (couplingCoordinates_matrix (κ := κ ⊕ ν) (ν := κ ⊕ ν)))
    rw [hCM]
    ext i j
    apply Complex.ext <;> simp [couplingMatrix]
  refine ⟨A, congrArg Matrix.toBlocks₁₁ (covector_skew u z 1), hNonzero, ?_⟩
  filter_upwards [covector_deriv u z, unitIntervalCoupling_ae (bodyCLM (κ := κ) (ν := ν)) u,
    (volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with t hd hb h0 h1 ht
  have htI : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have htN : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Icc_mem_nhds (lt_of_le_of_ne htI.1 (Ne.symm h0)) (lt_of_le_of_ne htI.2 h1)
  have he : Λ =ᶠ[𝓝 t] fun _ => Λ 1 := Filter.mem_of_superset htN fun s hs =>
    hV s (by simpa only [uIcc_of_le zero_le_one] using hs)
  have hd0 : HasDerivAt Λ 0 t := (hasDerivAt_const t (Λ 1)).congr_of_eventuallyEq he
  have hcomm := (hd ht).unique hd0
  change Λ t * ambientControl u t - ambientControl u t * Λ t = 0 at hcomm
  have hrep : ambientControl u t = body (unitIntervalToRestrictedL2 u t) :=
    hb.trans (indicator_of_mem htI _)
  rw [hV t ht, hDiag, hrep] at hcomm
  ext i j
  have hblock := congrArg (fun X : M => X (Sum.inl i) (Sum.inr j)) hcomm
  simpa [body, Matrix.fromBlocks_multiply, Matrix.sub_apply] using hblock

end Isoholonomic.MatrixAdjoint

#print axioms Isoholonomic.MatrixAdjoint.normal_trajectory_of_kernel
#print axioms Isoholonomic.MatrixAdjoint.abnormal_annihilator_of_kernel

