import WignerDilation.OperatorProofs.OperatorBounds

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open ContinuousLinearMap
open scoped BigOperators

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype ι] [DecidableEq ι] in
/-- Every coordinate of a compression of normal contractions is contractive. -/
theorem HasNormalDilation.norm_le {Y : ι → H →L[ℂ] H} (h : HasNormalDilation Y) (i : ι) :
    ‖Y i‖ ≤ 1 := by
  obtain ⟨K, _, _, _, V, T, hV, _, _, hT, hh⟩ := h
  have hVle : ‖V‖ ≤ 1 := by
    apply opNorm_le_bound V zero_le_one
    intro y
    simp only [one_mul]
    rw [← dist_zero_right, ← map_zero V, hV.dist_eq, dist_zero_right]
  have hVa : ‖V.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  rw [← hh i]
  calc
    ‖V.adjoint ∘L T i ∘L V‖ ≤ ‖V.adjoint‖ * ‖T i ∘L V‖ := opNorm_comp_le _ _
    _ ≤ ‖V.adjoint‖ * (‖T i‖ * ‖V‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (1 * 1) := by gcongr; exact hT i
    _ = 1 := by norm_num

omit [Fintype ι] [DecidableEq ι] in
/-- The actual dilation constant dominates each coordinate's operator norm. -/
theorem norm_le_operatorDilationConstant {Y : ι → H →L[ℂ] H}
    (h : (admissibleScales Y).Nonempty) (i : ι) : ‖Y i‖ ≤ operatorDilationConstant Y := by
  apply le_operatorDilationConstant h
  intro r hr
  have hh := hr.2.norm_le i
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le), ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hr.1).mp hh |>.trans (by simp)

omit [DecidableEq ι] in
theorem admissibleScale_of_squareSum_le {Y : ι → H →L[ℂ] H}
    (hY : ∀ i, IsSelfAdjoint (Y i)) {r : ℝ} (hr : 0 < r)
    (hS : (∑ i, Y i * Y i) ≤ (r * r) • (1 : H →L[ℂ] H)) :
    r ∈ admissibleScales Y := by
  classical
  refine ⟨hr, ?_⟩
  apply OperatorJoint.hasNormalDilation (E := operatorSquareSumEffects (fun i ↦ r⁻¹ • Y i))
  apply operatorSquareSumEffects_joint (fun i ↦ (IsSelfAdjoint.all r⁻¹).smul (hY i))
  rw [sub_nonneg]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.smul_sum]
  have h := smul_le_smul_of_nonneg_left hS (by positivity : 0 ≤ r⁻¹ * r⁻¹)
  rw [smul_smul] at h
  have hh : r⁻¹ * r⁻¹ * (r * r) = 1 := by field_simp
  simpa only [hh, one_smul] using h

omit [DecidableEq ι] in
/-- The square-sum scale works on the original Hilbert space for every nonzero square sum. -/
theorem operator_dilation_constant_le_of_squareSum_bound {Y : ι → H →L[ℂ] H}
    (hY : ∀ i, IsSelfAdjoint (Y i)) {r : ℝ} (hr : 0 < r)
    (hS : (∑ i, Y i * Y i) ≤ (r * r) • (1 : H →L[ℂ] H)) :
    operatorDilationConstant Y ≤ r :=
  operatorDilationConstant_le_of_admissible (admissibleScale_of_squareSum_le hY hr hS)

omit [Fintype ι] [DecidableEq ι] in
/-- The sum of two admissible scales is admissible for the sum tuple, by mixing their parents. -/
theorem admissibleScales_add [Finite ι] {Y Z : ι → H →L[ℂ] H} (hY : ∀ i, IsSelfAdjoint (Y i))
    (hZ : ∀ i, IsSelfAdjoint (Z i)) {r s : ℝ}
    (hr : r ∈ admissibleScales Y) (hs : s ∈ admissibleScales Z) :
    r + s ∈ admissibleScales (Y + Z) := by
  classical
  let _ := Fintype.ofFinite ι
  have hr' : 0 < r := hr.1
  have hs' : 0 < s := hs.1
  have hrs : 0 < r + s := add_pos hr' hs'
  obtain ⟨E, hE⟩ := hr.2.exists_operatorJoint (fun i ↦ (IsSelfAdjoint.all r⁻¹).smul (hY i))
  obtain ⟨F, hF⟩ := hs.2.exists_operatorJoint (fun i ↦ (IsSelfAdjoint.all s⁻¹).smul (hZ i))
  let G (ε : Signs ι) := (r / (r + s)) • E ε + (s / (r + s)) • F ε
  refine ⟨hrs, OperatorJoint.hasNormalDilation (E := G) ?_⟩
  constructor
  · intro ε
    exact add_nonneg (operator_real_smul_nonneg (by positivity) (hE.positive ε))
      (operator_real_smul_nonneg (by positivity) (hF.positive ε))
  · simp only [G, Finset.sum_add_distrib, ← Finset.smul_sum, hE.total, hF.total]
    rw [← add_smul, ← add_div, div_self hrs.ne', one_smul]
  · intro i
    simp only [G, smul_add, Finset.sum_add_distrib]
    simp_rw [smul_comm (sign _ i), ← Finset.smul_sum, hE.moment i, hF.moment i, smul_smul]
    have h₁ : r / (r + s) * r⁻¹ = (r + s)⁻¹ := by field_simp
    have h₂ : s / (r + s) * s⁻¹ = (r + s)⁻¹ := by field_simp
    rw [h₁, h₂, ← smul_add, Pi.add_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Subadditivity of the actual infimum follows from positive-scale mixing. -/
theorem operatorDilationConstant_add_le [Finite ι] {Y Z : ι → H →L[ℂ] H}
    (hY : ∀ i, IsSelfAdjoint (Y i)) (hZ : ∀ i, IsSelfAdjoint (Z i))
    (hy : (admissibleScales Y).Nonempty) (hz : (admissibleScales Z).Nonempty) :
    operatorDilationConstant (Y + Z) ≤ operatorDilationConstant Y + operatorDilationConstant Z := by
  apply le_of_forall_gt
  intro b hb
  let δ := (b - (operatorDilationConstant Y + operatorDilationConstant Z)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨r, hr, hrr⟩ := exists_lt_of_csInf_lt hy
    (show operatorDilationConstant Y < operatorDilationConstant Y + δ by linarith)
  obtain ⟨s, hs, hss⟩ := exists_lt_of_csInf_lt hz
    (show operatorDilationConstant Z < operatorDilationConstant Z + δ by linarith)
  have hlt : r + s < b := by dsimp [δ] at hrr hss; linarith
  exact (operatorDilationConstant_le_of_admissible (admissibleScales_add hY hZ hr hs)).trans_lt hlt

end WignerDilation.OperatorProofs
