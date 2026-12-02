import WignerDilation.OperatorProofs.HilbertDilation
import WignerDilation.OperatorProofs.ProductEffects

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators
open ContinuousLinearMap

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Compression by a bounded map is real linear in the operator being compressed. -/
noncomputable def compression (V : H →L[ℂ] K) : (K →L[ℂ] K) →ₗ[ℝ] (H →L[ℂ] H) where
  toFun T := V.adjoint ∘L T ∘L V
  map_add' T S := by ext x; simp
  map_smul' r T := by ext x; simp

private theorem compression_star (V : H →L[ℂ] K) (T : K →L[ℂ] K) :
    compression V (star T) = star (compression V T) := by
  simp only [compression, LinearMap.coe_mk, AddHom.coe_mk, star_eq_adjoint, adjoint_comp,
    adjoint_adjoint, comp_assoc]

private theorem realPart_commute {A : Type*} [CStarAlgebra A] {T S : A}
    (hT : IsStarNormal T) (hS : IsStarNormal S) (h : Commute T S) :
    Commute ((2 : ℝ)⁻¹ • (T + star T)) ((2 : ℝ)⁻¹ • (S + star S)) := by
  have h₁ := hT.commute_star_left h
  have h₂ := hS.commute_star_right h
  have h₃ := hS.commute_star_right h₁
  exact (((h.add_right h₂).add_left (h₁.add_right h₃)).smul_left _).smul_right _

/-- A dilation by commuting normal contractions of a self-adjoint tuple can be compressed
back to a joint family of positive sign effects. -/
theorem exists_operatorJoint_of_normalCompression {Y : ι → H →L[ℂ] H}
    (hY : ∀ i, IsSelfAdjoint (Y i)) (V : H →L[ℂ] K) (T : ι → K →L[ℂ] K)
    (hV : Isometry V) (hn : ∀ i, IsStarNormal (T i)) (hc : ∀ i j, Commute (T i) (T j))
    (hb : ∀ i, ‖T i‖ ≤ 1) (hYcomp : ∀ i, V.adjoint ∘L T i ∘L V = Y i) :
    ∃ E, OperatorJoint Y E := by
  let S (i : ι) := (2 : ℝ)⁻¹ • (T i + star (T i))
  have hS (i : ι) : IsSelfAdjoint (S i) := by
    change star ((2 : ℝ)⁻¹ • (T i + star (T i))) = _
    rw [star_smul, star_trivial, star_add, star_star, add_comm]
  have hSbound (i : ι) : ‖S i‖ ≤ 1 := by
    dsimp [S]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
      (by rw [norm_star]; linarith [hb i])
  obtain ⟨F, hF⟩ := operatorJoint_of_commuting_selfAdjointContractions S hS
    (fun i j ↦ realPart_commute (hn i) (hn j) (hc i j)) hSbound
  have hY' (i : ι) : compression V (S i) = Y i := by
    simp only [S, map_smul, map_add, compression_star]
    change ((2 : ℝ)⁻¹ • (compression V (T i) + star (compression V (T i)))) = _
    change ∀ i, compression V (T i) = Y i at hYcomp
    rw [hYcomp i, (hY i).star_eq, ← two_smul ℝ, smul_smul]
    norm_num
  refine ⟨fun ε ↦ compression V (F ε), ?_, ?_, ?_⟩
  · intro ε
    apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hF.positive ε)).adjoint_conj V
  · rw [← map_sum, hF.total]
    have hV1 := (V.isometry_iff_adjoint_comp_self).mp hV
    simpa [compression, ContinuousLinearMap.one_def] using hV1
  · intro i
    simp_rw [← map_smul]
    rw [← map_sum, hF.moment i, hY' i]

theorem HasNormalDilation.exists_operatorJoint {Y : ι → H →L[ℂ] H}
    (hY : ∀ i, IsSelfAdjoint (Y i)) (h : HasNormalDilation Y) :
    ∃ E, OperatorJoint Y E := by
  obtain ⟨K, _, _, _, V, T, hV, hn, hc, hb, hYcomp⟩ := h
  exact exists_operatorJoint_of_normalCompression hY V T hV hn hc hb hYcomp

/-- Positive joint effects and commuting normal contraction dilations are equivalent,
for every self-adjoint tuple on a complex Hilbert space. -/
theorem hasNormalDilation_iff_operatorJoint {Y : ι → H →L[ℂ] H}
    (hY : ∀ i, IsSelfAdjoint (Y i)) :
    HasNormalDilation Y ↔ ∃ E, OperatorJoint Y E :=
  ⟨fun h ↦ h.exists_operatorJoint hY, fun ⟨_, h⟩ ↦ h.hasNormalDilation⟩

/-- Positive scales at which the actual Hilbert-space commuting dilation exists. -/
def admissibleScales (Y : ι → H →L[ℂ] H) : Set ℝ :=
  {r | 0 < r ∧ HasNormalDilation (fun i ↦ r⁻¹ • Y i)}

/-- The commuting dilation constant is the infimum of the admissible positive scales. -/
noncomputable def operatorDilationConstant (Y : ι → H →L[ℂ] H) : ℝ :=
  sInf (admissibleScales Y)

omit [Fintype ι] [DecidableEq ι] in
theorem admissibleScales_bddBelow (Y : ι → H →L[ℂ] H) :
    BddBelow (admissibleScales Y) :=
  ⟨0, fun _ h ↦ h.1.le⟩

omit [Fintype ι] [DecidableEq ι] in
theorem operatorDilationConstant_le_of_admissible {Y : ι → H →L[ℂ] H} {r : ℝ}
    (hr : r ∈ admissibleScales Y) : operatorDilationConstant Y ≤ r :=
  csInf_le (admissibleScales_bddBelow Y) hr

omit [Fintype ι] [DecidableEq ι] in
theorem le_operatorDilationConstant {Y : ι → H →L[ℂ] H} {a : ℝ}
    (h : (admissibleScales Y).Nonempty) (hl : ∀ r ∈ admissibleScales Y, a ≤ r) :
    a ≤ operatorDilationConstant Y :=
  le_csInf h hl

end WignerDilation.OperatorProofs
