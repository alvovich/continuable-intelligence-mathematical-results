import OjaSubspaceTracking.Geometry
import OjaSubspaceTracking.Persistence
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace OjaSubspaceTracking

open Matrix Set WithLp
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- The Euclidean block-coordinate isometry. -/
abbrev splitIso : EuclideanSpace ℂ (r ⊕ s) ≃ₗᵢ[ℂ]
    WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) :=
  PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : r ⊕ s ↦ ℂ)

/-- Column space with the ambient Euclidean norm. -/
def euclideanColumnSpace (U : Matrix (r ⊕ s) r ℂ) : Set (EuclideanSpace ℂ (r ⊕ s)) :=
  Set.range (fun x : r → ℂ ↦ toLp 2 (U.mulVec x))

/-- Application of the eigenframe in orthogonal block coordinates. -/
def fromFrame (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) →L[ℂ] EuclideanSpace ℂ (r ⊕ s) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) P).comp splitIso.symm.toContinuousLinearMap

/-- Application of the inverse eigenframe in orthogonal block coordinates. -/
def intoFrame (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    EuclideanSpace ℂ (r ⊕ s) →L[ℂ] WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) :=
  splitIso.toContinuousLinearMap.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹)

/-- The Euclidean operator norm of the frame times that of its inverse. -/
def frameConditionNumber (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹‖

/-- The literal leading plane in physical coordinates. -/
def leadingPlane (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) : Set (EuclideanSpace ℂ (r ⊕ s)) :=
  Set.range (fun x : EuclideanSpace ℂ r ↦ fromFrame P (toLp 2 (x, 0)))

/-- Directed supremum of normalized distances between the two planes. -/
def directedPlaneSine {X : Type*} [NormedAddCommGroup X] (F E : Set X) : ℝ :=
  sSup {v : ℝ | ∃ x ∈ F, x ≠ 0 ∧ v = Metric.infDist x E / ‖x‖}

omit [DecidableEq s] in
private theorem splitGraph (Z : Matrix s r ℂ) (x : r → ℂ) :
    splitIso.symm (toLp 2 (toLp 2 x, toLp 2 (Z.mulVec x))) =
      toLp 2 ((stack 1 Z).mulVec x) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : r ⊕ s ↦ ℂ)).injective
  funext i
  rcases i with i | i
  · change x i = (1 : Matrix r r ℂ).mulVec x i
    rw [Matrix.one_mulVec]
  · rfl

set_option maxHeartbeats 1000000 in
-- The nested finite Euclidean products require a larger elaboration budget.
/-- The literal largest-angle sine bound follows from the original chart identity. -/
theorem directed_sine_le_frameConditionNumber
    (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) (hP : IsUnit P.det)
    (U : Matrix (r ⊕ s) r ℂ) (Z : Matrix s r ℂ)
    (h : Set.range U.mulVec = Set.range (P * stack 1 Z).mulVec) :
    directedPlaneSine (euclideanColumnSpace U) (leadingPlane P) ≤
      frameConditionNumber P * ‖Z‖ := by
  have hJP (v : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s)) :
      intoFrame P (fromFrame P v) = v := by
    change splitIso (Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹
      (Matrix.toEuclideanCLM (𝕜 := ℂ) P (splitIso.symm v))) = v
    nth_rw 2 [← splitIso.apply_symm_apply v]
    congr 1
    rw [show splitIso.symm v = toLp 2 (ofLp (splitIso.symm v)) from rfl,
      Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec]
  have hPnorm : ‖fromFrame P‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) P) (splitIso.symm v)‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using
      (Matrix.toEuclideanCLM (𝕜 := ℂ) P).le_opNorm (splitIso.symm v)
  have hJnorm : ‖intoFrame P‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖splitIso ((Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹) v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹).le_opNorm v
  have hPN : ‖fromFrame P‖ * ‖intoFrame P‖ ≤ frameConditionNumber P :=
    mul_le_mul hPnorm hJnorm (norm_nonneg _) (norm_nonneg _)
  let S := {v : ℝ | ∃ x ∈ euclideanColumnSpace U, x ≠ 0 ∧
    v = Metric.infDist x (leadingPlane P) / ‖x‖}
  change sSup S ≤ _
  obtain h₀ | h₁ := Set.eq_empty_or_nonempty S
  · rw [h₀, Real.sSup_empty]
    unfold frameConditionNumber
    positivity
  apply csSup_le h₁
  rintro v ⟨w, ⟨u, rfl⟩, hw, rfl⟩
  obtain ⟨x, hx⟩ : U.mulVec u ∈ Set.range (P * stack 1 Z).mulVec :=
    h ▸ Set.mem_range_self u
  have hW : fromFrame P (toLp 2 (toLp 2 x, toLp 2 (Z.mulVec x))) = toLp 2 (U.mulVec u) := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) P
      (splitIso.symm (toLp 2 (toLp 2 x, toLp 2 (Z.mulVec x)))) = _
    rw [splitGraph, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec, hx]
  have hAngle := graph_plane_distance (fromFrame P) (intoFrame P) hJP Z (toLp 2 x)
  dsimp only at hAngle
  rw [hW] at hAngle
  have hb : Metric.infDist (toLp 2 (U.mulVec u)) (leadingPlane P) ≤
      frameConditionNumber P * ‖Z‖ * ‖(toLp 2 (U.mulVec u) : EuclideanSpace ℂ (r ⊕ s))‖ :=
    hAngle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPN (norm_nonneg _)) (norm_nonneg _))
  exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr hb

/-- A uniform bound on both frame norms realizes the theorem's exact supremum condition. -/
theorem frameConditionNumber_le_sup
    (P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ) {a : ℝ}
    (hP : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)‖ ≤ M)
    (hI : ∃ M, ∀ t ≥ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P t)⁻¹‖ ≤ M)
    {t : ℝ} (ht : t ≥ a) :
    frameConditionNumber (P t) ≤ sSup ((frameConditionNumber ∘ P) '' Ici a) := by
  obtain ⟨MP, hP⟩ := hP
  obtain ⟨MI, hI⟩ := hI
  apply le_csSup
  · refine ⟨MP * MI, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact mul_le_mul (hP u hu) (hI u hu) (norm_nonneg _) ((norm_nonneg _).trans (hP u hu))
  · exact ⟨t, ht, rfl⟩

end

end OjaSubspaceTracking
