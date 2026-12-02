import OjaSubspaceTracking.FrameCoefficients
import OjaSubspaceTracking.PulledBackChart

namespace OjaSubspaceTracking

open Matrix Set WithLp
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

private theorem mul_euclidean (A B : Matrix (r ⊕ s) (r ⊕ s) ℂ)
    (v : EuclideanSpace ℂ (r ⊕ s)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v := by
  obtain ⟨v, rfl⟩ := (WithLp.equiv 2 ((r ⊕ s) → ℂ)).symm.surjective v
  change toLp 2 (A *ᵥ (B *ᵥ v)) = toLp 2 ((A * B) *ᵥ v)
  rw [Matrix.mulVec_mulVec]

private theorem into_from_frame (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) (hP : IsUnit P.det)
    (v : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s)) :
    intoFrame P (fromFrame P v) = v := by
  change splitIso (Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹
    (Matrix.toEuclideanCLM (𝕜 := ℂ) P (splitIso.symm v))) = v
  rw [mul_euclidean, Matrix.nonsing_inv_mul _ hP, map_one]
  exact splitIso.apply_symm_apply v

private theorem from_into_frame (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) (hP : IsUnit P.det)
    (v : EuclideanSpace ℂ (r ⊕ s)) : fromFrame P (intoFrame P v) = v := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) P (splitIso.symm
    (splitIso (Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹ v))) = v
  rw [LinearIsometryEquiv.symm_apply_apply, mul_euclidean, Matrix.mul_nonsing_inv _ hP, map_one]
  rfl

private theorem norms_frame_maps_le (P : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    ‖intoFrame P‖ * ‖fromFrame P‖ ≤ frameConditionNumber P := by
  have hP : ‖fromFrame P‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) P) (splitIso.symm v)‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using
      (Matrix.toEuclideanCLM (𝕜 := ℂ) P).le_opNorm (splitIso.symm v)
  have hJ : ‖intoFrame P‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖splitIso ((Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹) v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) P⁻¹).le_opNorm v
  rw [mul_comm]
  exact mul_le_mul hP hJ (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 800000 in
-- The two block representations use nested finite Euclidean products.
private theorem pulledBack_initial_angle
    (P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ) (a : ℝ)
    (U₀ : Matrix (r ⊕ s) r ℂ) (hP : IsUnit (P a).det) :
    let T := initialLeading P a U₀
    let B := ((P a)⁻¹ * U₀).submatrix Sum.inr id
    directedPlaneSine (blockPlane T B) firstCoordinatePlane ≤
      frameConditionNumber (P a) *
        directedPlaneSine (euclideanColumnSpace U₀) (leadingPlane (P a)) := by
  let J := intoFrame (P a)
  let T := initialLeading P a U₀
  let B := ((P a)⁻¹ * U₀).submatrix Sum.inr id
  have hE : J '' leadingPlane (P a) = firstCoordinatePlane := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, (into_from_frame (P a) hP (toLp 2 (y, 0))).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, into_from_frame (P a) hP (toLp 2 (y, 0))⟩
  have hJ (x : r → ℂ) : J (toLp 2 (U₀.mulVec x)) =
      toLp 2 (toLp 2 (T.mulVec x), toLp 2 (B.mulVec x)) := by
    change splitIso (toLp 2 ((P a)⁻¹ *ᵥ (U₀ *ᵥ x))) = _
    rw [Matrix.mulVec_mulVec]
    rfl
  have hF : J '' euclideanColumnSpace U₀ = blockPlane T B := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hJ x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, hJ x⟩
  have h0 : (0 : EuclideanSpace ℂ (r ⊕ s)) ∈ leadingPlane (P a) := by
    refine ⟨0, ?_⟩
    change fromFrame (P a) 0 = 0
    exact map_zero _
  have hd := directed_sine_image_le J (fromFrame (P a)) (from_into_frame (P a) hP)
    (euclideanColumnSpace U₀) (leadingPlane (P a)) h0
  rw [hE, hF] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (norms_frame_maps_le (P a))
    (directedPlaneSine_nonneg _ _))

/-- The physical initial neighborhood supplies the actual initial graph and its stated radius. -/
theorem physical_initial_chart
    (P : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ) (a : ℝ)
    (U₀ : Matrix (r ⊕ s) r ℂ) (hU₀ : U₀ᴴ * U₀ = 1) (hP : IsUnit (P a).det)
    {κ : ℝ} (hκ : frameConditionNumber (P a) ≤ κ)
    (h : κ * directedPlaneSine (euclideanColumnSpace U₀) (leadingPlane (P a)) < 1) :
    IsUnit (initialLeading P a U₀).det ∧
      ‖initialGraph P a U₀‖ ≤
        Real.sqrt (Fintype.card r) *
          (κ * directedPlaneSine (euclideanColumnSpace U₀) (leadingPlane (P a))) /
        Real.sqrt (1 - (κ * directedPlaneSine
          (euclideanColumnSpace U₀) (leadingPlane (P a))) ^ 2) := by
  let d := directedPlaneSine (euclideanColumnSpace U₀) (leadingPlane (P a))
  let T := initialLeading P a U₀
  let B := ((P a)⁻¹ * U₀).submatrix Sum.inr id
  have hd₀ : 0 ≤ d := directedPlaneSine_nonneg _ _
  have hu : 0 ≤ κ * d := mul_nonneg
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _) : 0 ≤ frameConditionNumber (P a)).trans hκ) hd₀
  have hd : directedPlaneSine (blockPlane T B) firstCoordinatePlane ≤ κ * d :=
    (pulledBack_initial_angle P a U₀ hP).trans (mul_le_mul_of_nonneg_right hκ hd₀)
  have hInd : Function.Injective (fun x : r → ℂ ↦ (T.mulVec x, B.mulVec x)) := by
    intro x y hxy
    have he : ((P a)⁻¹ * U₀).mulVec x = ((P a)⁻¹ * U₀).mulVec y := by
      funext i
      rcases i with i | i
      · exact congr_fun (congrArg Prod.fst hxy) i
      · exact congr_fun (congrArg Prod.snd hxy) i
    have he' := congrArg (fun v : (r ⊕ s) → ℂ ↦ (U₀ᴴ * P a).mulVec v) he
    have hMul : (U₀ᴴ * P a) * ((P a)⁻¹ * U₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P a),
        Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, hU₀]
    change ((U₀ᴴ * P a) *ᵥ (((P a)⁻¹ * U₀) *ᵥ x)) =
      ((U₀ᴴ * P a) *ᵥ (((P a)⁻¹ * U₀) *ᵥ y)) at he'
    simpa only [Matrix.mulVec_mulVec, hMul, Matrix.one_mulVec] using he'
  have hT := isUnit_leading_block_of_angle_lt_one T B hInd (hd.trans_lt h)
  rw [blockPlane_eq_graph T B hT] at hd
  exact ⟨hT, frobenius_of_pulled_back_sine_bound (B * T⁻¹) hu h hd⟩

end

end OjaSubspaceTracking
