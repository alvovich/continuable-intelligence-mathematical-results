import OjaSubspaceTracking.AngleTransport

namespace OjaSubspaceTracking

open Set Matrix WithLp
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r]

/-- The plane represented by the two blocks of the pulled-back initial frame. -/
def blockPlane (T : Matrix r r ℂ) (B : Matrix s r ℂ) :
    Set (WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s)) :=
  range (fun x : r → ℂ ↦ toLp 2 (toLp 2 (T.mulVec x), toLp 2 (B.mulVec x)))

/-- A normalized distance below one enforces invertibility of the leading chart block. -/
theorem isUnit_leading_block_of_angle_lt_one (T : Matrix r r ℂ) (B : Matrix s r ℂ)
    (hInd : Function.Injective (fun x : r → ℂ ↦ (T.mulVec x, B.mulVec x)))
    (h : directedPlaneSine (blockPlane T B) firstCoordinatePlane < 1) :
    IsUnit T.det := by
  classical
  apply (Matrix.isUnit_iff_isUnit_det T).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hK : ∀ x : r → ℂ, T.mulVec x = 0 → x = 0 := by
    intro x hx
    by_contra hn
    have hb : B.mulVec x ≠ 0 := by
      intro hb
      apply hn
      apply hInd
      simp [hx, hb]
    let v : EuclideanSpace ℂ s := toLp 2 (B.mulVec x)
    have hv : v ≠ 0 := fun he ↦ hb (congrArg WithLp.ofLp he)
    let w : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) := toLp 2 (0, v)
    have hw : w ≠ 0 := fun he ↦ hv (congrArg WithLp.snd he)
    have hnw : ‖w‖ = ‖v‖ := WithLp.norm_toLp_snd _ _ _ v
    have hMem : w ∈ blockPlane T B := ⟨x, by dsimp only; rw [hx]; rfl⟩
    have hwDist : Metric.infDist w firstCoordinatePlane / ‖w‖ = 1 := by
      change Metric.infDist (toLp 2 ((0 : EuclideanSpace ℂ r), v)) firstCoordinatePlane / ‖w‖ = _
      rw [distance_firstCoordinatePlane, hnw, div_self (norm_ne_zero_iff.mpr hv)]
    let S := {d : ℝ | ∃ y ∈ blockPlane T B, y ≠ 0 ∧
      d = Metric.infDist y firstCoordinatePlane / ‖y‖}
    have hS : BddAbove S := by
      refine ⟨1, ?_⟩
      rintro d ⟨y, _, hyn, rfl⟩
      apply (div_le_iff₀ (norm_pos_iff.mpr hyn)).mpr
      have hz : (0 : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s)) ∈
          firstCoordinatePlane := ⟨0, rfl⟩
      simpa only [one_mul, dist_zero_right] using Metric.infDist_le_dist_of_mem (x := y) hz
    exact h.not_ge (le_csSup hS (show 1 ∈ S from ⟨w, hMem, hw, hwDist.symm⟩))
  intro x y hxy
  apply sub_eq_zero.mp
  apply hK
  rw [Matrix.mulVec_sub, hxy, sub_self]

/-- The actual inverse leading block realizes the pulled-back plane as a graph. -/
theorem blockPlane_eq_graph (T : Matrix r r ℂ) (B : Matrix s r ℂ) (hT : IsUnit T.det) :
    blockPlane T B = range (fun x : EuclideanSpace ℂ r ↦
      toLp 2 (x, graphOperator (B * T⁻¹) x)) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨toLp 2 (T.mulVec u), ?_⟩
    dsimp only
    rw [graphOperator_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hT, Matrix.mul_one]
  · rintro ⟨u, rfl⟩
    have hu : u = toLp 2 (ofLp u) := rfl
    refine ⟨T⁻¹.mulVec (ofLp u), ?_⟩
    nth_rw 2 [hu]
    dsimp only
    rw [graphOperator_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT,
      Matrix.one_mulVec, Matrix.mulVec_mulVec]

end

end OjaSubspaceTracking
