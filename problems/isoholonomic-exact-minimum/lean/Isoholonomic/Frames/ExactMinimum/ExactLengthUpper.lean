import Isoholonomic.Frames.ExactMinimum.IsoholonomicCandidateIdentity
import Isoholonomic.Frames.ExactMinimum.AmbientRotation
import Isoholonomic.Frames.ExactMinimum.Completion

/-! The explicit formula is an attained squared length at any prescribed frame. -/

namespace Isoholonomic.ExactLength

open Matrix Isoholonomic.Frames
open IsoholonomicBridge IsoholonomicHomogeneous IsoholonomicSourceClass

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem candidateSq_mem_lengthSqSet (E : Matrix ι κ ℂ) (Γ : Matrix κ κ ℂ)
    (hE : Eᴴ * E = 1) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hN : Fintype.card κ < Fintype.card ι) :
    candidateSq (Fintype.card ι - Fintype.card κ) (nonunitPhases Γ) ∈
      lengthSqSet E Γ := by
  classical
  obtain ⟨m, q, horder, hq, hroots, P, P', F, F', hLoop, hgate, hlen⟩ :=
    exists_residue_phase_loop_of_gate (ι := ι) Γ hΓ hN
  have hF : (F 0)ᴴ * F 0 = 1 := hLoop.frame 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨U, hU, -, hUE⟩ := Isoholonomic.Completion.exists_unitary_between_frames
    (F 0) E hF hE hN.le
  let P₁ (t : ℝ) := U * P t * Uᴴ
  let P₁' (t : ℝ) := U * P' t * Uᴴ
  let F₁ (t : ℝ) := U * F t
  let F₁' (t : ℝ) := U * F' t
  have hLoop₁ : HorizontalLoop P₁ P₁' F₁ F₁' :=
    Isoholonomic.AmbientRotation.rotate_loop hLoop U hU
  refine ⟨P₁, P₁', F₁, F₁',
    (horizontalLoop_iff_horizontalLoopOn_one _ _ _ _).mp hLoop₁, hUE, ?_, ?_⟩
  · exact (Isoholonomic.AmbientRotation.holonomy_rotate F U hU).trans hgate
  · change length (fun t => U * P' t * Uᴴ) ^ 2 = _
    rw [Isoholonomic.AmbientRotation.length_rotate P' U hU, hlen,
      nonunitPhases_of_roots Γ q horder hq hroots]
    exact residuePhaseCost_eq_candidateSq (Nat.sub_pos_of_lt hN) q horder

end Isoholonomic.ExactLength

#print axioms Isoholonomic.ExactLength.candidateSq_mem_lengthSqSet
