import WignerDilation.OperatorProofs.FockNorm

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open ContinuousLinearMap
open scoped InnerProductSpace

variable {ι : Type*} [DecidableEq ι]

private def wordReverse : List ι ≃ List ι :=
  Function.Involutive.toPerm List.reverse List.reverse_reverse

omit [DecidableEq ι] in
private theorem wordReverse_apply (w : List ι) : wordReverse w = w.reverse := rfl

private noncomputable def reverseWordVector (x : WordFock ι) : WordFock ι :=
  ⟨fun w ↦ x w.reverse, by
    apply memℓp_gen
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    exact (wordReverse.summable_iff).mpr ((lp.memℓp x).summable hp)⟩

private noncomputable def reverseWordIsometry : WordFock ι →ₗᵢ[ℂ] WordFock ι where
  toFun := reverseWordVector
  map_add' x y := by
    apply lp.ext
    funext w
    rfl
  map_smul' r x := by
    apply lp.ext
    funext w
    rfl
  norm_map' x := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have he : ‖reverseWordVector x‖ ^ (2 : ENNReal).toReal =
        ‖x‖ ^ (2 : ENNReal).toReal := by
      rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
      exact wordReverse.tsum_eq (fun w ↦ ‖x w‖ ^ (2 : ENNReal).toReal)
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) he

/-- Word reversal as a bounded complex-linear transformation. -/
noncomputable def reverseWords : FockOperator ι := reverseWordIsometry.toContinuousLinearMap

omit [DecidableEq ι] in
theorem reverseWords_apply (x : WordFock ι) (w : List ι) :
    reverseWords x w = x w.reverse := rfl

/-- Right creation plus right annihilation, obtained by word reversal. -/
noncomputable def rightSemicircular (i : ι) : FockOperator ι :=
  reverseWords * semicircular i * reverseWords

theorem semicircular_nil (i : ι) (x : WordFock ι) :
    semicircular i x [] = x [i] := by
  change (creation i) x [] + (creation i).adjoint x [] = _
  rw [creation_adjoint_apply]
  change 0 + x [i] = _
  rw [zero_add]

theorem semicircular_cons (i j : ι) (x : WordFock ι) (w : List ι) :
    semicircular i x (j :: w) = (if j = i then x w else 0) + x (i :: j :: w) := by
  change (creation i) x (j :: w) + (creation i).adjoint x (j :: w) = _
  rw [creation_adjoint_apply]
  rfl

theorem rightSemicircular_nil (i : ι) (x : WordFock ι) :
    rightSemicircular i x [] = x [i] := by
  change reverseWords (semicircular i (reverseWords x)) [] = _
  rw [reverseWords_apply, List.reverse_nil, semicircular_nil, reverseWords_apply]
  rfl

theorem rightSemicircular_append (i j : ι) (x : WordFock ι) (w : List ι) :
    rightSemicircular i x (w ++ [j]) = (if j = i then x w else 0) + x (w ++ [j, i]) := by
  change reverseWords (semicircular i (reverseWords x)) (w ++ [j]) = _
  rw [reverseWords_apply, List.reverse_append]
  change semicircular i (reverseWords x) (j :: w.reverse) = _
  rw [semicircular_cons, reverseWords_apply, List.reverse_reverse,
    reverseWords_apply, List.reverse_cons, List.reverse_cons, List.reverse_reverse]
  simp

/-- The left and right semicircular families commute, including on the
vacuum where their mixed creation-annihilation commutators cancel. -/
theorem semicircular_commutes_right (i j : ι) :
    semicircular i * rightSemicircular j = rightSemicircular j * semicircular i := by
  ext x w
  change semicircular i (rightSemicircular j x) w =
    rightSemicircular j (semicircular i x) w
  cases w with
  | nil =>
    rw [semicircular_nil, rightSemicircular_nil]
    have h := rightSemicircular_append j i x []
    simp only [List.nil_append] at h
    rw [h, semicircular_cons]
    by_cases he : i = j <;> simp [he, eq_comm]
  | cons k w =>
    induction w using List.reverseRecOn with
    | nil =>
      rw [semicircular_cons, rightSemicircular_nil]
      have h₁ := rightSemicircular_append j k x [i]
      have h₂ := rightSemicircular_append j k (semicircular i x) []
      simp only [List.cons_append, List.nil_append] at h₁ h₂
      rw [h₁, h₂, semicircular_nil, semicircular_cons]
      split_ifs <;> simp_all
    | append_singleton w l _ =>
      rw [semicircular_cons, rightSemicircular_append]
      rw [show i :: k :: (w ++ [l]) = (i :: k :: w) ++ [l] from rfl]
      rw [rightSemicircular_append]
      rw [show k :: (w ++ [l]) = (k :: w) ++ [l] from rfl, rightSemicircular_append]
      rw [semicircular_cons]
      rw [show (k :: w) ++ [l, j] = k :: (w ++ [l, j]) from rfl, semicircular_cons]
      split_ifs <;> simp_all
      ring

end WignerDilation.OperatorProofs
