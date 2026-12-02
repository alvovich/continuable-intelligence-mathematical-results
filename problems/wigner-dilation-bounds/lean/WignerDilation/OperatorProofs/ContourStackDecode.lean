import WignerDilation.OperatorProofs.ContourStackRuns

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [LinearOrder D]

private def decoratedRun (a : Perm D) (l : List D) : Option (List D) :=
  (l.map (contourAction a (fun x ↦ max x (a x)))).foldr
    (fun op state ↦ state.bind op.eval) (some [])

private theorem decoratedRun_cons (a : Perm D) (x : D) (l : List D) :
    decoratedRun a (x :: l) =
      (decoratedRun a l).bind (contourAction a (fun t ↦ max t (a t)) x).eval := rfl

private theorem decoratedRun_equality (a b : Perm D) (l : List D)
    (hor : ∀ x ∈ l, x < a x ↔ x < b x)
    (ha : (decoratedRun a l).isSome) (hb : (decoratedRun b l).isSome) :
    decoratedRun a l = decoratedRun b l ∧ ∀ x ∈ l, x < a x → a x = b x := by
  induction l with
  | nil =>
    exact ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons x l ih =>
    rw [decoratedRun_cons] at ha hb
    cases hsa : decoratedRun a l with
    | none => simp [hsa] at ha
    | some s =>
      cases hsb : decoratedRun b l with
      | none => simp [hsb] at hb
      | some t =>
        have hi := ih (fun y hy ↦ hor y (List.mem_cons_of_mem _ hy))
          (by simp [hsa]) (by simp [hsb])
        have hst : s = t := Option.some.inj (hsa.symm.trans (hi.1.trans hsb))
        subst t
        have horx := hor x List.mem_cons_self
        rw [decoratedRun_cons, decoratedRun_cons, hsa, hsb]
        by_cases hx : x < a x
        · have hy := horx.mp hx
          simp only [contourAction, if_pos hx, if_pos hy, max_eq_right hx.le,
            max_eq_right hy.le, Option.bind_some] at ha hb ⊢
          cases s with
          | nil => simp [WordStackOp.eval, hsa] at ha
          | cons z s =>
            have haz : a x = z := by
              by_contra h
              simp [WordStackOp.eval, h, hsa] at ha
            have hbz : b x = z := by
              by_contra h
              simp [WordStackOp.eval, h, hsb] at hb
            have hab := haz.trans hbz.symm
            refine ⟨by rw [hab], fun y hy' hyx ↦ ?_⟩
            rcases List.mem_cons.mp hy' with rfl | hy'
            · exact hab
            · exact hi.2 y hy' hyx
        · have hy : ¬ x < b x := fun h ↦ hx (horx.mpr h)
          refine ⟨?_, fun y hy' hyx ↦ ?_⟩
          · simp only [contourAction, if_neg hx, if_neg hy, max_eq_left (le_of_not_gt hx),
              max_eq_left (le_of_not_gt hy)]
          · rcases List.mem_cons.mp hy' with rfl | hy'
            · exact (hx hyx).elim
            · exact hi.2 y hy' hyx

/-- A returning contour uniquely recovers its pairing from its push and pop signs. -/
theorem adjacentPairRemoval_pairing_injective (a b : Perm D) (l : List D)
    (hall : ∀ x, x ∈ l) (ha : AdjacentPairRemoval a l) (hb : AdjacentPairRemoval b l)
    (hi : Function.Involutive a) (hj : Function.Involutive b) (hf : ∀ x, a x ≠ x)
    (hor : ∀ x, x < a x ↔ x < b x) : a = b := by
  have hA : (decoratedRun a l).isSome := by
    unfold decoratedRun
    rw [adjacentPairRemoval_eval ha hi (fun x ↦ max x (a x))
      (fun x ↦ by rw [hi x, max_comm])]
    rfl
  have hB : (decoratedRun b l).isSome := by
    unfold decoratedRun
    rw [adjacentPairRemoval_eval hb hj (fun x ↦ max x (b x))
      (fun x ↦ by rw [hj x, max_comm])]
    rfl
  have h := (decoratedRun_equality a b l (fun x _ ↦ hor x) hA hB).2
  apply Perm.ext
  intro x
  rcases lt_or_gt_of_ne (hf x).symm with hx | hx
  · exact h x (hall x) hx
  · have hx' : a x < a (a x) := by rwa [hi x]
    have e := h (a x) (hall (a x)) hx'
    rw [hi x] at e
    exact (hj (a x)).symm.trans (congrArg b e).symm

end WignerDilation.OperatorProofs
