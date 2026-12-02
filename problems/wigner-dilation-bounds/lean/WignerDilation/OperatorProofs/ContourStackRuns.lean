import WignerDilation.OperatorProofs.FockStack

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D ι : Type*} [LinearOrder D] [DecidableEq ι]

/-- A contour has a leaf-removal proof if every dart is removed by adjacent pair deletions. -/
inductive AdjacentPairRemoval (pairing : Perm D) : List D → Prop
  | nil : AdjacentPairRemoval pairing []
  | insert {before after : List D} {x : D} (h : x < pairing x) :
      AdjacentPairRemoval pairing (before ++ after) →
        AdjacentPairRemoval pairing (before ++ x :: pairing x :: after)
  | wrap {inner : List D} {x : D} (h : x < pairing x) :
      AdjacentPairRemoval pairing inner →
        AdjacentPairRemoval pairing (x :: (inner ++ [pairing x]))

def contourAction (pairing : Perm D) (color : D → ι) (x : D) : WordStackOp ι :=
  if x < pairing x then .pop (color x) else .push (color x)

private theorem pop_push_eval (i : ι) (s : Option (List ι)) :
    (s.bind (WordStackOp.push i).eval).bind (WordStackOp.pop i).eval = s := by
  cases s <;> simp [WordStackOp.eval]

private theorem contour_pair_eval {pairing : Perm D} (hi : Function.Involutive pairing)
    (color : D → ι) (hc : ∀ x, color (pairing x) = color x) {x : D} (hx : x < pairing x)
    (s : Option (List ι)) :
    (s.bind (contourAction pairing color (pairing x)).eval).bind
      (contourAction pairing color x).eval = s := by
  simp only [contourAction, if_pos hx, hi x, if_neg (not_lt.mpr hx.le), hc]
  exact pop_push_eval (color x) s

/-- Each colored leaf-removal contour maps to a valid Fock stack run. -/
theorem adjacentPairRemoval_eval {pairing : Perm D} {darts : List D}
    (h : AdjacentPairRemoval pairing darts) (hi : Function.Involutive pairing)
    (color : D → ι) (hc : ∀ x, color (pairing x) = color x)
    (s : Option (List ι)) :
    (darts.map (contourAction pairing color)).foldr (fun op state ↦ state.bind op.eval) s = s := by
  induction h generalizing s with
  | nil => rfl
  | @insert before after x hx h ih =>
    simp only [List.map_append, List.map_cons, List.foldr_append, List.foldr_cons] at ih ⊢
    rw [contour_pair_eval hi color hc hx, ih]
  | @wrap inner x hx h ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldr_append, List.foldr_cons,
      List.foldr_nil]
    rw [ih, contour_pair_eval hi color hc hx]

end WignerDilation.OperatorProofs
