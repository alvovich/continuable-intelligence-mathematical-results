import WignerDilation.OperatorProofs.FockContourBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open ContinuousLinearMap
open scoped InnerProductSpace

variable {ι : Type*} [DecidableEq ι]

/-- Creation and annihilation act on an ordered word by a compatible push or pop. -/
inductive WordStackOp (ι : Type*) where
  | push : ι → WordStackOp ι
  | pop : ι → WordStackOp ι
  deriving DecidableEq

def WordStackOp.eval (e : WordStackOp ι) (w : List ι) : Option (List ι) :=
  match e with
  | .push i => some (i :: w)
  | .pop i => match w with
    | [] => none
    | j :: u => if i = j then some u else none

noncomputable def WordStackOp.operator (e : WordStackOp ι) : FockOperator ι :=
  match e with
  | .push i => creation i
  | .pop i => star (creation i)

noncomputable def wordBasis (w : List ι) : WordFock ι := lp.single 2 w 1

noncomputable def optionWordBasis (s : Option (List ι)) : WordFock ι :=
  s.elim 0 wordBasis

theorem creation_wordBasis (i : ι) (w : List ι) :
    creation i (wordBasis w) = wordBasis (i :: w) := by
  apply lp.ext
  funext v
  cases v with
  | nil =>
    rw [creation_apply]
    change 0 = (wordBasis (i :: w)) []
    simp [wordBasis, lp.single_apply]
  | cons j v =>
    rw [creation_apply]
    change (if j = i then (wordBasis w) v else 0) = (wordBasis (i :: w)) (j :: v)
    by_cases h : j = i <;> simp [h, wordBasis, lp.single_apply, Pi.single_apply]

theorem annihilation_wordBasis (i : ι) (w : List ι) :
    star (creation i) (wordBasis w) = optionWordBasis ((WordStackOp.pop i).eval w) := by
  apply lp.ext
  funext v
  change (creation i).adjoint (wordBasis w) v = _
  rw [creation_adjoint_apply]
  cases w with
  | nil =>
    simp [wordBasis, lp.single_apply, optionWordBasis, WordStackOp.eval]
  | cons j w =>
    by_cases h : i = j <;>
      simp [h, wordBasis, lp.single_apply, Pi.single_apply, optionWordBasis, WordStackOp.eval]

theorem stackOp_operator_basis (e : WordStackOp ι) (s : Option (List ι)) :
    e.operator (optionWordBasis s) = optionWordBasis (s.bind e.eval) := by
  cases s with
  | none => simp [optionWordBasis]
  | some w =>
    cases e with
    | push i => exact creation_wordBasis i w
    | pop i => exact annihilation_wordBasis i w

/-- An operator word acts on a basis vector by executing its ordered stack operations. -/
theorem stackOp_word_operator_basis (ops : List (WordStackOp ι)) (s : Option (List ι)) :
    (ops.map WordStackOp.operator).prod (optionWordBasis s) =
      optionWordBasis (ops.foldr (fun op state ↦ state.bind op.eval) s) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    rw [List.map_cons, List.prod_cons, List.foldr_cons]
    change op.operator ((ops.map WordStackOp.operator).prod (optionWordBasis s)) = _
    rw [ih, stackOp_operator_basis]

end WignerDilation.OperatorProofs
