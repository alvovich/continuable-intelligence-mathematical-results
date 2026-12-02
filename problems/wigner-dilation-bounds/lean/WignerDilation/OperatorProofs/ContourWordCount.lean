import WignerDilation.OperatorProofs.FockStack
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open ContinuousLinearMap
open scoped InnerProductSpace

universe u

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- A single intact pair chooses one color and two independently signed actions.
A singleton chooses one color and one signed action. -/
def ContourBlockChoice (ι : Type u) : Bool → Type u :=
  fun b ↦ if b then ι × Bool × Bool else ι × Bool

instance contourBlockChoiceFintype (b : Bool) : Fintype (ContourBlockChoice ι b) := by
  cases b <;> dsimp [ContourBlockChoice] <;> infer_instance

def signedAction (i : ι) (push : Bool) : WordStackOp ι :=
  if push then .push i else .pop i

/-- The ordered operations chosen by a block. -/
def blockActions : (b : Bool) → ContourBlockChoice ι b → List (WordStackOp ι)
  | false, x => [signedAction x.1 x.2]
  | true, x => [signedAction x.1 x.2.1, signedAction x.1 x.2.2]

def ContourWordChoice (ι : Type u) : List Bool → Type u :=
  List.rec (motive := fun _ => Type u) PUnit.{u+1}
    (fun b _ prior => ContourBlockChoice ι b × prior)

instance contourWordChoiceFintype (w : List Bool) : Fintype (ContourWordChoice ι w) := by
  induction w with
  | nil => change Fintype PUnit.{u+1}; infer_instance
  | cons b w ih =>
    change Fintype (ContourBlockChoice ι b × ContourWordChoice ι w)
    let : Fintype (ContourWordChoice ι w) := ih
    infer_instance

/-- A choice of actions and colors for the entire contour, in composition order. -/
def contourWordActions : (w : List Bool) → ContourWordChoice ι w → List (WordStackOp ι) :=
  List.rec (motive := fun w => ContourWordChoice ι w → List (WordStackOp ι))
    (fun _ => []) (fun b _ prior x => blockActions b x.1 ++ prior x.2)

omit [Fintype ι] in
private theorem sum_signedAction (i : ι) :
    (∑ b : Bool, (signedAction i b).operator) = semicircular i := by
  simp [signedAction, WordStackOp.operator, semicircular]

private theorem sum_blockActions (b : Bool) :
    (∑ x : ContourBlockChoice ι b, ((blockActions b x).map WordStackOp.operator).prod) =
      contourBlock ι b := by
  cases b
  · change (∑ x : ι × Bool, ((blockActions false x).map WordStackOp.operator).prod) = _
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ b : Bool, (signedAction i b).operator * 1) = ∑ i, semicircular i
    simp only [mul_one, sum_signedAction]
  · change (∑ x : ι × Bool × Bool, ((blockActions true x).map WordStackOp.operator).prod) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    simp only [blockActions, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp_rw [← Finset.mul_sum, sum_signedAction]
    rw [← Finset.sum_mul, sum_signedAction]

/-- Expand the original operator word into the exact finite sum of push-pop choices. -/
theorem contourWord_prod_eq_sum_choices (w : List Bool) :
    (w.map (contourBlock ι)).prod =
      ∑ x : ContourWordChoice ι w, ((contourWordActions w x).map WordStackOp.operator).prod := by
  induction w with
  | nil =>
    change (1 : FockOperator ι) = ∑ _ : PUnit.{u+1}, (1 : FockOperator ι)
    simp
  | cons b w ih =>
    change contourBlock ι b * (List.map (contourBlock ι) w).prod =
      ∑ x : ContourBlockChoice ι b × ContourWordChoice ι w,
        (((blockActions b x.1 ++ contourWordActions w x.2).map WordStackOp.operator).prod)
    simp only [List.map_append, List.prod_append]
    rw [ih, ← sum_blockActions b, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]

omit [Fintype ι] in
private theorem vacuumWordBasis_inner (state : Option (List ι)) :
    ⟪(vacuumVector : WordFock ι), optionWordBasis state⟫_ℂ =
      if state = some [] then (1 : ℂ) else 0 := by
  cases state with
  | none => simp [optionWordBasis]
  | some xs =>
    rw [show (vacuumVector : WordFock ι) = lp.single 2 [] 1 by rfl, lp.inner_single_left]
    by_cases h : xs = []
    · subst xs
      simp [optionWordBasis, wordBasis, lp.single_apply]
    · simp [h, optionWordBasis, wordBasis, lp.single_apply]

/-- The vacuum coefficient is the number of returning color and stack choices. -/
theorem vacuum_contour_word_count (w : List Bool) :
    ⟪(vacuumVector : WordFock ι), (w.map (contourBlock ι)).prod vacuumVector⟫_ℂ =
      ∑ x : ContourWordChoice ι w,
        if (contourWordActions w x).foldr (fun op state ↦ state.bind op.eval) (some []) =
          some [] then (1 : ℂ) else 0 := by
  rw [contourWord_prod_eq_sum_choices]
  simp only [sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro x _
  change ⟪(vacuumVector : WordFock ι),
    ((contourWordActions w x).map WordStackOp.operator).prod (optionWordBasis (some []))⟫_ℂ = _
  rw [stackOp_word_operator_basis, vacuumWordBasis_inner]

end WignerDilation.OperatorProofs

namespace WignerDilation.OperatorProofs

open scoped InnerProductSpace

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]

/-- A returning sequence of signed choices contributes exactly one to the vacuum coefficient. -/
def ReturningContourChoice (w : List Bool) (x : ContourWordChoice ι w) : Prop :=
  (contourWordActions w x).foldr (fun op state ↦ state.bind op.eval) (some []) = some []

omit [Nonempty ι] in
theorem cast_card_returningContourChoice (w : List Bool) :
    (Nat.card {x : ContourWordChoice ι w // ReturningContourChoice w x} : ℂ) =
      ⟪(vacuumVector : WordFock ι), (w.map (contourBlock ι)).prod vacuumVector⟫_ℂ := by
  classical
  rw [vacuum_contour_word_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter (fun x : ContourWordChoice ι w ↦ ReturningContourChoice w x)) =
        Finset.univ.filter (fun x : ContourWordChoice ι w ↦
          (contourWordActions w x).foldr (fun op state ↦ state.bind op.eval) (some []) =
            some []) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  simpa using congrArg (fun s : Finset (ContourWordChoice ι w) ↦ (s.card : ℂ)) hfilter

/-- For a fixed intact-pair pattern the number of returning word choices has the sharp
free operator bound, with a factor of at most two for each unmatched dart. -/
theorem card_returningContourChoice_le (w : List Bool) (s : ℕ) (hs : w.count false ≤ s) :
    (Nat.card {x : ContourWordChoice ι w // ReturningContourChoice w x} : ℝ) ≤
      (1 + Real.sqrt (Fintype.card ι)) ^ (2 * w.count true + w.count false) *
        (2 : ℝ) ^ s := by
  have h := vacuum_contour_block_word_le (ι := ι) w
  rw [← cast_card_returningContourChoice, Complex.norm_natCast] at h
  let L := 1 + Real.sqrt (Fintype.card ι)
  have hL : 0 ≤ L := by positivity
  have hsqr : 2 * Real.sqrt (Fintype.card ι) ≤ 2 * L := by
    dsimp [L]
    linarith
  refine h.trans ?_
  change L ^ (2 * w.count true) * (2 * Real.sqrt (Fintype.card ι)) ^ w.count false ≤ _
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt (Fintype.card ι)) hsqr
    (w.count false)
  refine (mul_le_mul_of_nonneg_left hpow (pow_nonneg hL _)).trans ?_
  rw [mul_pow, mul_left_comm, ← pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs) (pow_nonneg hL _)

end WignerDilation.OperatorProofs
