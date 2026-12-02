import WignerDilation.OperatorProofs.ContourWordCount
import WignerDilation.OperatorProofs.ContourStackDecode

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

universe u v

variable {D : Type v} {ι : Type u}

/-- Partition the contour into known consecutive color pairs and unmatched darts. -/
inductive ContourBlock (D : Type v) where
  | single (x : D)
  | pair (x y : D)

def ContourBlock.darts : ContourBlock D → List D
  | .single x => [x]
  | .pair x y => [x,y]

def ContourBlock.isPair : ContourBlock D → Bool
  | .single _ => false
  | .pair .. => true

def ContourBlock.sharedColor (color : D → ι) : ContourBlock D → Prop
  | .single _ => True
  | .pair x y => color x = color y

theorem length_contourBlockDarts (blocks : List (ContourBlock D)) :
    (blocks.flatMap ContourBlock.darts).length =
      2 * (blocks.map ContourBlock.isPair).count true +
        (blocks.map ContourBlock.isPair).count false := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    cases b <;> simp [ContourBlock.darts, ContourBlock.isPair, ih] <;> omega

def contourPatternChoice (blocks : List (ContourBlock D)) (color : D → ι) (push : D → Bool) :
    ContourWordChoice ι (blocks.map ContourBlock.isPair) :=
  List.rec (motive := fun bs => ContourWordChoice ι (bs.map ContourBlock.isPair)) PUnit.unit
    (fun b _ prior => by
      cases b with
      | single x => exact ((color x, push x), prior)
      | pair x y => exact ((color x, push x, push y), prior)) blocks

theorem contourPatternChoice_actions (blocks : List (ContourBlock D))
    (color : D → ι) (push : D → Bool)
    (h : ∀ b ∈ blocks, b.sharedColor color) :
    contourWordActions (blocks.map ContourBlock.isPair) (contourPatternChoice blocks color push) =
      (blocks.flatMap ContourBlock.darts).map (fun x ↦ signedAction (color x) (push x)) := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    have hb := h b List.mem_cons_self
    have hr := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    cases b with
    | single x =>
      change signedAction (color x) (push x) ::
          contourWordActions (rest.map ContourBlock.isPair) (contourPatternChoice rest color push) =
        signedAction (color x) (push x) ::
          (rest.flatMap ContourBlock.darts).map (fun z ↦ signedAction (color z) (push z))
      rw [hr]
    | pair x y =>
      change color x = color y at hb
      change signedAction (color x) (push x) :: signedAction (color x) (push y) ::
          contourWordActions (rest.map ContourBlock.isPair) (contourPatternChoice rest color push) =
        signedAction (color x) (push x) :: signedAction (color y) (push y) ::
          (rest.flatMap ContourBlock.darts).map (fun z ↦ signedAction (color z) (push z))
      rw [hr, ← hb]

theorem signedAction_injective : Function.Injective (fun x : ι × Bool ↦ signedAction x.1 x.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp_all [signedAction]

variable [LinearOrder D] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contourAction_eq_signedAction (a : Perm D) (color : D → ι) (x : D) :
    contourAction a color x = signedAction (color x) (decide (¬ x < a x)) := by
  by_cases h : x < a x <;> simp [contourAction, signedAction, h]

/-- Encoding a colored leaf-removal proof into its prescribed color-block pattern returns
to the vacuum in the corresponding Fock operator word. -/
theorem contourPatternChoice_returning (blocks : List (ContourBlock D)) (a : Perm D)
    (hrem : AdjacentPairRemoval a (blocks.flatMap ContourBlock.darts))
    (ha : Function.Involutive a) (color : D → ι)
    (hcol : ∀ x, color (a x) = color x) (hb : ∀ b ∈ blocks, b.sharedColor color) :
    ReturningContourChoice (blocks.map ContourBlock.isPair)
      (contourPatternChoice blocks color (fun x ↦ decide (¬ x < a x))) := by
  unfold ReturningContourChoice
  rw [contourPatternChoice_actions blocks color _ hb]
  have hfun : (fun x ↦ signedAction (color x) (decide (¬ x < a x))) = contourAction a color :=
    funext fun x ↦ (contourAction_eq_signedAction a color x).symm
  rw [hfun]
  exact adjacentPairRemoval_eval hrem ha color hcol (some [])

omit [DecidableEq ι] in
/-- The returning signs and colors determine a compatible contour pairing and coloring. -/
theorem contourPatternChoice_eq_iff (blocks : List (ContourBlock D))
    (a b : Perm D) (color color' : D → ι)
    (h_all : ∀ x, x ∈ blocks.flatMap ContourBlock.darts)
    (h_a : AdjacentPairRemoval a (blocks.flatMap ContourBlock.darts))
    (h_b : AdjacentPairRemoval b (blocks.flatMap ContourBlock.darts))
    (hi : Function.Involutive a) (hj : Function.Involutive b) (hf : ∀ x, a x ≠ x)
    (hc : ∀ x ∈ blocks, x.sharedColor color) (hc' : ∀ x ∈ blocks, x.sharedColor color') :
    contourPatternChoice blocks color (fun x ↦ decide (¬ x < a x)) =
      contourPatternChoice blocks color' (fun x ↦ decide (¬ x < b x)) ↔
      a = b ∧ color = color' := by
  constructor
  · intro he
    have h := congrArg (contourWordActions (blocks.map ContourBlock.isPair)) he
    rw [contourPatternChoice_actions blocks color _ hc,
      contourPatternChoice_actions blocks color' _ hc'] at h
    have hup (x : D) : (color x, decide (¬ x < a x)) = (color' x, decide (¬ x < b x)) :=
      signedAction_injective (List.map_inj_left.mp h x (h_all x))
    refine ⟨adjacentPairRemoval_pairing_injective a b _ h_all h_a h_b hi hj hf ?_, funext ?_⟩
    · intro x
      have hup' : ¬ x < a x ↔ ¬ x < b x := decide_eq_decide.mp (congrArg Prod.snd (hup x))
      simpa only [not_not] using not_congr hup'
    · intro x
      exact congrArg Prod.fst (hup x)
  · rintro ⟨rfl,rfl⟩
    rfl

end WignerDilation.OperatorProofs
