import ArborescenceDistances.RootedCheck
import ArborescenceDistances.FlowWalk

/-! # Signed unit flow across cuts -/

namespace ArborescenceDistances

open Finset

section CutBalance
variable {A V : Type*} [DecidableEq V] (tail head : A → V)

def cutBit (X : Finset V) (u : V) : ℤ := if u ∈ X then 1 else 0

/-- Inflow minus outflow for a zero-one flow on original arc identifiers. -/
def cutBalance (U : Finset A) (X : Finset V) : ℤ :=
  ((enteringArcs tail head U X).card : ℤ) - (enteringArcs head tail U X).card

variable [DecidableEq A]

private theorem card_entering_insert {U : Finset A} {a : A} (hn : a ∉ U) (X : Finset V) :
    (enteringArcs tail head (insert a U) X).card =
      (enteringArcs tail head U X).card + if head a ∈ X ∧ tail a ∉ X then 1 else 0 := by
  have hn' : a ∉ enteringArcs tail head U X :=
    fun h => hn ((mem_enteringArcs tail head).mp h).1
  by_cases h : head a ∈ X ∧ tail a ∉ X
  · simp only [enteringArcs, filter_insert, if_pos h]
    exact card_insert_of_notMem hn'
  · simp only [enteringArcs, filter_insert, if_neg h, Nat.add_zero]

theorem cutBalance_insert {U : Finset A} {a : A} (hn : a ∉ U) (X : Finset V) :
    cutBalance tail head (insert a U) X =
      cutBalance tail head U X + (cutBit X (head a) - cutBit X (tail a)) := by
  unfold cutBalance cutBit
  rw [card_entering_insert tail head hn, card_entering_insert head tail hn]
  by_cases hh : head a ∈ X <;> by_cases ht : tail a ∈ X <;> simp [hh, ht] <;> omega

theorem cutBalance_erase {U : Finset A} {a : A} (hm : a ∈ U) (X : Finset V) :
    cutBalance tail head (U.erase a) X =
      cutBalance tail head U X + (cutBit X (tail a) - cutBit X (head a)) := by
  have e := cutBalance_insert tail head (notMem_erase a U) X
  rw [insert_erase hm] at e
  omega

end CutBalance

section Residual
variable {A V : Type*} [DecidableEq V] [LinearOrder A] (tail head : A → V)

/-- A residual arc reverses precisely when the identifier already carries unit flow. -/
def residualPredicate (U : Finset A) (x y : V) (a : A) : Prop :=
  if a ∈ U then head a = x ∧ tail a = y else tail a = x ∧ head a = y

instance residualPredicateDecidable (U : Finset A) (x y : V) (a : A) :
    Decidable (residualPredicate tail head U x y a) := by
  unfold residualPredicate
  infer_instance

/-- Find an original residual identifier in its given explicit order. -/
def residualWitness (S U : Finset A) (x y : V) : Option A :=
  S.sort.find? (fun a => decide (residualPredicate tail head U x y a))

/-- The residual graph retains both forward and reversed original identifiers. -/
def residualEdge (S U : Finset A) (x y : V) : Bool :=
  (residualWitness tail head S U x y).isSome

theorem residualWitness_correct {S U : Finset A} {x y : V} {a : A}
    (h : residualWitness tail head S U x y = some a) :
    a ∈ S ∧ residualPredicate tail head U x y a := by
  unfold residualWitness at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some (p := fun e => decide (residualPredicate tail head U x y e)) h
  exact ⟨(mem_sort (r := (· ≤ ·))).mp hm, of_decide_eq_true hp⟩

theorem residualEdge_correct {S U : Finset A} {x y : V} :
    residualEdge tail head S U x y = true ↔ ∃ a ∈ S, residualPredicate tail head U x y a := by
  unfold residualEdge
  cases e : residualWitness tail head S U x y with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨a, ha, hr⟩
    exact List.find?_eq_none.mp e a ((mem_sort (r := (· ≤ ·))).mpr ha) (decide_eq_true hr)
  | some a =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨a, residualWitness_correct tail head e⟩

/-- Flip the arcs of a vertex-simple residual route, working backwards.
Residual directions refer to the original flow throughout. -/
def augmentAlong (S U : Finset A) : List V → Option (Finset A) :=
  List.rec (some U) fun x rest rec =>
    match rest with
    | [] => some U
    | y :: _ =>
      rec.bind fun W =>
        (residualWitness tail head S U x y).map fun a =>
          if a ∈ U then W.erase a else insert a W

theorem augmentAlong_cons_cons (S U : Finset A) (x y : V) (xs : List V) :
    augmentAlong tail head S U (x :: y :: xs) =
      (augmentAlong tail head S U (y :: xs)).bind (fun W =>
        (residualWitness tail head S U x y).map fun a =>
          if a ∈ U then W.erase a else insert a W) := rfl

end Residual
end ArborescenceDistances
