import TwoMoveBipartite.MaskOperations

/-! # The simultaneous deletion algorithm on adjacency lists -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

/-- Check that all successors in the right bipartition class are retained. -/
def successorOK (g : ListedGraph n) (R Z : Mask n) (v : Fin n) : Bool :=
  if R.has v then true else g.neighbors[v.1].all fun w => !R.has w || Z.has w

theorem successorOK_correct (g : ListedGraph n) (R Z : Mask n) (v : Fin n) :
    successorOK g R Z v = true ↔
      ∀ w, UpEdge g.toSimpleGraph R.selected v w → w ∈ Z.selected := by
  by_cases rv : v ∈ R.selected
  · have rv' := (Mask.mem_selected _ _).mp rv
    simp only [successorOK, rv', ite_true, true_iff]
    exact fun _ e => (e.2.1 rv).elim
  · have rv' : R.has v = false := Bool.eq_false_iff.mpr fun e => rv ((Mask.mem_selected _ _).mpr e)
    simp only [successorOK, rv', Bool.false_eq_true, if_false, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, Mask.mem_selected]
    constructor
    · intro h w e
      exact (h w e.1).resolve_left (fun he => he ((Mask.mem_selected _ _).mp e.2.2))
    · intro h w hw
      by_cases wr : w ∈ R.selected
      · apply Or.inr
        exact h w ⟨hw, rv, wr⟩
      · exact Or.inl (fun e => wr ((Mask.mem_selected _ _).mpr e))

/-- Two induced traversals and one successor scan execute exactly the original pruning round. -/
def pruneListed (g : ListedGraph n) (R H A B : Mask n) (a b : Fin n) (X : Mask n) : Mask n :=
  let cA := listedComponent g (A.union X) a
  let cB := listedComponent g (B.union X) b
  let z := H.union X
  Vector.ofFn fun v => X.has v && cA.has v && cB.has v && successorOK g R z v

theorem pruneListed_correct (g : ListedGraph n) (R H A B : Mask n) (a b : Fin n)
    (X : Mask n) :
    (pruneListed g R H A B a b X).selected =
      prune g.toSimpleGraph R.selected H.selected A.selected B.selected a b X.selected := by
  ext v
  rw [mem_prune]
  have eq : (pruneListed g R H A B a b X).has v =
      (X.has v && (listedComponent g (A.union X) a).has v &&
        (listedComponent g (B.union X) b).has v && successorOK g R (H.union X) v) :=
    by simp only [pruneListed, Mask.has, Vector.getElem_ofFn]
  rw [Mask.mem_selected, eq]
  simp only [Bool.and_eq_true, ← Mask.mem_selected, listedComponent_correct, Mask.union_selected,
    mem_component, successorOK_correct]
  tauto

/-- Iterate the pruning round the indicated number of times. -/
def pruneRounds (g : ListedGraph n) (R H A B : Mask n) (a b : Fin n) :
    ℕ → Mask n → Mask n :=
  Nat.rec id fun _ rec X => pruneListed g R H A B a b (rec X)

theorem pruneRounds_correct (g : ListedGraph n) (R H A B : Mask n) (a b : Fin n)
    (X : Mask n) (fuel : ℕ) :
    (pruneRounds g R H A B a b fuel X).selected =
      (prune g.toSimpleGraph R.selected H.selected A.selected B.selected a b)^[fuel]
        X.selected := by
  induction fuel with
  | zero => rfl
  | succ count ih =>
    change (pruneListed g R H A B a b (pruneRounds g R H A B a b count X)).selected = _
    rw [pruneListed_correct, ih, Function.iterate_succ_apply']

/-- Greatest feasible optional set, as computed by at most one round per optional vertex. -/
def survivingListed (g : ListedGraph n) (R H A B : Mask n) (a b : Fin n)
    (O : Mask n) : Mask n :=
  pruneRounds g R H A B a b O.selected.card O

theorem survivingListed_correct (g : ListedGraph n) (R H A B : Mask n) (a b : Fin n) (O : Mask n) :
    (survivingListed g R H A B a b O).selected =
      surviving g.toSimpleGraph R.selected H.selected A.selected B.selected a b O.selected := by
  exact pruneRounds_correct g R H A B a b O O.selected.card

end TwoMoveBipartite
