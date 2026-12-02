import DoubleTreeMinors.TreeBags
import Mathlib.Data.DFinsupp.WellFounded

/-! # The well-founded descending-size bag count of a finite tree decomposition -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I J : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {P : SimpleGraph J}

/-- Transport an index tree by an actual graph isomorphism. -/
def reindex (D : TreeBags G T) (e : P ≃g T) : TreeBags G P where
  is_tree := e.isTree_iff.mpr D.is_tree
  bag i := D.bag (e i)
  covers v := by
    obtain ⟨i, hi⟩ := D.covers v
    exact ⟨e.symm i, by simpa using hi⟩
  edge h := by
    obtain ⟨i, hu, hv⟩ := D.edge h
    exact ⟨e.symm i, by simpa using hu, by simpa using hv⟩
  interval p hp hi hj q hq :=
    D.interval (p.map e.toHom) (hp.map e.injective) hi hj (e q)
      (by rw [Walk.support_map]; exact List.mem_map_of_mem hq)

open scoped Classical in
/-- For each possible size, count exactly the bags of that size. -/
noncomputable def fatness [Fintype I] (w : ℕ) (D : TreeBags G T) : Fin (w + 2) → ℕ :=
  fun k => Fintype.card {i : I // (D.bag i).card = k.val}

/-- Compare counts from the largest bag size downward. -/
def FatLess {w : ℕ} : (Fin (w + 2) → ℕ) → (Fin (w + 2) → ℕ) → Prop :=
  Pi.Lex (· > ·) (· < ·)

private theorem fatWellFounded (w : ℕ) : WellFounded (FatLess (w := w)) :=
  Pi.Lex.wellFounded (fun a b : Fin (w + 2) => a > b) (fun _ => Nat.lt_wfRel.wf)

theorem fatness_reindex [Fintype I] [Fintype J] (w : ℕ) (D : TreeBags G T)
    (e : P ≃g T) : (D.reindex e).fatness w = D.fatness w := by
  classical
  funext k
  refine Fintype.card_congr
    { toFun := fun i => ⟨e i.val, i.property⟩
      invFun := fun j => ⟨e.symm j.val, by
        change (D.bag (e (e.symm j.val))).card = k.val
        simpa using j.property⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.val) }

private def Fits [Fintype I] (D : TreeBags G T) (w : ℕ) : Prop :=
  ∀ i, (D.bag i).card ≤ w + 1

/-- Reindex a finite tree decomposition by a finite ordinal. -/
theorem finite_ordinal_reindex [Fintype I] (D : TreeBags G T) (w : ℕ) (fit : D.Fits w) :
    ∃ n, ∃ P : SimpleGraph (Fin n), ∃ E : TreeBags G P, E.Fits w ∧ E.fatness w = D.fatness w := by
  classical
  let f := (Fintype.equivFin I).symm
  let P := SimpleGraph.comap f T
  let e : P ≃g T := ⟨f, Iff.rfl⟩
  exact ⟨_, P, D.reindex e, fun i => fit (e i), fatness_reindex w D e⟩

private def Realized (G : SimpleGraph V) (w : ℕ) : Set (Fin (w + 2) → ℕ) :=
  {f | ∃ n, ∃ T : SimpleGraph (Fin n), ∃ D : TreeBags G T, D.Fits w ∧ D.fatness w = f}

/-- A realization of treewidth can be chosen with globally minimal bag-size counts. -/
theorem exists_min_fatness (G : SimpleGraph V) {w : ℕ} (given : HasTreewidthAtMost G w) :
    ∃ n, ∃ T : SimpleGraph (Fin n), ∃ D : TreeBags G T, D.Fits w ∧
      ∀ {I : Type*} [Fintype I] {P : SimpleGraph I} (E : TreeBags G P),
        E.Fits w → ¬ FatLess (E.fatness w) (D.fatness w) := by
  classical
  let R := Realized G w
  have nonempty : R.Nonempty := by
    obtain ⟨n, T, D, fit⟩ := given
    exact ⟨D.fatness w, n, T, D, fit, rfl⟩
  let wf := fatWellFounded w
  let min := wf.min R nonempty
  obtain ⟨n, T, D, fit, heq⟩ := wf.min_mem R nonempty
  refine ⟨n, T, D, fit, ?_⟩
  intro I _ P E fitE
  obtain ⟨m, T', D', fit', changed⟩ := E.finite_ordinal_reindex w fitE
  have there : E.fatness w ∈ R := ⟨m, T', D', fit', changed⟩
  rw [heq]
  exact wf.not_lt_min R there

end DoubleTreeMinors.TreeBags
