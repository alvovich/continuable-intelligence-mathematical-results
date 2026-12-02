import WignerDilation.OperatorProofs.WickOrbitCoefficients

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D]

omit [DecidableEq D] in
private theorem a_inv {a : Perm D} (h : IsWickPair a) (x : D) : a (a x) = x := by
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using congrArg (fun f : Perm D ↦ f x) h.1

omit [DecidableEq D] in
private theorem within_pair {a : Perm D} (h : IsWickPair a) (x : D) (q : PairOrbit a)
    (hx : pairOrbit a x = q) : x = pairOrbitRep q ∨ x = a (pairOrbitRep q) := by
  obtain ⟨⟨r,b⟩, he⟩ := (wickDartEquiv h).surjective x
  have hr : pairOrbit a x = r := by
    rw [← he, wickDartEquiv_pairOrbit]
  have hrq : r = q := hr.symm.trans hx
  cases b with
  | false =>
      exact Or.inl (he.symm.trans ((wickDartEquiv_false r).trans (congrArg pairOrbitRep hrq)))
  | true => exact Or.inr (he.symm.trans ((wickDartEquiv_true r).trans
      (congrArg (fun t ↦ a (pairOrbitRep t)) hrq)))

open Classical in
private theorem pairOrbit_swap_apply {a : Perm D} (h : IsWickPair a) (x : D) (q : PairOrbit a) :
    swap (pairOrbitRep q) (a (pairOrbitRep q)) x = if pairOrbit a x = q then a x else x := by
  classical
  by_cases hq : pairOrbit a x = q
  · rw [if_pos hq]
    rcases within_pair h x q hq with hh | hh
    · rw [hh, swap_apply_left]
    · rw [hh, swap_apply_right, a_inv h]
  · rw [if_neg hq, swap_apply_of_ne_of_ne]
    · intro hh
      exact hq (hh ▸ pairOrbit_pairOrbitRep q)
    · intro hh
      exact hq (hh ▸ (pairOrbit_partner (a := a) (pairOrbitRep q)).trans
        (pairOrbit_pairOrbitRep q))

open Classical in
/-- An explicit product of disjoint pair transpositions acts as the original pairing
exactly on the listed original pair orbits. -/
theorem foldr_pairOrbit_swap_apply {a p : Perm D} (h : IsWickPair a)
    (l : List (PairOrbit a)) (hn : l.Nodup) (x : D) :
    (l.foldr (fun q r ↦ r * swap (pairOrbitRep q) (a (pairOrbitRep q))) p) x =
      if pairOrbit a x ∈ l then p (a x) else p x := by
  classical
  induction l generalizing x with
  | nil => simp
  | cons q l ih =>
    rw [List.foldr_cons, Perm.mul_apply, pairOrbit_swap_apply h]
    obtain ⟨hq,ht⟩ := List.nodup_cons.mp hn
    by_cases he : pairOrbit a x = q
    · rw [if_pos he, ih ht, pairOrbit_partner, he, if_neg hq]
      simp
    · rw [if_neg he, ih ht]
      simp [he]

end WignerDilation.OperatorProofs
