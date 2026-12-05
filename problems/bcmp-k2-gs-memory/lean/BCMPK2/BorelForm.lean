import BCMPK2.Borel

/-!
# The formulas of Lemma `lem:borel` of the note

* `infOften_eq_iInter_iUnion`: the set `I_d` of branches in which `d` occurs infinitely often is
  `⋂ N, ⋃ n ≥ N, {b | b n = d}`, a countable intersection of countable unions of cylinders.
* `gsW3_eq_iUnion_even`: `W_3 = ⋃_{j even} (I_j ∩ ⋂_{k > j} (C^ω \ I_k))`. The index
  `j : Fin (2 * s)` is the direction `c_{j.val+1}`, so "`j` even" is `Even (j.val + 1)`, and the
  order of indices is the order of directions.
* `isBorel_gsW3_of_forms`: `W_3` is Borel, read off the two formulas above.
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

/-- `I_d = ⋂ N, ⋃ n ≥ N, {b | b n = d}`. -/
theorem infOften_eq_iInter_iUnion {D : Type} (d : D) :
    {b : Branch D | InfOften b d} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {b : Branch D | b n = d} := by
  ext b
  simp [InfOften, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]

/-- `W_3 = ⋃_{j even} (I_j ∩ ⋂_{k > j} (C^ω \ I_k))`. -/
theorem gsW3_eq_iUnion_even (s : ℕ) :
    GsW3 s = ⋃ j : Fin (2 * s), ⋃ (_ : Even (j.val + 1)),
      ({b | InfOften b j} ∩ ⋂ k : Fin (2 * s), ⋂ (_ : j < k), (Set.univ \ {b | InfOften b k})) := by
  ext b
  simp only [GsW3, IsMaxInfOften, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_sdiff, Set.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨j, ⟨hj, hmax⟩, he⟩
    exact ⟨j, he, hj, fun k hk hinf => absurd (hmax k hinf) (not_le.mpr hk)⟩
  · rintro ⟨j, he, hj, hmax⟩
    exact ⟨j, ⟨hj, fun k hk => not_lt.mp fun hlt => hmax k hlt hk⟩, he⟩

/-- `W_3` is Borel: each `I_k` is a countable intersection of countable unions of Borel cylinders,
and `W_3` is a finite union of intersections of such sets and their complements. -/
theorem isBorel_gsW3_of_forms (s : ℕ) : IsBorelBranchSet (GsW3 s) := by
  let := branchBorel (Fin (2 * s))
  have hI : ∀ k : Fin (2 * s), MeasurableSet {b : Branch (Fin (2 * s)) | InfOften b k} := by
    intro k
    rw [infOften_eq_iInter_iUnion]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => isBorelBranchSet_cylinder n k
  rw [gsW3_eq_iUnion_even]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  exact (hI j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.univ.diff (hI k))

end BCMPK2
