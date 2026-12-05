import BCMPK7.Statement
import BCMPK7.K2.Basic

/-!
# The winning sets of `H_s` are Borel

`W1` is full and `W2` is empty. `W3` ("the highest child direction that occurs infinitely often
is even", p. 30) is the finite union over even directions `j` of the sets "`j` occurs infinitely
often and every direction above `j` occurs finitely often".
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP BCMPK2

theorem gsW3_eq (s : ℕ) :
    GsW3 s = ⋃ j : Fin (2 * s), ⋃ (_ : Even (j.val + 1)),
      ({b | InfOften b j} ∩ ⋂ c : Fin (2 * s), ({b | InfOften b c}ᶜ ∪ {_b | c ≤ j})) := by
  ext b
  simp only [GsW3, IsMaxInfOften, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, exists_prop]
  constructor
  · rintro ⟨j, ⟨hj, hmax⟩, he⟩
    exact ⟨j, he, hj, fun c => (em (InfOften b c)).elim (fun h => Or.inr (hmax c h)) Or.inl⟩
  · rintro ⟨j, he, hj, hmax⟩
    exact ⟨j, ⟨hj, fun c hc => (hmax c).resolve_left (not_not.mpr hc)⟩, he⟩

theorem isBorel_gsW3 (s : ℕ) : IsBorelBranchSet (GsW3 s) := by
  let := branchBorel (Fin (2 * s))
  rw [gsW3_eq]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  refine (isBorelBranchSet_infOften j).inter (MeasurableSet.iInter fun c => ?_)
  exact (isBorelBranchSet_infOften c).compl.union (MeasurableSet.const _)

/-- The three sets `W1 = 2^ω`, `W2 = ∅`, `W3` of `H_s` are Borel. -/
theorem isBorel (s : ℕ) (hs : 0 < s) : (Hs s hs).IsBorel := by
  intro i
  fin_cases i
  · exact @MeasurableSet.univ _ (branchBorel _)
  · exact @MeasurableSet.empty _ (branchBorel _)
  · exact isBorel_gsW3 s

end BCMPK7
