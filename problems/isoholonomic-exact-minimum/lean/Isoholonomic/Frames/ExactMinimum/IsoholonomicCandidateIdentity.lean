import Isoholonomic.Frames.ExactMinimum.ExactLengthStatement
import Isoholonomic.Frames.ExactMinimum.IsoholonomicRoundRobinWitness
import Isoholonomic.Frames.ExactMinimum.ResiduePairSums

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open scoped BigOperators
open Isoholonomic.ExactLength Isoholonomic.ResiduePairSums

noncomputable section

/-- The residue-chain witness realizes the stated explicit dimension-dependent formula. -/
theorem residuePhaseCost_eq_candidateSq {m d : ℕ} (hd : 0 < d) (q : Fin m → ℝ)
    (hq : Monotone q) : residuePhaseCost q d = candidateSq d (List.ofFn q) := by
  let e : Fin m ≃o Fin (List.ofFn q).length :=
    Fin.castOrderIso (List.length_ofFn (f := q)).symm
  have hval (i : Fin m) : (e i).val = i.val := rfl
  have hget (i : Fin m) : (List.ofFn q)[e i] = q i := by
    change (List.ofFn q)[(e i).val] = q i
    rw [List.getElem_ofFn]
    congr 1
  have hdiag : (∑ i : Fin m, q i * (1 - q i)) =
      ∑ i : Fin (List.ofFn q).length, (List.ofFn q)[i] * (1 - (List.ofFn q)[i]) := by
    apply Fintype.sum_equiv e.toEquiv
    intro i
    change q i * (1 - q i) = (List.ofFn q)[e i] * (1 - (List.ofFn q)[e i])
    rw [hget]
  have hpairs : (∑ i : Fin m, ∑ j : Fin m,
      if i < j ∧ i.val % d = j.val % d then q i * (1 - q j) else 0) =
      ∑ i : Fin (List.ofFn q).length, ∑ j : Fin (List.ofFn q).length,
        if i < j ∧ i.val % d = j.val % d then
          (List.ofFn q)[i] * (1 - (List.ofFn q)[j]) else 0 := by
    apply Fintype.sum_equiv e.toEquiv
    intro i
    apply Fintype.sum_equiv e.toEquiv
    intro j
    change (if i < j ∧ i.val % d = j.val % d then q i * (1 - q j) else 0) =
      if e i < e j ∧ (e i).val % d = (e j).val % d then
        (List.ofFn q)[e i] * (1 - (List.ofFn q)[e j]) else 0
    simp only [e.lt_iff_lt, hval, hget]
  rw [residuePhaseCost, ← Finset.mul_sum, sum_symmetricPhaseCost_chainPhases hd q hq,
    candidateSq, hdiag, hpairs]
  ring

end
end Isoholonomic.Frames.IsoholonomicHomogeneous

open Isoholonomic.Frames in
#print axioms IsoholonomicHomogeneous.residuePhaseCost_eq_candidateSq
