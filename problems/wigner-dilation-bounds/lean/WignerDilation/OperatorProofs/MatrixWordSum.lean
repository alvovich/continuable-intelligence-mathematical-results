import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

namespace WignerDilation.OperatorProofs

variable {R I : Type*} [Semiring R] [Fintype I]

/-- Expansion of a noncommutative power retains the order of every chosen factor. -/
theorem sum_pow_eq_sum_ofFn_prod (A : I → R) (p : ℕ) :
    (∑ i, A i) ^ p = ∑ c : Fin p → I, (List.ofFn fun j ↦ A (c j)).prod := by
  classical
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    conv_rhs =>
      rw [← (Fin.consEquiv (fun _ : Fin (p + 1) ↦ I)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    change A i * (List.ofFn fun j ↦ A (c j)).prod =
      (List.ofFn fun j ↦ A ((@Fin.cons p (fun _ ↦ I) i c) j)).prod
    rw [List.ofFn_succ, List.prod_cons]
    simp

omit [Fintype I] in
private theorem prod_flatMap_double (A : I → R) (c : List I) :
    (c.flatMap (fun i ↦ [A i, A i])).prod = (c.map (fun i ↦ A i * A i)).prod := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]
    simp

/-- Expanding a power of a sum of squares yields the literal alternating two-factor word. -/
theorem squareSum_pow_eq_sum_ofFn_doubled_prod (A : I → R) (p : ℕ) :
    (∑ i, A i * A i) ^ p =
      ∑ c : Fin p → I, ((List.ofFn c).flatMap (fun i ↦ [A i, A i])).prod := by
  rw [sum_pow_eq_sum_ofFn_prod]
  apply Finset.sum_congr rfl
  intro c _
  rw [prod_flatMap_double, List.map_ofFn]
  rfl

end WignerDilation.OperatorProofs
