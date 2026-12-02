import WignerDilation.OperatorProofs.FockAdjacentReturn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open ContinuousLinearMap
open scoped BigOperators InnerProductSpace

variable {I : Type*} [DecidableEq I]

private theorem prod_add_eq_sum_boolean_words {R : Type*} [Semiring R] {p : ℕ}
    (A B : Fin p → R) :
    (List.ofFn fun j ↦ A j + B j).prod =
      ∑ s : Fin p → Bool, (List.ofFn fun j ↦ if s j then B j else A j).prod := by
  classical
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j ↦ A j.succ) (fun j ↦ B j.succ)]
    conv_rhs =>
      rw [← (Fin.consEquiv (fun _ : Fin (p + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
    rw [add_mul, Fintype.sum_bool]
    simp only [Finset.mul_sum, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      Fin.consEquiv_apply, Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

/-- The two contributions to a literal semicircular generator. True records annihilation. -/
def signedFockStackOp {m : ℕ} (c : Fin m → I) (s : Fin m → Bool) (j : Fin m) :
    WordStackOp I :=
  if s j then .pop (c j) else .push (c j)

/-- Complex vacuum expectation of the given ordered semicircular word. -/
noncomputable def fockWordVacuum {m : ℕ} (c : Fin m → I) : ℂ :=
  ⟪vacuumVector, ((List.ofFn fun j ↦ semicircular (c j)).prod) vacuumVector⟫_ℂ

private theorem inner_optionWordBasis_vacuum (s : Option (List I)) :
    ⟪(vacuumVector : WordFock I), optionWordBasis s⟫_ℂ =
      if s = some [] then (1 : ℂ) else 0 := by
  cases s with
  | none => simp [optionWordBasis]
  | some w =>
    cases w with
    | nil =>
      change ⟪(vacuumVector : WordFock I), vacuumVector⟫_ℂ = _
      simp only [inner_self_eq_norm_sq_to_K, norm_vacuumVector, one_pow, if_true,
        RCLike.ofReal_one]
    | cons i w =>
      unfold vacuumVector optionWordBasis wordBasis
      simp [lp.inner_single_left, lp.single_apply]

/-- The free vacuum moment counts exactly the color-compatible returning stack words. -/
theorem fockWordVacuum_eq_sum_returning {m : ℕ} (c : Fin m → I) :
    fockWordVacuum c = ∑ s : Fin m → Bool,
      if fockStackRun (signedFockStackOp c s) (List.finRange m) (some []) = some [] then
        (1 : ℂ) else 0 := by
  classical
  unfold fockWordVacuum
  simp only [semicircular]
  rw [prod_add_eq_sum_boolean_words]
  simp only [_root_.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro s _
  let o := signedFockStackOp c s
  have hO (j : Fin m) : (if s j then star (creation (c j)) else creation (c j)) =
      (o j).operator := by
    by_cases h : s j <;> simp [o, signedFockStackOp, h, WordStackOp.operator]
  simp_rw [hO]
  rw [show (List.ofFn fun j ↦ (o j).operator) =
    ((List.finRange m).map o).map WordStackOp.operator by
      simp only [List.map_ofFn, List.finRange, Function.comp_def]]
  rw [show (vacuumVector : WordFock I) = optionWordBasis (some []) from rfl,
    stackOp_word_operator_basis]
  simp only [List.foldr_map]
  exact inner_optionWordBasis_vacuum _

end WignerDilation.OperatorProofs
