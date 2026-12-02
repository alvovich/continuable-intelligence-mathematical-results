import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Rotate

namespace WignerDilation.OperatorProofs

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The full sequence of vertices of a matrix multiplication term. -/
def matrixPathVertices {k : ℕ} (start finish : n) (inside : Fin k → n) : Fin (k + 2) → n :=
  Fin.cons start (Fin.snoc inside finish)

omit [Fintype n] [DecidableEq n] in
private theorem matrixPathVertices_cons {k : ℕ} (start next finish : n) (inside : Fin k → n) :
    matrixPathVertices start finish (Fin.cons next inside) =
      Fin.cons start (matrixPathVertices next finish inside) := by
  unfold matrixPathVertices
  rw [← Fin.cons_snoc_eq_snoc_cons next inside finish]

/-- Entry formula for an ordered matrix word on the actual finite indices. -/
theorem matrix_word_entry_paths {k : ℕ} (X : Fin (k + 1) → Matrix n n ℂ) (start finish : n) :
    (List.ofFn X).prod start finish =
      ∑ u : Fin k → n, ∏ e : Fin (k + 1),
        X e (matrixPathVertices start finish u e.castSucc)
          (matrixPathVertices start finish u e.succ) := by
  classical
  induction k generalizing start finish with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    simp [matrixPathVertices, Fin.snoc]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    change (∑ v : n, X 0 start v *
      ((List.ofFn fun e : Fin (k + 1) ↦ X e.succ).prod v finish)) = _
    simp_rw [ih]
    conv_rhs =>
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ n)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    change _ = ∏ e : Fin (k + 1 + 1),
      X e (matrixPathVertices start finish (Fin.cons v u) e.castSucc)
        (matrixPathVertices start finish (Fin.cons v u) e.succ)
    conv_rhs => rw [Fin.prod_univ_succ, matrixPathVertices_cons]
    simp only [Fin.cons_succ]
    congr 1

omit [Fintype n] [DecidableEq n] in
private theorem matrixPathVertices_castSucc {k : ℕ} (start finish : n) (u : Fin k → n)
    (e : Fin (k + 1)) :
    matrixPathVertices start finish u e.castSucc = (@Fin.cons k (fun _ ↦ n) start u) e := by
  induction e using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [show j.succ.castSucc = j.castSucc.succ by rfl]
    simp [matrixPathVertices]

/-- Exact cyclic trace expansion of an ordered nonempty matrix word. -/
theorem trace_matrix_word_paths {k : ℕ} (X : Fin (k + 1) → Matrix n n ℂ) :
    Matrix.trace (List.ofFn X).prod =
      ∑ u : Fin (k + 1) → n, ∏ e : Fin (k + 1),
        X e (u e) (u (finRotate (k + 1) e)) := by
  classical
  unfold Matrix.trace Matrix.diag
  simp_rw [matrix_word_entry_paths]
  conv_rhs =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun start _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  change _ = ∏ e : Fin (k + 1), X e ((@Fin.cons k (fun _ ↦ n) start u) e)
    ((@Fin.cons k (fun _ ↦ n) start u) (finRotate (k + 1) e))
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [matrixPathVertices_castSucc]
  congr 1
  unfold matrixPathVertices
  rw [Fin.cons_succ, Fin.snoc_eq_cons_rotate]

end WignerDilation.OperatorProofs
