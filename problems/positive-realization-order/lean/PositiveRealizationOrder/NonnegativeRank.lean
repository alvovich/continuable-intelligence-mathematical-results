import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Attained nonnegative matrix rank and the ordinary rank bound -/

namespace PositiveRealizationOrder.NonnegativeRank
noncomputable section
open Matrix
open scoped NNReal

variable {R C : Type*}

/-- Exactly a sum of nonnegative rank-one outer products; no support is discarded. -/
def Factorizes (M : Matrix R C ℝ≥0) (n : ℕ) : Prop :=
  ∃ u : Fin n → R → ℝ≥0, ∃ v : Fin n → C → ℝ≥0,
    ∀ r c, M r c = ∑ i, u i r * v i c

variable [Finite R]

/-- Every finite nonnegative matrix has its literal row decomposition. -/
theorem factorization_exists (M : Matrix R C ℝ≥0) : ∃ n, Factorizes M n := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let e := Fintype.equivFin R
  refine ⟨Fintype.card R, (fun i r => if e r = i then 1 else 0),
    (fun i c => M (e.symm i) c), ?_⟩
  intro r c
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Equiv.symm_apply_apply]

open Classical in
/-- The least number of nonnegative outer products; finite attainment is proved above. -/
def rank (M : Matrix R C ℝ≥0) : ℕ := Nat.find (factorization_exists M)

/-- The minimum is attained, including zero and empty matrices. -/
theorem rank_attained (M : Matrix R C ℝ≥0) : Factorizes M (rank M) := by
  classical
  exact Nat.find_spec (factorization_exists M)

/-- Every explicit nonnegative decomposition bounds the exact minimum. -/
theorem rank_le_of_factorizes {M : Matrix R C ℝ≥0} {n : ℕ} (h : Factorizes M n) : rank M ≤ n := by
  classical
  exact Nat.find_min' (factorization_exists M) h

/-- Every ordinary real rank lower bound is a valid nonnegative-rank lower bound. -/
theorem real_rank_le [Fintype C] (M : Matrix R C ℝ≥0) :
    Matrix.rank (M.map (fun x : ℝ≥0 => (x : ℝ))) ≤ rank M := by
  classical
  let : Fintype R := Fintype.ofFinite R
  obtain ⟨u, v, h⟩ := rank_attained M
  let U : Matrix R (Fin (rank M)) ℝ := fun r i => u i r
  let V : Matrix (Fin (rank M)) C ℝ := fun i c => v i c
  have he : M.map (fun x : ℝ≥0 => (x : ℝ)) = U * V := by
    ext r c
    change (M r c : ℝ) = ∑ i, (u i r : ℝ) * (v i c : ℝ)
    rw [h, NNReal.coe_sum]
    simp only [NNReal.coe_mul]
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)

end

end PositiveRealizationOrder.NonnegativeRank
