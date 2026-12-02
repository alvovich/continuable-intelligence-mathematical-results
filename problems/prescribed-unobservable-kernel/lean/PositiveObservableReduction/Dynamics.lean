import PositiveObservableReduction.Generators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix
open scoped BigOperators

namespace PositiveObservableReduction

variable {R : Type*} [Field R]
variable {m n i q : Type*} [Fintype m] [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- Observability rows indexed by a time less than the state dimension and an output. -/
def observability (A : Matrix n n R) (C : Matrix m n R) :
    Matrix (Fin (Fintype.card n) × m) n R :=
  of fun a j => (C * A ^ a.1.val) a.2 j

omit [Fintype m] in
theorem mem_observability_ker_iff {A : Matrix n n R} {C : Matrix m n R} {x : n → R} :
    x ∈ LinearMap.ker (observability A C).mulVecLin ↔
      ∀ k < Fintype.card n, (C * A ^ k) *ᵥ x = 0 := by
  constructor
  · intro h k hk
    funext a
    exact congrFun (LinearMap.mem_ker.mp h) (⟨k, hk⟩, a)
  · intro h
    apply LinearMap.mem_ker.mpr
    funext a
    exact congrFun (h a.1.val a.1.isLt) a.2

/-- Cayley--Hamilton isolates the dimension-th power in the span of the earlier powers. -/
theorem top_power_eq_sum (A : Matrix n n R) :
    A ^ Fintype.card n =
      -(∑ j ∈ Finset.range (Fintype.card n), A.charpoly.coeff j • A ^ j) := by
  have h := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Matrix.charpoly_natDegree_eq_dim,
    Finset.sum_range_succ] at h
  simp only [Algebra.smul_def] at *
  have htop : A.charpoly.coeff (Fintype.card n) = 1 := by
    rw [← Matrix.charpoly_natDegree_eq_dim A, ← Polynomial.leadingCoeff]
    exact A.charpoly_monic
  rw [htop, map_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

omit [Fintype m] in
theorem mem_observability_ker_all {A : Matrix n n R} {C : Matrix m n R} {x : n → R} :
    x ∈ LinearMap.ker (observability A C).mulVecLin ↔ ∀ k, (C * A ^ k) *ᵥ x = 0 := by
  rw [mem_observability_ker_iff]
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < Fintype.card n
    · exact h k hk
    · have hk' : k = k - Fintype.card n + Fintype.card n := by omega
      conv_lhs => rw [hk', pow_add, top_power_eq_sum A]
      simp only [Matrix.mul_neg, Matrix.mul_sum, Matrix.neg_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mul_assoc C (A ^ (k - Fintype.card n)) (_ ^ _), ← pow_add]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro j hj
      rw [ih _ (by have := Finset.mem_range.mp hj; omega), smul_zero]

omit [Fintype m] in
theorem observability_ker_invariant {A : Matrix n n R} {C : Matrix m n R} {x : n → R}
    (hx : x ∈ LinearMap.ker (observability A C).mulVecLin) :
    A *ᵥ x ∈ LinearMap.ker (observability A C).mulVecLin := by
  rw [mem_observability_ker_all] at hx ⊢
  intro k
  rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
  exact hx (k + 1)

omit [Fintype m] in
theorem observability_zero_ker (C : Matrix m n R) :
    LinearMap.ker (observability (0 : Matrix n n R) C).mulVecLin =
      LinearMap.ker C.mulVecLin := by
  ext x
  rw [mem_observability_ker_all]
  constructor
  · intro h
    simpa using h 0
  · intro h k
    cases k with
    | zero => simpa using h
    | succ k => simp [zero_pow (Nat.succ_ne_zero _)]

omit [Fintype m] in
theorem reduced_intertwining {A : Matrix n n R} {C : Matrix m n R}
    {E : Matrix q n R} {J : Matrix n q R}
    (hEJ : E * J = 1)
    (hker : LinearMap.ker E.mulVecLin = LinearMap.ker (observability A C).mulVecLin) :
    (E * A * J) * E = E * A ∧ (C * J) * E = C := by
  have hEP : E * (J * E) = E := by rw [← Matrix.mul_assoc, hEJ, Matrix.one_mul]
  have hA : LinearMap.ker E.mulVecLin ≤ LinearMap.ker (E * A).mulVecLin := by
    intro x hx
    change (E * A) *ᵥ x = 0
    rw [← mulVec_mulVec]
    have hy : A *ᵥ x ∈ LinearMap.ker E.mulVecLin := by
      rw [hker] at hx ⊢
      exact observability_ker_invariant hx
    exact LinearMap.mem_ker.mp hy
  have hC : LinearMap.ker E.mulVecLin ≤ LinearMap.ker C.mulVecLin := by
    intro x hx
    rw [hker] at hx
    simpa using (mem_observability_ker_all.mp hx) 0
  exact ⟨by rw [Matrix.mul_assoc]; exact mul_of_ker_le hA hEP,
         by rw [Matrix.mul_assoc]; exact mul_of_ker_le hC hEP⟩

omit [Fintype m] in
theorem reduced_output {A : Matrix n n R} {B : Matrix n i R} {C : Matrix m n R}
    {E : Matrix q n R} {J : Matrix n q R}
    (hEJ : E * J = 1)
    (hker : LinearMap.ker E.mulVecLin = LinearMap.ker (observability A C).mulVecLin)
    (k : ℕ) :
    (C * J) * (E * A * J) ^ k * E = C * A ^ k ∧
    (C * J) * (E * A * J) ^ k * (E * B) = C * A ^ k * B := by
  obtain ⟨hA, hC⟩ := reduced_intertwining hEJ hker
  have hp (l : ℕ) : (E * A * J) ^ l * E = E * A ^ l := by
    induction l with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ l ih =>
      rw [pow_succ (E * A * J), Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  have hy : (C * J) * (E * A * J) ^ k * E = C * A ^ k := by
    rw [Matrix.mul_assoc, hp, ← Matrix.mul_assoc, hC]
  exact ⟨hy, by rw [← Matrix.mul_assoc, hy]⟩

omit [Fintype m] [Fintype q] [DecidableEq q] in
/-- Any linear state encoding from which every future output can be decoded
has dimension at least the rank of the observability matrix. -/
theorem observability_rank_le_of_all_time_decoder (A : Matrix n n R) (C : Matrix m n R)
    {Z : Type*} [AddCommGroup Z] [Module R Z] [FiniteDimensional R Z]
    (E : (n → R) →ₗ[R] Z)
    (h : ∀ k : ℕ, ∃ D : Z →ₗ[R] (m → R), D.comp E = (C * A ^ k).mulVecLin) :
    (observability A C).rank ≤ Module.finrank R Z := by
  have hker : LinearMap.ker E ≤ LinearMap.ker (observability A C).mulVecLin := by
    intro x hx
    apply mem_observability_ker_all.mpr
    intro k
    obtain ⟨D, hD⟩ := h k
    change (C * A ^ k).mulVecLin x = 0
    rw [← hD, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  rw [Matrix.rank]
  calc
    _ ≤ Module.finrank R (LinearMap.range E) := by
      have hrank := (observability A C).mulVecLin.finrank_range_add_finrank_ker
      have hE := E.finrank_range_add_finrank_ker
      have hmono := Submodule.finrank_mono hker
      omega
    _ ≤ Module.finrank R Z := (LinearMap.range E).finrank_le

omit [Fintype m] [Fintype q] [DecidableEq n] [DecidableEq q] in
theorem reduced_nonnegative [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix n n R} {B : Matrix n i R} {C : Matrix m n R}
    {E : Matrix q n R} {J : Matrix n q R}
    (hA : Nonnegative A) (hB : Nonnegative B) (hC : Nonnegative C)
    (hE : Nonnegative E) (hJ : Nonnegative J) :
    Nonnegative (E * A * J) ∧ Nonnegative (E * B) ∧ Nonnegative (C * J) :=
  ⟨nonnegative_mul (nonnegative_mul hE hA) hJ,
    nonnegative_mul hE hB, nonnegative_mul hC hJ⟩

end PositiveObservableReduction
