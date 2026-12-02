import MetzlerReachableReduction.Reachability
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix

namespace MetzlerReachableReduction

/-- Entrywise nonnegativity, including the diagonal of a square matrix. -/
def Nonnegative {n m : Type*} (A : Matrix n m ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- Off-diagonal nonnegativity for a continuous-time generator. -/
def Metzler {n : Type*} (A : Matrix n n ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ A i j

theorem nonnegative_mul {n m p : Type*} [Fintype m]
    {A : Matrix n m ℝ} {B : Matrix m p ℝ} (hA : Nonnegative A) (hB : Nonnegative B) :
    Nonnegative (A * B) := by
  intro i j
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

theorem exists_nonnegative_shift {n : Type*} [Finite n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Metzler A) :
    ∃ c : ℝ, 0 ≤ c ∧ Nonnegative (A + c • (1 : Matrix n n ℝ)) := by
  let _ := Fintype.ofFinite n
  let c := ∑ i : n, max 0 (-(A i i))
  refine ⟨c, Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, ?_⟩
  intro i j
  change 0 ≤ A i j + c * (1 : Matrix n n ℝ) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq, mul_one]
    have h := Finset.single_le_sum (f := fun k : n ↦ max 0 (-(A k k)))
      (fun k _ ↦ le_max_left 0 (-(A k k))) (Finset.mem_univ i)
    exact neg_le_iff_add_nonneg'.mp ((le_max_right _ _).trans h)
  · simpa only [Matrix.one_apply_ne hij, mul_zero, add_zero] using hA i j hij

theorem metzler_compress {n q : Type*} [Fintype n] [DecidableEq q]
    (A : Matrix n n ℝ) (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hA : Metzler A) (hE : Nonnegative E) (hJ : Nonnegative J) (hEJ : E * J = 1) :
    Metzler (E * A * J) := by
  classical
  obtain ⟨c, _, hc⟩ := exists_nonnegative_shift A hA
  have h := nonnegative_mul (nonnegative_mul hE hc) hJ
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hEJ] at h
  intro i j hij
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
    mul_zero, add_zero] using h i j

/-- The fixed maps preserve the sign constraints for every admissible generator and I/O pair. -/
theorem perturbed_signs {n m p q : Type*} [Fintype n] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hA : Metzler A) (hB : Nonnegative B) (hC : Nonnegative C)
    (hE : Nonnegative E) (hJ : Nonnegative J) (hEJ : E * J = 1) :
    Metzler (E * A * J) ∧ Nonnegative (E * B) ∧ Nonnegative (C * J) :=
  ⟨metzler_compress A E J hA hE hJ hEJ, nonnegative_mul hE hB, nonnegative_mul hC hJ⟩

/-- Construct the factors from the row test with the selected rows given explicitly. -/
theorem retraction_of_rows {n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq q]
    (V : Matrix n q ℝ) (s : q → n)
    (hunit : IsUnit (V.submatrix s id).det)
    (hJ : Nonnegative (V * (V.submatrix s id)⁻¹)) :
    ∃ (E : Matrix q n ℝ) (J : Matrix n q ℝ),
      Nonnegative E ∧ Nonnegative J ∧ E * J = 1 ∧
        LinearMap.range J.mulVecLin = LinearMap.range V.mulVecLin := by
  classical
  let W := V.submatrix s id
  let E := (1 : Matrix n n ℝ).submatrix s id
  let J := V * W⁻¹
  have hEV : E * V = W := by
    simpa [E, W] using Matrix.one_submatrix_mul s (Equiv.refl n) V
  have hleft : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul _ hunit
  have hright : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hE : Nonnegative E := by
    intro i j
    change 0 ≤ (1 : Matrix n n ℝ) (s i) j
    by_cases hij : s i = j
    · rw [hij, Matrix.one_apply_eq]
      exact zero_le_one
    · rw [Matrix.one_apply_ne hij]
  have hEJ : E * J = 1 := by
    change E * (V * W⁻¹) = 1
    rw [← Matrix.mul_assoc, hEV, hright]
  refine ⟨E, J, hE, hJ, hEJ, ?_⟩
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    exact ⟨W⁻¹ *ᵥ x, by simp [J]⟩
  · rintro y ⟨x, rfl⟩
    refine ⟨W *ᵥ x, ?_⟩
    simp [J, Matrix.mulVec_mulVec, hleft]

/-- A reachable nonnegative retraction is exact at the nominal data. -/
theorem positive_reachable_reduction {n m p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hA : Metzler A) (hB : Nonnegative B) (hC : Nonnegative C)
    (hE : Nonnegative E) (hJ : Nonnegative J) (hEJ : E * J = 1)
    (hR : LinearMap.range J.mulVecLin = reachable A B) :
    Metzler (E * A * J) ∧ Nonnegative (E * B) ∧ Nonnegative (C * J) ∧
    ∀ t : ℝ, C * NormedSpace.exp (t • A) * B =
      (C * J) * NormedSpace.exp (t • (E * A * J)) * (E * B) := by
  obtain ⟨hD, hF, hG⟩ := perturbed_signs A B C E J hA hB hC hE hJ hEJ
  exact ⟨hD, hF, hG, exact_reachable_reduction A B C E J hEJ hR⟩

end MetzlerReachableReduction
