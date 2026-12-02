import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact masses for three tests on the unit interval

The moment equations use the two diagonal entries of a complex positive matrix.
The matrix at zero is retained as a full matrix. Finite atomic representation
with prescribed exact mass is the bridge to Borel measures in the note.
-/

open scoped ComplexOrder BigOperators

namespace ExactAtomicMasses

open Matrix

abbrev Mass := Matrix (Fin 2) (Fin 2) ℂ

/-- First diagonal entry of a positive matrix, read as a real number. -/
def a (A : Mass) : ℝ := (A 0 0).re

/-- Second diagonal entry of a positive matrix, read as a real number. -/
def d (A : Mass) : ℝ := (A 1 1).re

/-- The diagonal matrix with entries `x,y`. -/
noncomputable def diag (x y : ℝ) : Mass := Matrix.diagonal ![(x : ℂ), (y : ℂ)]

@[simp] theorem a_diag (x y : ℝ) : a (diag x y) = x := by simp [a, diag]

@[simp] theorem d_diag (x y : ℝ) : d (diag x y) = y := by simp [d, diag]

/-- Nonnegative diagonal entries define a positive matrix. -/
theorem diag_posSemidef {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (diag x y).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i
  · exact RCLike.nonneg_iff.mpr ⟨by simpa using hx, by simp⟩
  · exact RCLike.nonneg_iff.mpr ⟨by simpa using hy, by simp⟩

/-- The first diagonal entry of a positive matrix is nonnegative. -/
theorem a_nonneg {A : Mass} (h : A.PosSemidef) : 0 ≤ a A :=
  (RCLike.nonneg_iff.mp (h.diag_nonneg (i := 0))).1

/-- The second diagonal entry of a positive matrix is nonnegative. -/
theorem d_nonneg {A : Mass} (h : A.PosSemidef) : 0 ≤ d A :=
  (RCLike.nonneg_iff.mp (h.diag_nonneg (i := 1))).1

/-- A positive matrix with vanishing second diagonal is supported on the first line. -/
theorem eq_diag_of_d_eq_zero {A : Mass} (hA : A.PosSemidef) (hd : d A = 0) :
    A = diag (a A) 0 := by
  let e : Fin 2 → ℂ := Pi.single 1 1
  have h₀ : A 1 1 = 0 := by
    apply Complex.ext
    · exact hd
    · exact (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := 1))).2
  have he : star e ⬝ᵥ (A *ᵥ e) = 0 := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, h₀]
  have hm := (hA.dotProduct_mulVec_zero_iff e).mp he
  have h₁ : A 0 1 = 0 := by
    have h := congrFun hm 0
    simpa [e, Matrix.mulVec, Fin.sum_univ_two, Pi.single_apply] using h
  have h₂ : A 1 0 = 0 := by
    have h := congrFun (congrFun hA.isHermitian.eq 1) 0
    simpa [Matrix.conjTranspose_apply, h₁] using h.symm
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext
    · simp [a, diag]
    · simpa [diag] using (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := 0))).2
  · simpa [diag] using h₁
  · simpa [diag] using h₂
  · simpa [diag] using h₀

/-- A finite family with one prescribed mass at zero and positive locations for the remaining
atoms. Repeated off-zero locations are allowed. -/
def ExactMass (A : Mass) : Prop :=
  A.PosSemidef ∧ ∃ (n : ℕ) (x : Fin n → ℝ) (B : Fin n → Mass),
    (∀ i, 0 < x i ∧ x i ≤ 1 ∧ (B i).PosSemidef) ∧
    a A + d A + (∑ i, (a (B i) + d (B i))) = 1 ∧
    d A + (∑ i, (d (B i) - x i * a (B i))) = 0 ∧
    (∑ i, x i * d (B i)) = 0

/-- The exact positive matrix masses at zero are a half-open slice with one endpoint restored. -/
theorem exactMass_iff (A : Mass) :
    ExactMass A ↔ A.PosSemidef ∧ (A = diag 1 0 ∨ 0 < d A ∧ a A + 2 * d A ≤ 1) := by
  constructor
  · rintro ⟨hA, n, x, B, hB, htotal, hbalance, hzero⟩
    have hdB : ∀ i, d (B i) = 0 := by
      intro i
      have hi : x i * d (B i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ mul_nonneg (hB j).1.le (d_nonneg (hB j).2.2))).mp hzero i
          (Finset.mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_left (hB i).1.ne'
    have hm : a A + d A + ∑ i, a (B i) = 1 := by simpa [hdB] using htotal
    have hd : d A = ∑ i, x i * a (B i) := by
      simp only [hdB, zero_sub, Finset.sum_neg_distrib, add_neg_eq_zero] at hbalance
      exact hbalance
    have hs : (∑ i, x i * a (B i)) ≤ ∑ i, a (B i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonneg_right (hB i).2.1 (a_nonneg (hB i).2.2)
    refine ⟨hA, ?_⟩
    by_cases hdp : 0 < d A
    · exact Or.inr ⟨hdp, by linarith⟩
    · have hdz : d A = 0 := le_antisymm (le_of_not_gt hdp) (d_nonneg hA)
      have haB : ∀ i, a (B i) = 0 := by
        intro i
        have hsum : (∑ i, x i * a (B i)) = 0 := hd.symm.trans hdz
        have hi := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ mul_nonneg (hB j).1.le (a_nonneg (hB j).2.2))).mp hsum i
          (Finset.mem_univ i)
        exact (mul_eq_zero.mp hi).resolve_left (hB i).1.ne'
      have ha : a A = 1 := by simpa [hdz, haB] using hm
      exact Or.inl (by rw [eq_diag_of_d_eq_zero hA hdz, ha])
  · rintro ⟨hA, h | ⟨hd, hbound⟩⟩
    · subst A
      refine ⟨hA, 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩ <;> simp
    · let l : ℝ := 1 - a A - d A
      have hdl : d A ≤ l := by dsimp [l]; linarith
      have hl : 0 < l := hd.trans_le hdl
      refine ⟨hA, 1, fun _ ↦ d A / l, fun _ ↦ diag l 0,
        fun _ ↦ ⟨div_pos hd hl, (div_le_one hl).2 hdl, diag_posSemidef hl.le le_rfl⟩,
        ?_, ?_, ?_⟩
      · simp [l]
      · simp [div_mul_cancel₀ _ hl.ne']
      · simp

end ExactAtomicMasses
