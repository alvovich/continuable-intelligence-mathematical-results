import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! # Scalar matrix realizations and finite Hankel certificates -/

open Matrix Polynomial
open scoped BigOperators

namespace PositiveRealizationOrder

def EntryNonneg {m n : Type*} (A : Matrix m n ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

def moment {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (k : ℕ) : ℝ :=
  c ⬝ᵥ ((A ^ k) *ᵥ b)

def Realizes {n : ℕ} (h : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) : Prop :=
  ∀ k, moment A b c k = h k

def HasPositiveOrder (h : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ),
    EntryNonneg A ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧ Realizes h A b c

def MinimalPositiveOrder (h : ℕ → ℝ) (n : ℕ) : Prop :=
  HasPositiveOrder h n ∧ ∀ m < n, ¬HasPositiveOrder h m

def hankel (h : ℕ → ℝ) (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => h (i.val + j.val)

def HasNonnegFactor {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∃ (L : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ),
    EntryNonneg L ∧ EntryNonneg R ∧ L * R = H

def leftFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i k => (c ᵥ* (A ^ i.val)) k

def rightFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun k j => ((A ^ j.val) *ᵥ b) k

theorem hankel_factor {n m l : ℕ} {h : ℕ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} (hh : Realizes h A b c) :
    leftFactor A c m * rightFactor A b l = hankel h m l := by
  ext i j
  rw [Matrix.mul_apply]
  change (c ᵥ* A ^ i.val) ⬝ᵥ (A ^ j.val *ᵥ b) = h (i.val + j.val)
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← pow_add]
  exact hh _

theorem nonneg_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : EntryNonneg A)
    (k : ℕ) : EntryNonneg (A ^ k) := by
  induction k with
  | zero =>
    intro i j
    simp [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih i p) (hA p j)

theorem hankel_nonneg_factor {n m l : ℕ} {h : ℕ → ℝ}
    (hh : HasPositiveOrder h n) : HasNonnegFactor (hankel h m l) n := by
  obtain ⟨A, b, c, hA, hb, hc, hm⟩ := hh
  refine ⟨leftFactor A c m, rightFactor A b l, ?_, ?_, hankel_factor hm⟩
  · intro i j
    change 0 ≤ ∑ p, c p * (A ^ i.val) p j
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (nonneg_pow hA i.val p j)
  · intro i j
    change 0 ≤ ∑ p, (A ^ j.val) i p * b p
    exact Finset.sum_nonneg fun p _ => mul_nonneg (nonneg_pow hA j.val i p) (hb p)

theorem order_at_least_three {n : ℕ} {h : ℕ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    (hh : Realizes h A b c) (hd : (hankel h 3 3).det ≠ 0) : 3 ≤ n := by
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [← hankel_factor (m := 3) (l := 3) hh] at hr
  simpa [hr] using
    (Matrix.rank_mul_le_left (leftFactor A c 3) (rightFactor A b 3)).trans
      (Matrix.rank_le_card_width (leftFactor A c 3))

def Rec3 (r : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ j, h (j + 3) = h (j + 2) - r ^ 2 * h (j + 1) + r ^ 2 * h j

def Rec4 (r : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ j, h (j + 4) = (1 - r ^ 2) * h (j + 3) + r ^ 2 * (1 - r ^ 2) * h (j + 1) +
    r ^ 4 * h j

theorem rec4_of_rec3 {r : ℝ} {h : ℕ → ℝ} (hh : Rec3 r h) : Rec4 r h := by
  intro j
  have h0 := hh j
  have h1 := hh (j + 1)
  change h (j + 4) = h (j + 3) - r ^ 2 * h (j + 2) + r ^ 2 * h (j + 1) at h1
  linear_combination h1 + r ^ 2 * h0

theorem rec3_unique {r : ℝ} {f g : ℕ → ℝ} (hf : Rec3 r f) (hg : Rec3 r g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : ∀ k, f k = g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain _ | _ | _ | k := k
    · exact h0
    · exact h1
    · exact h2
    change f (k + 3) = g (k + 3)
    rw [hf k, hg k, ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)]

theorem rec4_unique {r : ℝ} {f g : ℕ → ℝ} (hf : Rec4 r f) (hg : Rec4 r g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) :
    ∀ k, f k = g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain _ | _ | _ | _ | k := k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    change f (k + 4) = g (k + 4)
    rw [hf k, hg k, ih k (by omega), ih (k + 1) (by omega), ih (k + 3) (by omega)]

theorem moment_rec3_of_matrix {r : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (b c : Fin n → ℝ) (hA : A ^ 3 = A ^ 2 - r ^ 2 • A + r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Rec3 r (moment A b c) := by
  intro j
  simp only [moment, pow_add]
  rw [hA, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, pow_succ, pow_zero, one_mul]

theorem moment_rec4_of_matrix {r : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (b c : Fin n → ℝ)
    (hA : A ^ 4 = (1 - r ^ 2) • A ^ 3 + (r ^ 2 * (1 - r ^ 2)) • A +
      r ^ 4 • (1 : Matrix (Fin n) (Fin n) ℝ)) : Rec4 r (moment A b c) := by
  intro j
  simp only [moment, pow_add]
  rw [hA, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    ← pow_succ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul]
  simp only [smul_eq_mul, pow_succ, pow_zero, one_mul]

end PositiveRealizationOrder
