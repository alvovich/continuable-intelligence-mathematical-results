import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! # Strict inverse interlacing in codimension one -/

namespace Isoholonomic.Foundation

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ)

/-- Residue of the quotient of the two monic nodal polynomials at an ambient node. -/
def interlacingResidue (i : Fin (n + 1)) : ℝ :=
  Lagrange.nodalWeight univ x i * (Lagrange.nodal univ y).eval (x i)

private theorem lt_mono_of_interlacing
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) : StrictMono x :=
  Fin.strictMono_iff_lt_succ.mpr fun j => (h j).1.trans (h j).2

private theorem not_at_node (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ)
    (j : Fin n) (i : Fin (n + 1)) : y j ≠ x i := by
  have hx := (lt_mono_of_interlacing x y h).monotone
  rcases le_or_gt i j.castSucc with hi | hi
  · exact (lt_of_le_of_lt (hx hi) (h j).1).ne.symm
  · exact (lt_of_lt_of_le (h j).2 (hx (Fin.castSucc_lt_iff_succ_le.mp hi))).ne

/-- Strict interlacing makes every nodal residue positive. -/
theorem interlacingResidue_pos
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ)
    (i : Fin (n + 1)) : 0 < interlacingResidue x y i := by
  have hx := lt_mono_of_interlacing x y h
  have herase : (univ : Finset (Fin (n + 1))).erase i = univ.map i.succAboveEmb := by
    conv_lhs => rw [Fin.univ_succAbove n i]
    simp
  rw [interlacingResidue, Lagrange.nodalWeight, Lagrange.eval_nodal, herase, prod_map,
    ← prod_mul_distrib]
  apply prod_pos
  intro j _
  change 0 < (x i - x (i.succAbove j))⁻¹ * (x i - y j)
  rcases lt_or_ge j.castSucc i with hj | hj
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr (hx hj)))
      (sub_pos.mpr ((h j).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hj))))
  · rw [Fin.succAbove_of_le_castSucc _ _ hj]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr (sub_neg.mpr (hx (hj.trans_lt
      Fin.castSucc_lt_succ))))
      (sub_neg.mpr ((hx.monotone hj).trans_lt (h j).1))

/-- The partial fractions vanish at each of the interlaced target nodes. -/
theorem interlacingResidue_sum_zero
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) (j : Fin n) :
    ∑ i, interlacingResidue x y i / (y j - x i) = 0 := by
  have hx : Set.InjOn x (↑(univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) :=
    (lt_mono_of_interlacing x y h).injective.injOn
  have hne : ∀ i ∈ (univ : Finset (Fin (n + 1))), y j ≠ x i :=
    fun i _ => not_at_node x y h j i
  have hdeg : (Lagrange.nodal univ y).degree < #((univ : Finset (Fin (n + 1)))) := by
    simp only [Lagrange.degree_nodal, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  have hpol := Lagrange.eq_interpolate hx hdeg
  have heval := Lagrange.eval_interpolate_not_at_node
    (fun i => (Lagrange.nodal univ y).eval (x i)) hne
  rw [← hpol, Lagrange.eval_nodal_at_node (mem_univ j)] at heval
  have hsum := (mul_eq_zero.mp heval.symm).resolve_left (Lagrange.eval_nodal_not_at_node hne)
  convert hsum using 1
  apply sum_congr rfl
  intro i _
  rw [interlacingResidue, div_eq_mul_inv, mul_right_comm]

private def residueVector (j : Fin n) (i : Fin (n + 1)) : ℝ :=
  Real.sqrt (interlacingResidue x y i) / (y j - x i)

private theorem residueVector_dot (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ)
    (j : Fin n) :
    ∑ i, Real.sqrt (interlacingResidue x y i) * residueVector x y j i = 0 := by
  convert interlacingResidue_sum_zero x y h j using 1
  apply sum_congr rfl
  intro i _
  rw [residueVector, ← mul_div_assoc, Real.mul_self_sqrt (interlacingResidue_pos x y h i).le]

private theorem residueVector_mul_sub (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ)
    (j : Fin n) (i : Fin (n + 1)) :
    (x i - y j) * residueVector x y j i = -Real.sqrt (interlacingResidue x y i) := by
  have hn := sub_ne_zero.mpr (not_at_node x y h j i)
  unfold residueVector
  field_simp
  ring

private theorem residueVector_weighted_dot
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) (j k : Fin n) :
    ∑ i, x i * (residueVector x y j i * residueVector x y k i) =
      y j * ∑ i, residueVector x y j i * residueVector x y k i := by
  apply sub_eq_zero.mp
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i, ((x i - y j) * residueVector x y j i) * residueVector x y k i := by
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp only [residueVector_mul_sub x y h, neg_mul, sum_neg_distrib,
      residueVector_dot x y h, neg_zero]

private theorem y_strictMono (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) :
    StrictMono y := by
  intro j k hjk
  have hindex : j.succ ≤ k.castSucc := by
    change j.val + 1 ≤ k.val
    exact Nat.succ_le_of_lt hjk
  exact (h j).2.trans ((lt_mono_of_interlacing x y h).monotone hindex |>.trans_lt (h k).1)

private theorem residueVector_orthogonal
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i, residueVector x y j i * residueVector x y k i = 0 := by
  have hswap : ∀ i, residueVector x y k i * residueVector x y j i =
      residueVector x y j i * residueVector x y k i := fun i => mul_comm _ _
  have he := (residueVector_weighted_dot x y h j k).symm.trans
    (by simpa only [hswap] using residueVector_weighted_dot x y h k j)
  have hzero : (y j - y k) * (∑ i, residueVector x y j i * residueVector x y k i) = 0 := by
    rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr ((y_strictMono x y h).injective.ne hjk))

private def residueNorm (j : Fin n) : ℝ :=
  Real.sqrt (∑ i, residueVector x y j i * residueVector x y j i)

private theorem residueNorm_pos (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ)
    (j : Fin n) : 0 < residueNorm x y j := by
  apply Real.sqrt_pos.mpr
  apply sum_pos' (fun i _ => mul_self_nonneg (residueVector x y j i))
  refine ⟨0, mem_univ _, mul_self_pos.mpr ?_⟩
  exact div_ne_zero (Real.sqrt_pos.mpr (interlacingResidue_pos x y h 0)).ne'
    (sub_ne_zero.mpr (not_at_node x y h j 0))

private def interlacingEntry (i : Fin (n + 1)) (j : Fin n) : ℝ :=
  residueVector x y j i / residueNorm x y j

private theorem interlacingEntry_dot (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ)
    (j k : Fin n) :
    ∑ i, interlacingEntry x y i j * interlacingEntry x y i k = if j = k then 1 else 0 := by
  simp only [interlacingEntry, div_mul_div_comm, ← sum_div]
  split_ifs with hjk
  · subst k
    unfold residueNorm
    rw [Real.mul_self_sqrt (sum_nonneg fun i _ => mul_self_nonneg (residueVector x y j i)),
      div_self]
    have hn := residueNorm_pos x y h j
    unfold residueNorm at hn
    exact (Real.sqrt_pos.mp hn).ne'
  · rw [residueVector_orthogonal x y h hjk, zero_div]

private theorem interlacingEntry_weighted_dot
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) (j k : Fin n) :
    ∑ i, x i * (interlacingEntry x y i j * interlacingEntry x y i k) =
      y j * (if j = k then 1 else 0) := by
  rw [← interlacingEntry_dot x y h]
  simp only [interlacingEntry, div_mul_div_comm]
  simp only [← mul_div_assoc, ← sum_div]
  rw [residueVector_weighted_dot x y h]

/-- Any two strictly interlacing finite real spectra are realized by a diagonal Hermitian matrix
and its compression to a codimension-one isometric image. -/
theorem exists_isometry_of_strict_interlacing
    (h : ∀ j : Fin n, x j.castSucc < y j ∧ y j < x j.succ) :
    ∃ V : Matrix (Fin (n + 1)) (Fin n) ℂ, Vᴴ * V = 1 ∧
      Vᴴ * (Matrix.diagonal (fun i => (x i : ℂ)) * V) =
        Matrix.diagonal fun j => (y j : ℂ) := by
  let V : Matrix (Fin (n + 1)) (Fin n) ℂ := Matrix.of fun i j => (interlacingEntry x y i j : ℂ)
  refine ⟨V, ?_, ?_⟩
  · ext j k
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      Complex.conj_ofReal, Matrix.one_apply]
    by_cases hjk : j = k
    · simp only [if_pos hjk]
      exact_mod_cast (interlacingEntry_dot x y h j k).trans (by simp [hjk])
    · simp only [if_neg hjk]
      exact_mod_cast (interlacingEntry_dot x y h j k).trans (by simp [hjk])
  · ext j k
    rw [Matrix.mul_apply]
    simp only [V, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def, Complex.conj_ofReal, Matrix.diagonal_apply]
    have hcomm : ∀ i, (interlacingEntry x y i j : ℂ) *
        ((x i : ℂ) * (interlacingEntry x y i k : ℂ)) =
      (x i : ℂ) * ((interlacingEntry x y i j : ℂ) * (interlacingEntry x y i k : ℂ)) :=
      fun i => mul_left_comm _ _ _
    simp only [hcomm]
    by_cases hjk : j = k
    · subst k
      have h' : ∑ i, x i * (interlacingEntry x y i j * interlacingEntry x y i j) = y j := by
        simpa using interlacingEntry_weighted_dot x y h j j
      rw [if_pos rfl]
      exact_mod_cast h'
    · simp only [if_neg hjk]
      exact_mod_cast (interlacingEntry_weighted_dot x y h j k).trans (by simp [hjk])

#print axioms exists_isometry_of_strict_interlacing
#print axioms interlacingResidue_pos
#print axioms interlacingResidue_sum_zero

end

end Isoholonomic.Foundation
