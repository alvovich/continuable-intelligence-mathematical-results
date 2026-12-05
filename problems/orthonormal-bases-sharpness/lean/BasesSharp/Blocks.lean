import BasesSharp.Necessity

set_option autoImplicit false

/-!
# Construction with blocks of size `m`
-/

namespace BasesSharp

open scoped InnerProductSpace

section Vectors

variable {L m : ℕ}

/-- The coordinates of the block vectors: orthonormal in each block, with inner products
`-1 / ((L - 1) m)` between different blocks, and zero sum. -/
noncomputable def bcoef (L m : ℕ) (p x : Fin L × Fin m) : ℝ :=
  (if p.1 = x.1 then (if p.2 = x.2 then 1 else 0) - 1 / (m : ℝ) else 0) + coef L p.1 x.1 / m

theorem sum_bcoef_mul (hL : 3 ≤ L) (hm : 0 < m) (p p' : Fin L × Fin m) :
    ∑ x, bcoef L m p x * bcoef L m p' x =
      if p.1 = p'.1 then (if p.2 = p'.2 then 1 else 0) else -(1 / (((L : ℝ) - 1) * m)) := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (L : ℝ) - 1 ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc := sum_coef_mul hL p.1 p'.1
  -- sums over the second coordinate
  have h1 : ∀ j : Fin m, ∑ k : Fin m, ((if j = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) = 0 := by
    intro j
    rw [Finset.sum_sub_distrib]
    simp [hm0]
  have h2 : ∀ j j' : Fin m, ∑ k : Fin m, ((if j = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) *
      ((if j' = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) = (if j = j' then 1 else 0) - 1 / m := by
    intro j j'
    have h3 : ∀ k, ((if j = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) *
        ((if j' = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) =
        (if j = k then ((if j' = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) else 0) -
          1 / (m : ℝ) * ((if j' = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) := fun k => by
      split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, Finset.sum_ite_eq]
    simp [eq_comm]
  rw [Fintype.sum_prod_type]
  have h4 : ∀ l : Fin L, ∑ k : Fin m, bcoef L m p (l, k) * bcoef L m p' (l, k) =
      (if p.1 = l then
        (if p'.1 = l then (if p.2 = p'.2 then (1 : ℝ) else 0) - 1 / m else 0) else 0) +
        coef L p.1 l * coef L p'.1 l / m := by
    intro l
    have h5 : ∀ k : Fin m, bcoef L m p (l, k) * bcoef L m p' (l, k) =
        (if p.1 = l then (if p'.1 = l then ((if p.2 = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) *
          ((if p'.2 = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) else 0) else 0) +
        (if p.1 = l then ((if p.2 = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) else 0) *
          (coef L p'.1 l / m) +
        (coef L p.1 l / m) *
          (if p'.1 = l then ((if p'.2 = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) else 0) +
        coef L p.1 l / m * (coef L p'.1 l / m) := fun k => by
      simp only [bcoef]
      split_ifs <;> ring
    simp only [h5]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have h6 : ∀ (q : Fin L) (j : Fin m), ∑ k : Fin m,
        (if q = l then ((if j = k then (1 : ℝ) else 0) - 1 / (m : ℝ)) else 0) = 0 := fun q j => by
      split_ifs
      · exact h1 j
      · simp
    rw [h6, h6, zero_mul, mul_zero, add_zero, add_zero]
    congr 1
    · split_ifs with a b
      · rw [h2, if_pos (by assumption)]
      · rw [h2, if_neg (by assumption)]
      · simp
      · simp
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  simp only [h4]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hc, Finset.sum_ite_eq]
  by_cases h : p.1 = p'.1
  · rw [if_pos (Finset.mem_univ _), if_pos h.symm, if_pos h, if_pos h]
    field_simp
    ring
  · rw [if_pos (Finset.mem_univ _), if_neg (Ne.symm h), if_neg h, if_neg h]
    field_simp
    ring

theorem sum_bcoef (hL : 3 ≤ L) (hm : 0 < m) (x : Fin L × Fin m) : ∑ p, bcoef L m p x = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Fintype.sum_prod_type]
  have h1 : ∀ l : Fin L, ∑ j : Fin m, bcoef L m (l, j) x = coef L l x.1 := by
    intro l
    simp only [bcoef]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ j : Fin m, (if l = x.1 then (if j = x.2 then (1 : ℝ) else 0) - 1 / (m : ℝ) else 0) =
        0 := by
      split_ifs
      · rw [Finset.sum_sub_distrib]
        simp [hm0]
      · simp
    rw [h2, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [h1]
  exact sum_coef hL x.1

theorem sum_abs_bcoef (hL : 3 ≤ L) (hm : 0 < m) (p : Fin L × Fin m) :
    ∑ x, |bcoef L m p x| ≤ 4 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ x, |bcoef L m p x| ≤
      (if p.1 = x.1 then ((if p.2 = x.2 then (1 : ℝ) else 0) + 1 / m) else 0) +
        |coef L p.1 x.1| / m := fun x => by
    rw [bcoef]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_div, abs_of_pos hm0]))
    have h2 : 0 < 1 / (m : ℝ) := by positivity
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h3 : ∑ l : Fin L, ∑ k : Fin m,
      (if p.1 = l then ((if p.2 = k then (1 : ℝ) else 0) + 1 / m) else 0) = 2 := by
    rw [Finset.sum_eq_single p.1]
    · simp only [if_true]
      rw [Finset.sum_add_distrib]
      simp [hm0.ne']
      norm_num
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have h4 : ∑ l : Fin L, ∑ _k : Fin m, |coef L p.1 l| / m = ∑ l, |coef L p.1 l| := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h3, h4]
  linarith [sum_abs_coef hL p.1]

end Vectors

end BasesSharp
