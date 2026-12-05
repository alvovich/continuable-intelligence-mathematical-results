import CoprimeDensity.Weights

/-!
# Five odd primes

The sum truncated after pairs is nonnegative for moduli over five odd primes.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

section Elimination

variable {α : Type*} [DecidableEq α]

/-- The sum over disjoint pairs of subsets. -/
def pairSum (W : Finset α → ℚ) (Q : Finset α) : ℚ :=
  ∑ S ∈ Q.powerset, ∑ T ∈ Q.powerset, if Disjoint S T then W S * W T else 0

/-- The sum over the subsets that are disjoint from `S`. -/
def disjSum (W : Finset α → ℚ) (Q S : Finset α) : ℚ :=
  ∑ T ∈ Q.powerset, if Disjoint S T then W T else 0

theorem pairSum_nonneg {W : Finset α → ℚ} (hW : ∀ T, 0 ≤ W T) (Q : Finset α) :
    0 ≤ pairSum W Q := by
  refine sum_nonneg fun S _ => sum_nonneg fun T _ => ?_
  split_ifs
  · exact mul_nonneg (hW S) (hW T)
  · exact le_rfl

theorem disjSum_eq (W : Finset α → ℚ) (Q S : Finset α) :
    disjSum W Q S = ∑ T ∈ (Q \ S).powerset, W T := by
  unfold disjSum
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  rw [mem_filter, mem_powerset, mem_powerset, subset_sdiff, disjoint_comm]

theorem disjoint_insert_iff {a : α} {S T : Finset α} (hT : a ∉ T) :
    Disjoint (insert a S) T ↔ Disjoint S T := by
  rw [disjoint_insert_left, and_iff_right hT]

/-- Elimination of an element. -/
theorem pairSum_insert (W : Finset α → ℚ) {Q : Finset α} {a : α} (ha : a ∉ Q) :
    pairSum W (insert a Q) =
      pairSum W Q + 2 * ∑ S ∈ Q.powerset, W (insert a S) * disjSum W Q S := by
  have hmem : ∀ S ∈ Q.powerset, a ∉ S := fun S hS h => ha (mem_powerset.1 hS h)
  have e1 : ∀ S ∈ Q.powerset, (∑ T ∈ (insert a Q).powerset,
      if Disjoint S T then W S * W T else 0) =
      (∑ T ∈ Q.powerset, if Disjoint S T then W S * W T else 0) +
        ∑ T ∈ Q.powerset, if Disjoint T S then W (insert a T) * W S else 0 := by
    intro S hS
    rw [sum_powerset_insert ha]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    have : Disjoint S (insert a T) ↔ Disjoint T S := by
      rw [disjoint_comm, disjoint_insert_iff (hmem S hS)]
    by_cases hd : Disjoint T S
    · rw [if_pos (this.2 hd), if_pos hd, mul_comm]
    · rw [if_neg fun h => hd (this.1 h), if_neg hd]
  have e2 : ∀ S ∈ Q.powerset, (∑ T ∈ (insert a Q).powerset,
      if Disjoint (insert a S) T then W (insert a S) * W T else 0) =
      W (insert a S) * disjSum W Q S := by
    intro S _
    rw [sum_powerset_insert ha, disjSum, mul_sum]
    have h0 : (∑ T ∈ Q.powerset, if Disjoint (insert a S) (insert a T) then
        W (insert a S) * W (insert a T) else 0) = 0 := by
      refine sum_eq_zero fun T _ => if_neg fun h => ?_
      exact disjoint_left.1 h (mem_insert_self _ _) (mem_insert_self _ _)
    rw [h0, add_zero]
    refine sum_congr rfl fun T hT => ?_
    by_cases hd : Disjoint S T
    · rw [if_pos ((disjoint_insert_iff (hmem T hT)).2 hd), if_pos hd]
    · rw [if_neg fun h => hd ((disjoint_insert_iff (hmem T hT)).1 h), if_neg hd, mul_zero]
  have e3 : (∑ S ∈ Q.powerset, ∑ T ∈ Q.powerset,
      if Disjoint T S then W (insert a T) * W S else 0) =
      ∑ S ∈ Q.powerset, W (insert a S) * disjSum W Q S := by
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [disjSum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs
    · rfl
    · rw [mul_zero]
  unfold pairSum
  rw [sum_powerset_insert ha, sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, e3]
  ring

/-- The weights of the eliminated element are replaced by their bounds. -/
theorem eliminate {W : Finset α → ℚ} {x : α → ℚ} {Q : Finset α} {a : α}
    (hW : ∀ T, W T ≤ ∏ k ∈ T, x k) (ha : a ∉ Q)
    (hρ : ∀ S ∈ Q.powerset, disjSum W Q S ≤ 1) :
    ∑ S ∈ Q.powerset, W (insert a S) * (1 - disjSum W Q S) ≤
      x a * ∏ k ∈ Q, (1 + x k) -
        ∑ T ∈ Q.powerset, W T * (x a * ∏ k ∈ Q \ T, (1 + x k)) := by
  have h1 : ∑ S ∈ Q.powerset, W (insert a S) * (1 - disjSum W Q S) ≤
      ∑ S ∈ Q.powerset, (x a * ∏ k ∈ S, x k) * (1 - disjSum W Q S) := by
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (by linarith [hρ S hS])
    have := hW (insert a S)
    rwa [prod_insert fun h => ha (mem_powerset.1 hS h)] at this
  refine h1.trans (le_of_eq ?_)
  have h2 : ∑ S ∈ Q.powerset, (x a * ∏ k ∈ S, x k) * disjSum W Q S =
      ∑ T ∈ Q.powerset, W T * (x a * ∏ k ∈ Q \ T, (1 + x k)) := by
    have e1 : ∀ S ∈ Q.powerset, (x a * ∏ k ∈ S, x k) * disjSum W Q S =
        ∑ T ∈ Q.powerset, W T * (x a * if Disjoint S T then ∏ k ∈ S, x k else 0) := by
      intro S _
      rw [disjSum, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← mul_sum, ← mul_sum, prod_one_add, ← sum_filter]
    congr 2
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    rw [mem_filter, mem_powerset, mem_powerset, subset_sdiff]
  have h3 : ∑ S ∈ Q.powerset, (x a * ∏ k ∈ S, x k) = x a * ∏ k ∈ Q, (1 + x k) := by
    rw [← mul_sum, prod_one_add]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, h2, h3]

end Elimination

/-- The bounds for five odd primes. -/
def x5 : Fin 5 → ℚ := ![1 / 2, 1 / 4, 1 / 6, 1 / 10, 1 / 12]

theorem x5_0 : x5 0 = 1 / 2 := rfl

theorem x5_1 : x5 1 = 1 / 4 := rfl

theorem x5_2 : x5 2 = 1 / 6 := rfl

theorem x5_3 : x5 3 = 1 / 10 := rfl

theorem x5_4 : x5 4 = 1 / 12 := rfl

theorem sum8 (f : Finset (Fin 5) → ℚ) : ∑ T ∈ ({2, 3, 4} : Finset (Fin 5)).powerset, f T =
    f ∅ + f {2} + f {3} + f {4} + f {2, 3} + f {2, 4} + f {3, 4} + f {2, 3, 4} := by
  have e : ({2, 3, 4} : Finset (Fin 5)).powerset =
      {∅, {2}, {3}, {4}, {2, 3}, {2, 4}, {3, 4}, {2, 3, 4}} := by decide
  rw [e, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

theorem sum4 (f : Finset (Fin 5) → ℚ) {a b : Fin 5} (hab : a ≠ b) :
    ∑ T ∈ ({a, b} : Finset (Fin 5)).powerset, f T = f ∅ + f {a} + f {b} + f {a, b} := by
  rw [sum_powerset_insert (by rwa [mem_singleton]), ← insert_empty_eq b,
    sum_powerset_insert (notMem_empty b), powerset_empty, sum_singleton,
    sum_powerset_insert (notMem_empty b), powerset_empty, sum_singleton, sum_singleton]
  simp only [insert_empty_eq, sum_singleton]
  ring

theorem sum2 (f : Finset (Fin 5) → ℚ) (a : Fin 5) :
    ∑ T ∈ ({a} : Finset (Fin 5)).powerset, f T = f ∅ + f {a} := by
  rw [← insert_empty_eq a, sum_powerset_insert (notMem_empty a), powerset_empty, sum_singleton,
    sum_singleton]

/-- The last step: an inequality in fifteen variables. -/
theorem last_step {t2 t3 t4 t23 t24 t34 t234 b b2 b3 b4 b23 b24 b34 b234 : ℚ}
    (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (h4 : 0 ≤ t4) (h34 : 0 ≤ t34)
    (g2 : t2 ≤ 1 / 6) (g3 : t3 ≤ 1 / 10) (g4 : t4 ≤ 1 / 12)
    (g23 : t23 ≤ 1 / 60) (g24 : t24 ≤ 1 / 72) (g34 : t34 ≤ 1 / 120) (g234 : t234 ≤ 1 / 720)
    (c : 0 ≤ b) (d : b ≤ 1 / 4) (d2 : b2 ≤ 1 / 24)
    (d3 : b3 ≤ 1 / 40) (d4 : b4 ≤ 1 / 48)
    (d23 : b23 ≤ 1 / 240) (d24 : b24 ≤ 1 / 288) (d34 : b34 ≤ 1 / 480)
    (d234 : b234 ≤ 1 / 2880) :
    0 ≤ (1 - 5005 / 5760) -
      (t2 * (1 - 143 / 192) + t3 * (1 - 455 / 576) + t4 * (1 - 77 / 96) +
        t23 * (1 - 65 / 96) + t24 * (1 - 11 / 16) + t34 * (1 - 35 / 48) + t234 * (1 - 5 / 8)) -
      (b * (1 - 1001 / 1440 - (t2 + t3 + t4 + t23 + t24 + t34 + t234)) +
        b2 * (1 - 143 / 240 - (t3 + t4 + t34)) + b3 * (1 - 91 / 144 - (t2 + t4 + t24)) +
        b4 * (1 - 77 / 120 - (t2 + t3 + t23)) + b23 * (1 - 13 / 24 - t4) +
        b24 * (1 - 11 / 20 - t3) + b34 * (1 - 7 / 12 - t2) + b234 * (1 - 1 / 2)) := by
  have m2 := mul_le_mul_of_nonneg_right d2
    (show 0 ≤ 1 - 143 / 240 - (t3 + t4 + t34) by linarith)
  have m3 := mul_le_mul_of_nonneg_right d3
    (show 0 ≤ 1 - 91 / 144 - (t2 + t4 + t24) by linarith)
  have m4 := mul_le_mul_of_nonneg_right d4
    (show 0 ≤ 1 - 77 / 120 - (t2 + t3 + t23) by linarith)
  have m23 := mul_le_mul_of_nonneg_right d23 (show 0 ≤ 1 - 13 / 24 - t4 by linarith)
  have m24 := mul_le_mul_of_nonneg_right d24 (show 0 ≤ 1 - 11 / 20 - t3 by linarith)
  have m34 := mul_le_mul_of_nonneg_right d34 (show 0 ≤ 1 - 7 / 12 - t2 by linarith)
  rcases le_total 0 (1 - 1001 / 1440 - (t2 + t3 + t4 + t23 + t24 + t34 + t234)) with h | h
  · have m := mul_le_mul_of_nonneg_right d h
    linarith
  · have m := mul_nonpos_of_nonneg_of_nonpos c h
    linarith

/-- The quadratic polynomial is nonnegative. -/
theorem quad_nonneg {W : Finset (Fin 5) → ℚ} (h0 : ∀ T, 0 ≤ W T)
    (hW : ∀ T, W T ≤ ∏ k ∈ T, x5 k) (he : W ∅ = 0) :
    0 ≤ 1 - ∑ T, W T + 1 / 2 * ∑ S, ∑ T, if Disjoint S T then W S * W T else 0 := by
  obtain ⟨Q3, hQ3⟩ : ∃ Q : Finset (Fin 5), Q = {2, 3, 4} := ⟨_, rfl⟩
  obtain ⟨Q4, hQ4⟩ : ∃ Q : Finset (Fin 5), Q = insert 1 Q3 := ⟨_, rfl⟩
  have h1 : (1 : Fin 5) ∉ Q3 := by rw [hQ3]; decide
  have h0' : (0 : Fin 5) ∉ Q4 := by rw [hQ4, hQ3]; decide
  have huniv : (univ : Finset (Finset (Fin 5))) = (insert 0 Q4).powerset := by
    have e : (insert 0 Q4 : Finset (Fin 5)) = univ := by
      rw [hQ4, hQ3]
      decide
    rw [e, powerset_univ]
  have e1 : ∑ S, ∑ T, (if Disjoint S T then W S * W T else 0) = pairSum W (insert 0 Q4) := by
    rw [huniv]
    rfl
  rw [e1, pairSum_insert W h0', huniv, sum_powerset_insert h0']
  -- the sums over four elements are less than one
  have hsum4 : ∑ T ∈ Q4.powerset, W T ≤ 1 := by
    have h2 : ∑ T ∈ Q4.powerset, W T ≤ ∏ k ∈ Q4, (1 + x5 k) - 1 := by
      rw [prod_one_add, ← add_sum_erase _ _ (empty_mem_powerset Q4), he,
        ← add_sum_erase _ (fun T : Finset (Fin 5) => ∏ k ∈ T, x5 k) (empty_mem_powerset Q4),
        prod_empty]
      have := sum_le_sum (s := Q4.powerset.erase ∅) fun T _ => hW T
      linarith
    have h3 : ∏ k ∈ Q4, (1 + x5 k) ≤ 2 := by
      rw [hQ4, prod_insert h1, hQ3, prod_insert (by decide), prod_insert (by decide),
        prod_singleton]
      norm_num [x5_0, x5_1, x5_2, x5_3, x5_4]
    linarith
  have hρ : ∀ S ∈ Q4.powerset, disjSum W Q4 S ≤ 1 := by
    intro S _
    refine le_trans ?_ hsum4
    rw [disjSum_eq]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.2 sdiff_subset) fun T _ _ => h0 T
  have hel := eliminate hW h0' hρ
  have hpair : pairSum W Q4 = pairSum W Q3 +
      2 * ∑ S ∈ Q3.powerset, W (insert 1 S) * disjSum W Q3 S := by
    rw [hQ4]
    exact pairSum_insert W h1
  have hpos := pairSum_nonneg h0 Q3
  have hfirst : ∑ T ∈ Q4.powerset, W T = ∑ T ∈ Q3.powerset, W T +
      ∑ S ∈ Q3.powerset, W (insert 1 S) := by
    rw [hQ4]
    exact sum_powerset_insert h1 _
  have hsecond : ∑ T ∈ Q4.powerset, W T * (x5 0 * ∏ k ∈ Q4 \ T, (1 + x5 k)) =
      ∑ T ∈ Q3.powerset, W T * (x5 0 * ∏ k ∈ Q4 \ T, (1 + x5 k)) +
        ∑ S ∈ Q3.powerset, W (insert 1 S) * (x5 0 * ∏ k ∈ Q4 \ insert 1 S, (1 + x5 k)) := by
    conv_lhs => rw [hQ4]
    rw [sum_powerset_insert h1, ← hQ4]
  have key : 0 ≤ (1 - x5 0 * ∏ k ∈ Q4, (1 + x5 k)) -
      ∑ T ∈ Q3.powerset, W T * (1 - x5 0 * ∏ k ∈ Q4 \ T, (1 + x5 k)) -
      ∑ S ∈ Q3.powerset,
        W (insert 1 S) * (1 - x5 0 * ∏ k ∈ Q4 \ insert 1 S, (1 + x5 k) - disjSum W Q3 S) := by
    have d0 : ∏ k ∈ Q4, (1 + x5 k) = 5005 / 2880 := by
      rw [hQ4, prod_insert h1, hQ3, prod_insert (by decide), prod_insert (by decide),
        prod_singleton]
      norm_num [x5_0, x5_1, x5_2, x5_3, x5_4]
    simp_rw [disjSum_eq]
    subst hQ4 hQ3
    rw [sum8, sum8, d0]
    have s1 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ ∅) = {1, 2, 3, 4} := by decide
    have s2 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {2}) = {1, 3, 4} := by decide
    have s3 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {3}) = {1, 2, 4} := by decide
    have s4 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {4}) = {1, 2, 3} := by decide
    have s23 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {2, 3}) = {1, 4} := by decide
    have s24 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {2, 4}) = {1, 3} := by decide
    have s34 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {3, 4}) = {1, 2} := by decide
    have s234 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ {2, 3, 4}) = {1} := by decide
    have u0 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 ∅) = {2, 3, 4} := by decide
    have u2 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {2}) = {3, 4} := by decide
    have u3 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {3}) = {2, 4} := by decide
    have u4 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {4}) = {2, 3} := by decide
    have u23 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {2, 3}) = {4} := by decide
    have u24 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {2, 4}) = {3} := by decide
    have u34 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {3, 4}) = {2} := by decide
    have u234 : ((insert 1 {2, 3, 4} : Finset (Fin 5)) \ insert 1 {2, 3, 4}) = ∅ := by decide
    have v2 : (({2, 3, 4} : Finset (Fin 5)) \ {2}) = {3, 4} := by decide
    have v3 : (({2, 3, 4} : Finset (Fin 5)) \ {3}) = {2, 4} := by decide
    have v4 : (({2, 3, 4} : Finset (Fin 5)) \ {4}) = {2, 3} := by decide
    have v23 : (({2, 3, 4} : Finset (Fin 5)) \ {2, 3}) = {4} := by decide
    have v24 : (({2, 3, 4} : Finset (Fin 5)) \ {2, 4}) = {3} := by decide
    have v34 : (({2, 3, 4} : Finset (Fin 5)) \ {3, 4}) = {2} := by decide
    rw [s1, s2, s3, s4, s23, s24, s34, s234, u0, u2, u3, u4, u23, u24, u34, u234, sdiff_empty,
      Finset.sdiff_self, v2, v3, v4, v23, v24, v34, sum8, sum4 _ (by decide), sum4 _ (by decide),
      sum4 _ (by decide), sum2, sum2, sum2, powerset_empty, sum_singleton, he]
    have pr3 : ∀ a b c : Fin 5, a ∉ ({b, c} : Finset (Fin 5)) → b ∉ ({c} : Finset (Fin 5)) →
        ∏ k ∈ ({a, b, c} : Finset (Fin 5)), (1 + x5 k) =
          (1 + x5 a) * ((1 + x5 b) * (1 + x5 c)) := by
      intro a b c h h'
      rw [prod_insert h, prod_insert h', prod_singleton]
    have pr2 : ∀ a b : Fin 5, a ∉ ({b} : Finset (Fin 5)) →
        ∏ k ∈ ({a, b} : Finset (Fin 5)), (1 + x5 k) = (1 + x5 a) * (1 + x5 b) := by
      intro a b h
      rw [prod_insert h, prod_singleton]
    rw [pr3 1 3 4 (by decide) (by decide), pr3 1 2 4 (by decide) (by decide),
      pr3 1 2 3 (by decide) (by decide), pr3 2 3 4 (by decide) (by decide),
      pr2 1 4 (by decide), pr2 1 3 (by decide), pr2 1 2 (by decide), pr2 3 4 (by decide),
      pr2 2 4 (by decide), pr2 2 3 (by decide), prod_singleton, prod_singleton, prod_singleton,
      prod_singleton, prod_empty]
    have bd : ∀ T : Finset (Fin 5), ∀ c : ℚ, ∏ k ∈ T, x5 k = c → W T ≤ c := fun T c h =>
      (hW T).trans h.le
    have := last_step (h0 {2}) (h0 {3}) (h0 {4}) (h0 {3, 4})
      (bd {2} _ (by rw [prod_singleton, x5_2])) (bd {3} _ (by rw [prod_singleton, x5_3]))
      (bd {4} _ (by rw [prod_singleton, x5_4]))
      (bd {2, 3} _ (by
        rw [prod_insert (by decide), prod_singleton]; norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd {2, 4} _ (by
        rw [prod_insert (by decide), prod_singleton]; norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd {3, 4} _ (by
        rw [prod_insert (by decide), prod_singleton]; norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd {2, 3, 4} _ (by
        rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
        norm_num [x5_1, x5_2, x5_3, x5_4]))
      (h0 (insert 1 ∅))
      (bd (insert 1 ∅) _ (by
        rw [prod_insert (by decide), prod_empty]; norm_num [x5_1]))
      (bd (insert 1 {2}) _ (by
        rw [prod_insert (by decide), prod_singleton]; norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd (insert 1 {3}) _ (by
        rw [prod_insert (by decide), prod_singleton]; norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd (insert 1 {4}) _ (by
        rw [prod_insert (by decide), prod_singleton]; norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd (insert 1 {2, 3}) _ (by
        rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
        norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd (insert 1 {2, 4}) _ (by
        rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
        norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd (insert 1 {3, 4}) _ (by
        rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
        norm_num [x5_1, x5_2, x5_3, x5_4]))
      (bd (insert 1 {2, 3, 4}) _ (by
        rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
          prod_singleton]
        norm_num [x5_1, x5_2, x5_3, x5_4]))
    refine this.trans (le_of_eq ?_)
    rw [x5_0, x5_1, x5_2, x5_3, x5_4]
    ring
  have hsplit1 : ∑ T ∈ Q3.powerset, W T * (1 - x5 0 * ∏ k ∈ Q4 \ T, (1 + x5 k)) =
      ∑ T ∈ Q3.powerset, W T - ∑ T ∈ Q3.powerset, W T * (x5 0 * ∏ k ∈ Q4 \ T, (1 + x5 k)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  have hsplit2 : ∑ S ∈ Q3.powerset,
      W (insert 1 S) * (1 - x5 0 * ∏ k ∈ Q4 \ insert 1 S, (1 + x5 k) - disjSum W Q3 S) =
      ∑ S ∈ Q3.powerset, W (insert 1 S) -
        ∑ S ∈ Q3.powerset, W (insert 1 S) * (x5 0 * ∏ k ∈ Q4 \ insert 1 S, (1 + x5 k)) -
        ∑ S ∈ Q3.powerset, W (insert 1 S) * disjSum W Q3 S := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  have hsplit3 : ∑ S ∈ Q4.powerset, W (insert 0 S) * (1 - disjSum W Q4 S) =
      ∑ S ∈ Q4.powerset, W (insert 0 S) - ∑ S ∈ Q4.powerset, W (insert 0 S) * disjSum W Q4 S := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hsplit1, hsplit2] at key
  rw [hsplit3, hsecond] at hel
  rw [hpair, hfirst]
  linarith

/-- The sum truncated after pairs is nonnegative for five odd primes. -/
theorem trunc_two_nonneg {p : Fin 5 → ℕ} (hinj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hx : ∀ k, 1 / ((p k : ℚ) - 1) ≤ x5 k) {G : Finset ℕ} (h : Over p G) : 0 ≤ trunc G 2 := by
  have h1 := two_mul_coprimeSum fun m hm => (h m hm).1
  rw [pairs_weight hp h] at h1
  have h2 := quad_nonneg (weight_nonneg p G) (weight_le hinj hp h hx) (weight_empty h)
  rw [sum_weight, ← h1] at h2
  rw [trunc_two, trunc_one]
  linarith

end CoprimeDensity
