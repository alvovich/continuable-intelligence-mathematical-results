import ThresholdEntropy.Entropy
import ThresholdEntropy.Sperner

/-!
# Threshold functions and the rank lemma

For a threshold function the pivotal set of a coordinate is an antichain in the coordinates whose
weights are at least as large.
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

/-! ### Derivatives of threshold functions -/

/-- The score without the coordinate `i`. -/
def score (w : Fin n → ℝ) (i : Fin n) (y : Cube n) : ℝ := ∑ j ∈ univ.erase i, w j * sgn (y j)

theorem score_update (w : Fin n → ℝ) (i : Fin n) (y : Cube n) (b : Bool) :
    ∑ j, w j * sgn (Function.update y i b j) = w i * sgn b + score w i y := by
  rw [← add_sum_erase univ _ (mem_univ i), Function.update_self, score]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem ltf_update (w : Fin n → ℝ) (θ : ℝ) (i : Fin n) (y : Cube n) (b : Bool) :
    ltf w θ (Function.update y i b) = if θ ≤ w i * sgn b + score w i y then 1 else -1 := by
  rw [ltf, score_update]

theorem deriv_ltf (w : Fin n → ℝ) (θ : ℝ) (i : Fin n) (y : Cube n) :
    deriv (ltf w θ) i y = ((if θ ≤ w i + score w i y then 1 else -1) -
      (if θ ≤ -w i + score w i y then 1 else -1)) / 2 := by
  rw [deriv, ltf_update, ltf_update]
  simp [sgn]

theorem pivotal_ltf (w : Fin n → ℝ) (θ : ℝ) (i : Fin n) : Pivotal (ltf w θ) i := by
  rcases le_total 0 (w i) with h | h
  · refine ⟨1, Or.inl rfl, fun y => ?_⟩
    rw [deriv_ltf]
    by_cases h1 : θ ≤ -w i + score w i y
    · have h2 : θ ≤ w i + score w i y := by linarith
      left; rw [if_pos h1, if_pos h2]; norm_num
    · by_cases h2 : θ ≤ w i + score w i y
      · right; rw [if_neg h1, if_pos h2]; norm_num
      · left; rw [if_neg h1, if_neg h2]; norm_num
  · refine ⟨-1, Or.inr rfl, fun y => ?_⟩
    rw [deriv_ltf]
    by_cases h1 : θ ≤ w i + score w i y
    · have h2 : θ ≤ -w i + score w i y := by linarith
      left; rw [if_pos h1, if_pos h2]; norm_num
    · by_cases h2 : θ ≤ -w i + score w i y
      · right; rw [if_neg h1, if_pos h2]; norm_num
      · left; rw [if_neg h1, if_neg h2]; norm_num

/-- At a pivotal point the score lies in an interval of length `2 |w_i|`. -/
theorem score_of_pivotal {w : Fin n → ℝ} {θ : ℝ} {i : Fin n} {y : Cube n}
    (h : deriv (ltf w θ) i y ≠ 0) : θ ≤ score w i y + |w i| ∧ score w i y < θ + |w i| := by
  rw [deriv_ltf] at h
  have ha := le_abs_self (w i)
  have hb := neg_abs_le (w i)
  constructor
  · by_contra hcon
    push Not at hcon
    rw [if_neg (by linarith), if_neg (by linarith)] at h
    norm_num at h
  · by_contra hcon
    push Not at hcon
    rw [if_pos (by linarith), if_pos (by linarith)] at h
    norm_num at h

/-- The coordinates other than `i` with weights at least as large. -/
noncomputable def heavier (w : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => j ≠ i ∧ |w i| ≤ |w j|

/-- The orientation of the coordinates. -/
noncomputable def orient (w : Fin n → ℝ) (j : Fin n) : Bool := decide (0 < w j)

theorem mul_sgn_orient (w : Fin n → ℝ) (j : Fin n) : w j * sgn (orient w j) = |w j| := by
  rcases lt_or_ge 0 (w j) with h | h
  · rw [orient, decide_eq_true h, abs_of_pos h]; simp [sgn]
  · rw [orient, decide_eq_false (not_lt.2 h), abs_of_nonpos h]; simp [sgn]

theorem mul_sgn_of_ne (w : Fin n → ℝ) (j : Fin n) {b : Bool} (hb : b ≠ orient w j) :
    w j * sgn b = -|w j| := by
  rw [← mul_sgn_orient]
  revert hb
  rcases b with _ | _ <;> rcases orient w j with _ | _ <;> simp [sgn]

/-- The pivotal set is an antichain in the heavier coordinates. -/
theorem antichain_pivotal {w : Fin n → ℝ} {θ : ℝ} {i : Fin n} {G : Finset (Fin n)}
    (hG : G ⊆ heavier w i) (z x x' : Cube n)
    (hx : deriv (ltf w θ) i (G.piecewise x z) ≠ 0)
    (hx' : deriv (ltf w θ) i (G.piecewise x' z) ≠ 0)
    (hsub : agree G (orient w) x ⊆ agree G (orient w) x') :
    agree G (orient w) x = agree G (orient w) x' := by
  by_contra hne
  obtain ⟨j, hj', hj⟩ : ∃ j, j ∈ agree G (orient w) x' ∧ j ∉ agree G (orient w) x :=
    not_subset.1 fun h => hne (hsub.antisymm h)
  obtain ⟨hjG, hjx'⟩ := mem_filter.1 hj'
  have hjx : x j ≠ orient w j := fun h => hj (mem_filter.2 ⟨hjG, h⟩)
  obtain ⟨-, hji, hjw⟩ := mem_filter.1 (hG hjG)
  have h1 := (score_of_pivotal hx).1
  have h2 := (score_of_pivotal hx').2
  have hmono : ∀ k ∈ (univ.erase i : Finset (Fin n)), w k * sgn (G.piecewise x z k) +
      (if k = j then 2 * |w j| else 0) ≤ w k * sgn (G.piecewise x' z k) := by
    intro k _
    by_cases hkG : k ∈ G
    · rw [piecewise_eq_of_mem _ _ _ hkG, piecewise_eq_of_mem _ _ _ hkG]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, mul_sgn_of_ne w k hjx, hjx', mul_sgn_orient]
        linarith
      · rw [if_neg hkj, add_zero]
        by_cases hk : x k = orient w k
        · have hk' := (mem_filter.1 (hsub (mem_filter.2 ⟨hkG, hk⟩))).2
          rw [hk, hk']
        · rw [mul_sgn_of_ne w k hk]
          have h3 : |w k * sgn (x' k)| = |w k| := by
            rw [abs_mul]
            have : |sgn (x' k)| = 1 := by rcases x' k with _ | _ <;> simp [sgn]
            rw [this, mul_one]
          rw [← h3]
          exact neg_abs_le _
    · rw [piecewise_eq_of_notMem _ _ _ hkG, piecewise_eq_of_notMem _ _ _ hkG, if_neg, add_zero]
      rintro rfl
      exact hkG hjG
  have h3 := sum_le_sum hmono
  rw [sum_add_distrib, sum_ite_eq' (univ.erase i) j fun _ => 2 * |w j|,
    if_pos (mem_erase.2 ⟨hji, mem_univ j⟩)] at h3
  have h4 : score w i (G.piecewise x z) + 2 * |w j| ≤ score w i (G.piecewise x' z) := h3
  linarith

/-! ### The noise bound -/

/-- The probabilities of a fair bit. -/
noncomputable def fairProb (q w : Fin n → ℝ) (i : Fin n) (η : ℝ) (j : Fin n) : ℝ :=
  if j ∈ heavier w i then 2 * η * min (q j) (1 - q j) else 0

/-- The sum of `σ_j²` over the heavier coordinates. -/
noncomputable def rankBelow (q w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ heavier w i, sigma q j ^ 2

theorem fairProb_mem (hq : ∀ i, 0 < q i ∧ q i < 1) (w : Fin n → ℝ) (i : Fin n) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (j : Fin n) : 0 ≤ fairProb q w i η j ∧ fairProb q w i η j ≤ 1 := by
  rw [fairProb]
  have hj := hq j
  have hmin0 : 0 ≤ min (q j) (1 - q j) := le_min hj.1.le (by linarith)
  have hmin1 : min (q j) (1 - q j) ≤ 1 / 2 := by
    rcases le_total (q j) (1 - q j) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  split_ifs
  · constructor
    · positivity
    · nlinarith
  · exact ⟨le_rfl, zero_le_one⟩

theorem sum_fairProb_ge (hq : ∀ i, 0 < q i ∧ q i < 1) (w : Fin n → ℝ) (i : Fin n) {η : ℝ}
    (h0 : 0 ≤ η) : η / 2 * rankBelow q w i ≤ ∑ j, fairProb q w i η j := by
  have e : ∑ j, fairProb q w i η j = ∑ j ∈ heavier w i, 2 * η * min (q j) (1 - q j) := by
    simp only [fairProb]
    rw [sum_ite_mem, univ_inter]
  rw [e, rankBelow, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hj := hq j
  rw [sigma_sq hq]
  have h1 : q j * (1 - q j) ≤ min (q j) (1 - q j) := by
    refine le_min ?_ ?_
    · nlinarith
    · nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- The damping of the heavier coordinates. -/
noncomputable def damp (w : Fin n → ℝ) (i : Fin n) (η : ℝ) (j : Fin n) : ℝ :=
  if j ∈ heavier w i then 1 - η else 1

/-- **The noise bound.** -/
theorem noise_le (hq : ∀ i, 0 < q i ∧ q i < 1) {w : Fin n → ℝ} {θ : ℝ} {i : Fin n} {η : ℝ}
    (h0 : 0 < η) (h1 : η ≤ 1) (hrank : 0 < rankBelow q w i) :
    ∑ T : Finset (Fin n), fourier q (deriv (ltf w θ) i) T ^ 2 * ∏ j ∈ T, damp w i η j ≤
      (expect q fun y => deriv (ltf w θ) i y ^ 2) * (1 / √(η / 2 * rankBelow q w i)) := by
  set g := deriv (ltf w θ) i with hg
  have hpiv := pivotal_ltf w θ i
  set β := fairProb q w i η with hβ
  have hβ01 := fairProb_mem hq w i h0.le h1
  have hsum := sum_fairProb_ge hq w i h0.le
  have hpos : 0 < η / 2 * rankBelow q w i := by positivity
  have hβpos : 0 < ∑ j, β j := lt_of_lt_of_le hpos hsum
  have habs : ∀ y, |g y| = g y ^ 2 := fun y => by
    rcases hpiv.sq y with h | h
    · have : g y = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
      rw [this]; norm_num
    · have h2 := hpiv.abs_le y
      have h3 : |g y| ^ 2 = 1 := by rw [sq_abs]; exact h
      have h4 := abs_nonneg (g y)
      have h5 : |g y| = 1 := by nlinarith
      rw [h5, ← h]
  have hker0 : ∀ y y' : Cube n, 0 ≤ kernel q (damp w i η) y y' := fun y y' =>
    prod_nonneg fun j _ => by
      have hb := (bitProb_pos hq j (y' j)).le
      rw [damp]
      split_ifs <;> nlinarith
  have hinner : ∀ y : Cube n, ∑ y', kernel q (damp w i η) y y' * g y' ^ 2 ≤
      1 / √(η / 2 * rankBelow q w i) := by
    intro y
    have h2 := sum_prod_le hβ01 hβpos
      (fun j b => damp w i η j * (if y j = b then 1 else 0) + (1 - damp w i η j) * bitProb q j b)
      (fun j b => by
        have hj := hq j
        rw [fairProb, damp]
        split_ifs with hjw hyb
        · have hmin : min (q j) (1 - q j) ≤ bitProb q j b := by
            rcases b with _ | _
            · simp only [bitProb, Bool.false_eq_true, if_false]; exact min_le_right _ _
            · simp only [bitProb, if_true]; exact min_le_left _ _
          nlinarith
        · have hmin : min (q j) (1 - q j) ≤ bitProb q j b := by
            rcases b with _ | _
            · simp only [bitProb, Bool.false_eq_true, if_false]; exact min_le_right _ _
            · simp only [bitProb, if_true]; exact min_le_left _ _
          nlinarith
        · norm_num
        · norm_num)
      (fun j => by
        rcases hy : y j with _ | _ <;> simp [bitProb] <;> ring)
      (orient w) (fun y => g y ^ 2) hpiv.sq
      (fun G hGβ z x x' hx hx' hsub => by
        refine antichain_pivotal (θ := θ) (i := i) (fun j hj => ?_) z x x' ?_ ?_ hsub
        · by_contra hjh
          exact hGβ j hj (by rw [fairProb, if_neg hjh])
        · intro h
          have : g (G.piecewise x z) ^ 2 = 1 := hx
          rw [hg, h] at this
          norm_num at this
        · intro h
          have : g (G.piecewise x' z) ^ 2 = 1 := hx'
          rw [hg, h] at this
          norm_num at this)
    refine h2.trans ?_
    gcongr
  rw [sum_fourier_sq hq]
  calc ∑ y, mu q y * g y * ∑ y', kernel q (damp w i η) y y' * g y'
      ≤ ∑ y, mu q y * (g y ^ 2 * (1 / √(η / 2 * rankBelow q w i))) := by
        refine sum_le_sum fun y _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mu_pos hq y).le
        have h3 : |∑ y', kernel q (damp w i η) y y' * g y'| ≤
            1 / √(η / 2 * rankBelow q w i) := by
          refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hinner y))
          refine sum_congr rfl fun y' _ => ?_
          rw [abs_mul, abs_of_nonneg (hker0 y y'), habs]
        calc g y * ∑ y', kernel q (damp w i η) y y' * g y'
            ≤ |g y * ∑ y', kernel q (damp w i η) y y' * g y'| := le_abs_self _
          _ = g y ^ 2 * |∑ y', kernel q (damp w i η) y y' * g y'| := by rw [abs_mul, habs]
          _ ≤ g y ^ 2 * (1 / √(η / 2 * rankBelow q w i)) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (expect q fun y => g y ^ 2) * (1 / √(η / 2 * rankBelow q w i)) := by
        rw [expect, sum_mul]
        exact sum_congr rfl fun y _ => by ring

/-! ### The rank parameters -/

/-- The sum of `σ_j²` over all coordinates with weights at least as large, `i` included. -/
noncomputable def rankUpTo (q w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j with |w i| ≤ |w j|, sigma q j ^ 2

theorem rankUpTo_nonneg (q w : Fin n → ℝ) (i : Fin n) : 0 ≤ rankUpTo q w i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem rankUpTo_eq (q w : Fin n → ℝ) (i : Fin n) :
    rankUpTo q w i = sigma q i ^ 2 + rankBelow q w i := by
  have e : (univ.filter fun j => |w i| ≤ |w j|) = insert i (heavier w i) := by
    ext j
    simp only [heavier, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases hj : j = i
      · exact Or.inl hj
      · exact Or.inr ⟨hj, h⟩
    · rintro (rfl | ⟨-, h⟩)
      · exact le_rfl
      · exact h
  rw [rankUpTo, e, sum_insert, rankBelow]
  simp [heavier]

theorem sum_rankParam_le (q w : Fin n → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i, sigma q i ^ 2 * rankParam (rankUpTo q w) m i ≤ m := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ s : Finset (Fin n), ∑ i ∈ s, sigma q i ^ 2 *
      ((m : ℝ) / (m + ∑ j ∈ s with |w i| ≤ |w j|, sigma q j ^ 2)) ^ 2 ≤
      m * (∑ i ∈ s, sigma q i ^ 2) / (m + ∑ i ∈ s, sigma q i ^ 2) := by
    intro s
    induction s using Finset.induction_on_max_value (fun i => -|w i|) with
    | empty => simp
    | insert a s ha hmax ih =>
      set T := ∑ i ∈ s, sigma q i ^ 2 with hT
      have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
      set u := sigma q a ^ 2 with hu
      have hu0 : 0 ≤ u := sq_nonneg _
      rw [sum_insert ha, sum_insert ha, ← hT, ← hu]
      have h1 : ∑ j ∈ insert a s with |w a| ≤ |w j|, sigma q j ^ 2 = u + T := by
        rw [filter_true_of_mem, sum_insert ha]
        intro j hj
        rcases mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := hmax j hj
          linarith
      rw [h1]
      have h2 : ∑ i ∈ s, sigma q i ^ 2 *
          ((m : ℝ) / (m + ∑ j ∈ insert a s with |w i| ≤ |w j|, sigma q j ^ 2)) ^ 2 ≤
          m * T / (m + T) := by
        refine le_trans (sum_le_sum fun i _ => ?_) ih
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h3 : ∑ j ∈ s with |w i| ≤ |w j|, sigma q j ^ 2 ≤
            ∑ j ∈ insert a s with |w i| ≤ |w j|, sigma q j ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_insert a s))
            fun _ _ _ => sq_nonneg _
        have h4 : 0 ≤ ∑ j ∈ s with |w i| ≤ |w j|, sigma q j ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        gcongr
      have h5 : u * ((m : ℝ) / (m + (u + T))) ^ 2 + m * T / (m + T) ≤
          m * (u + T) / (m + (u + T)) := by
        have e : m * (u + T) / (m + (u + T)) - m * T / (m + T) -
            u * ((m : ℝ) / (m + (u + T))) ^ 2 =
            m ^ 2 * u ^ 2 / ((m + T) * (m + (u + T)) ^ 2) := by
          field_simp
          ring
        have h6 : 0 ≤ (m : ℝ) ^ 2 * u ^ 2 / ((m + T) * (m + (u + T)) ^ 2) := by positivity
        linarith
      linarith
  have h := key univ
  have hT0 : 0 ≤ ∑ i, sigma q i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The rank lemma -/

/-- The logarithm through powers of four. -/
theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) {J : ℕ} (hJ : x < 4 ^ J) :
    Real.log (1 + x) ≤
      Real.log 4 * (1 + ∑ j ∈ range J, if (4 : ℝ) ^ j ≤ x then (1 : ℝ) else 0) := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsum0 : 0 ≤ ∑ j ∈ range J, if (4 : ℝ) ^ j ≤ x then (1 : ℝ) else 0 :=
    sum_nonneg fun j _ => by split_ifs <;> norm_num
  rcases lt_or_ge x 1 with h | h
  · have h1 := Real.log_le_log (by linarith) (by linarith : 1 + x ≤ 4)
    nlinarith
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h (by norm_num : (1 : ℝ) < 4)
    have hkJ : k < J := by
      by_contra hcon
      push Not at hcon
      have : (4 : ℝ) ^ J ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hcon
      linarith
    have hcount : (k : ℝ) + 1 ≤ ∑ j ∈ range J, if (4 : ℝ) ^ j ≤ x then (1 : ℝ) else 0 := by
      calc (k : ℝ) + 1 = ∑ j ∈ range (k + 1), if (4 : ℝ) ^ j ≤ x then (1 : ℝ) else 0 := by
            rw [sum_congr rfl fun j hj => if_pos ?_]
            · simp
            · have : (4 : ℝ) ^ j ≤ 4 ^ k :=
                pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hj))
              linarith
        _ ≤ ∑ j ∈ range J, if (4 : ℝ) ^ j ≤ x then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => by
              split_ifs <;> norm_num
    have h1 : 1 + x ≤ 4 ^ (k + 2) := by
      have e : (4 : ℝ) ^ (k + 2) = 4 ^ (k + 1) * 4 := pow_succ _ _
      rw [e]
      linarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    nlinarith

theorem sum_half_pow_le_two (J : ℕ) : ∑ j ∈ range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∑ j ∈ range J, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2) ^ J := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) < (1 / 2) ^ J := by positivity
  linarith

/-- **The rank lemma.** -/
theorem rank_lemma (hq : ∀ i, 0 < q i ∧ q i < 1) (w : Fin n → ℝ) (θ : ℝ) (i : Fin n) :
    ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S,
      fourier q (ltf w θ) S ^ 2 * Real.log (1 + 2 * rankUpTo q w i / #S) ≤
      33 * Real.log 4 * defect q (ltf w θ) i := by
  set f := ltf w θ with hf
  set P : Finset (Fin n) → ℝ := fun S => fourier q f S ^ 2 with hP
  have hP0 : ∀ S, 0 ≤ P S := fun S => sq_nonneg _
  set Fam := univ.filter fun S : Finset (Fin n) => i ∈ S ∧ 2 ≤ #S with hFam
  have hdef : ∑ S ∈ Fam, P S = defect q f i := sum_mem_two hq f i
  have hdef0 : 0 ≤ defect q f i := by
    rw [← hdef]; exact sum_nonneg fun S _ => hP0 S
  have hlog4 : 1 < Real.log 4 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  set Λ := rankUpTo q w i with hΛ
  have hΛ0 : 0 ≤ Λ := rankUpTo_nonneg q w i
  have hbound : ∀ c : ℝ, (∀ S ∈ Fam, Real.log (1 + 2 * Λ / #S) ≤ c) → c ≤ 33 * Real.log 4 →
      ∑ S ∈ Fam, P S * Real.log (1 + 2 * Λ / #S) ≤ 33 * Real.log 4 * defect q f i := by
    intro c hc hc'
    calc ∑ S ∈ Fam, P S * Real.log (1 + 2 * Λ / #S) ≤ ∑ S ∈ Fam, P S * c :=
          sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hc S hS) (hP0 S)
      _ = defect q f i * c := by rw [← sum_mul, hdef]
      _ ≤ 33 * Real.log 4 * defect q f i := by nlinarith
  rcases lt_or_ge Λ 9 with hsmall | hlarge
  · -- a small rank
    refine hbound (Real.log 10) (fun S hS => ?_) ?_
    · have hcard : (2 : ℝ) ≤ #S := by exact_mod_cast (mem_filter.1 hS).2.2
      have h1 : 2 * Λ / #S ≤ 9 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h2 : 0 ≤ 2 * Λ / #S := by positivity
      exact Real.log_le_log (by linarith) (by linarith)
    · have h1 : Real.log 10 ≤ Real.log (4 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
  -- the main case
  have hσ1 := sigma_sq_le_one hq i
  have hσ0 : 0 < sigma q i ^ 2 := by have := sigma_pos hq i; positivity
  set Λ' := rankBelow q w i with hΛ'
  have hΛeq : Λ = sigma q i ^ 2 + Λ' := rankUpTo_eq q w i
  have hΛ'8 : 8 ≤ Λ' := by linarith
  have hΛ'0 : 0 < Λ' := by linarith
  set ρ := expect q fun y => deriv f i y ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := expect_nonneg hq fun y => sq_nonneg _
  have hpiv := pivotal_ltf w θ i
  have hdefρ : defect q f i = sigma q i ^ 2 * (ρ - ρ ^ 2) := by
    rw [defect, hpiv.expect_sq]
  -- the influence is at most one half
  have hρhalf : ρ ≤ 1 / 2 := by
    have h1 := noise_le (θ := θ) hq one_pos le_rfl hΛ'0
    have h2 : ρ ^ 2 ≤ ∑ T : Finset (Fin n), fourier q (deriv (ltf w θ) i) T ^ 2 *
        ∏ j ∈ T, damp w i 1 j := by
      have h3 : fourier q (deriv (ltf w θ) i) ∅ ^ 2 * ∏ j ∈ (∅ : Finset (Fin n)), damp w i 1 j =
          ρ ^ 2 := by
        rw [prod_empty, mul_one, fourier_empty, hpiv.expect_sq]
      rw [← h3]
      refine single_le_sum (f := fun T => fourier q (deriv (ltf w θ) i) T ^ 2 *
        ∏ j ∈ T, damp w i 1 j) (fun T _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => ?_))
        (mem_univ ∅)
      rw [damp]
      split_ifs <;> norm_num
    have h3 : 1 / √(1 / 2 * rankBelow q w i) ≤ 1 / 2 := by
      have h4 : 2 ≤ √(1 / 2 * rankBelow q w i) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← hΛ']
        linarith
      exact one_div_le_one_div_of_le two_pos h4
    have h4 : ρ ^ 2 ≤ ρ * (1 / 2) := h2.trans (h1.trans (by gcongr))
    by_contra hcon
    push Not at hcon
    nlinarith
  have hI : sigma q i ^ 2 * ρ ≤ 2 * defect q f i := by
    rw [hdefρ]
    nlinarith [mul_nonneg hσ0.le hρ0]
  -- the sets of small size
  have htail : ∀ j : ℕ, ∑ S ∈ Fam, P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0) ≤
      16 * defect q f i * (1 / 2) ^ j := by
    intro j
    set a := 2 * Λ / 4 ^ j with ha
    have h4j : (0 : ℝ) < 4 ^ j := by positivity
    have hiff : ∀ S ∈ Fam, ((4 : ℝ) ^ j ≤ 2 * Λ / #S ↔ (#S : ℝ) ≤ a) := by
      intro S hS
      have hcard : (2 : ℝ) ≤ #S := by exact_mod_cast (mem_filter.1 hS).2.2
      rw [le_div_iff₀ (by linarith), ha, le_div_iff₀ h4j, mul_comm]
    rcases lt_or_ge a 2 with ha2 | ha2
    · refine le_trans (le_of_eq (sum_eq_zero fun S hS => ?_)) (by positivity)
      have hcard : (2 : ℝ) ≤ #S := by exact_mod_cast (mem_filter.1 hS).2.2
      rw [if_neg, mul_zero]
      rw [hiff S hS]
      linarith
    set η := 1 / (2 * a) with hη
    have ha0 : 0 < a := by linarith
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
    have hstep : ∀ S ∈ Fam, P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0) ≤
        2 * (P S * ∏ k ∈ S.erase i, damp w i η k) := by
      intro S hS
      have hdamp : (1 - η) ^ #S ≤ ∏ k ∈ S.erase i, damp w i η k := by
        calc (1 - η) ^ #S ≤ (1 - η) ^ #(S.erase i) :=
              pow_le_pow_of_le_one (by linarith) (by linarith) (card_le_card (erase_subset i S))
          _ = ∏ _k ∈ S.erase i, (1 - η) := by rw [prod_const]
          _ ≤ ∏ k ∈ S.erase i, damp w i η k := by
              refine prod_le_prod (fun k _ => by linarith) fun k _ => ?_
              rw [damp]
              split_ifs <;> linarith
      have hdamp0 : 0 ≤ ∏ k ∈ S.erase i, damp w i η k := prod_nonneg fun k _ => by
        rw [damp]
        split_ifs <;> linarith
      split_ifs with h
      · rw [hiff S hS] at h
        have h1 : 1 + (#S : ℝ) * (-η) ≤ (1 + -η) ^ #S :=
          one_add_mul_le_pow (by linarith) #S
        have h2 : (#S : ℝ) * η ≤ 1 / 2 := by
          calc (#S : ℝ) * η ≤ a * η := by gcongr
            _ = 1 / 2 := by rw [hη]; field_simp
        have h3 : 1 / 2 ≤ ∏ k ∈ S.erase i, damp w i η k := by
          refine le_trans ?_ hdamp
          have e : 1 - η = 1 + -η := by ring
          rw [e]
          linarith
        have := hP0 S
        nlinarith
      · rw [mul_zero]
        have := mul_nonneg (hP0 S) hdamp0
        linarith
    have hsumle : ∑ S ∈ Fam, P S * ∏ k ∈ S.erase i, damp w i η k ≤
        sigma q i ^ 2 * (ρ * (1 / √(η / 2 * Λ'))) := by
      calc ∑ S ∈ Fam, P S * ∏ k ∈ S.erase i, damp w i η k
          ≤ ∑ S : Finset (Fin n) with i ∈ S, P S * ∏ k ∈ S.erase i, damp w i η k := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => ?_
            · intro S hS
              exact mem_filter.2 ⟨mem_univ S, (mem_filter.1 hS).2.1⟩
            · refine mul_nonneg (hP0 S) (prod_nonneg fun k _ => ?_)
              rw [damp]
              split_ifs <;> linarith
        _ = sigma q i ^ 2 * ∑ T : Finset (Fin n), fourier q (deriv f i) T ^ 2 *
              ∏ k ∈ T, damp w i η k := sum_mem_fourier hq f i (damp w i η)
        _ ≤ sigma q i ^ 2 * (ρ * (1 / √(η / 2 * Λ'))) :=
            mul_le_mul_of_nonneg_left (noise_le (θ := θ) hq hη0 hη1 hΛ'0) hσ0.le
    have hsqrt : 1 / √(η / 2 * Λ') ≤ 4 * (1 / 2) ^ j := by
      have hpow : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [div_pow, one_pow]
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      have h3 : 2 ^ j / 4 ≤ √(η / 2 * Λ') := by
        refine Real.le_sqrt_of_sq_le ?_
        have e1 : η / 2 * Λ' = Λ' * 4 ^ j / (8 * Λ) := by
          rw [hη, ha]
          field_simp
          ring
        have e2 : ((2 : ℝ) ^ j / 4) ^ 2 = 4 ^ j / 16 := by
          rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul]
          norm_num
        have e3 : 0 ≤ (4 : ℝ) ^ j * (16 * Λ' - 8 * Λ) := mul_nonneg h4j.le (by linarith)
        rw [e1, e2, div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      rw [hpow, mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) h2j]
      linarith
    calc ∑ S ∈ Fam, P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0)
        ≤ ∑ S ∈ Fam, 2 * (P S * ∏ k ∈ S.erase i, damp w i η k) := sum_le_sum hstep
      _ = 2 * ∑ S ∈ Fam, P S * ∏ k ∈ S.erase i, damp w i η k := by rw [mul_sum]
      _ ≤ 2 * (sigma q i ^ 2 * (ρ * (4 * (1 / 2) ^ j))) := by
          have h5 : sigma q i ^ 2 * (ρ * (1 / √(η / 2 * Λ'))) ≤
              sigma q i ^ 2 * (ρ * (4 * (1 / 2) ^ j)) := by gcongr
          linarith
      _ = 8 * (sigma q i ^ 2 * ρ) * (1 / 2) ^ j := by ring
      _ ≤ 8 * (2 * defect q f i) * (1 / 2) ^ j := by gcongr
      _ = 16 * defect q f i * (1 / 2) ^ j := by ring
  -- the sum
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * Λ) (by norm_num : (1 : ℝ) < 4)
  have hlogS : ∀ S ∈ Fam, P S * Real.log (1 + 2 * Λ / #S) ≤ Real.log 4 * (P S +
      ∑ j ∈ range J, P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0)) := by
    intro S hS
    have hcard : (2 : ℝ) ≤ #S := by exact_mod_cast (mem_filter.1 hS).2.2
    have hx0 : 0 ≤ 2 * Λ / #S := by positivity
    have hxJ : 2 * Λ / #S < 4 ^ J := by
      refine lt_of_le_of_lt ?_ hJ
      exact div_le_self (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (log_one_add_le hx0 hxJ) (hP0 S)
    refine h1.trans (le_of_eq ?_)
    rw [← mul_sum]
    ring
  have hfin := sum_le_sum hlogS
  rw [← mul_sum, sum_add_distrib, hdef, sum_comm] at hfin
  have hsum2 : ∑ j ∈ range J, ∑ S ∈ Fam,
      P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0) ≤ 32 * defect q f i := by
    calc ∑ j ∈ range J, ∑ S ∈ Fam,
          P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0)
        ≤ ∑ j ∈ range J, 16 * defect q f i * (1 / 2) ^ j := sum_le_sum fun j _ => htail j
      _ = 16 * defect q f i * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
      _ ≤ 16 * defect q f i * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two J) (by linarith)
      _ = 32 * defect q f i := by ring
  have hfin2 : Real.log 4 * (defect q f i + ∑ j ∈ range J, ∑ S ∈ Fam,
      P S * (if (4 : ℝ) ^ j ≤ 2 * Λ / #S then (1 : ℝ) else 0)) ≤
      33 * Real.log 4 * defect q f i := by nlinarith
  exact hfin.trans hfin2

end ThresholdEntropy
