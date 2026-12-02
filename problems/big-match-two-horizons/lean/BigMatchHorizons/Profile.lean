import BigMatchHorizons.Model

open scoped BigOperators
open Finset

namespace BigMatchHorizons

noncomputable def stepMass (k : ℕ) (a b c : ℝ) (i : ℕ) : ℝ :=
  if i < k then a else if i = k then b else c

theorem mass_step_of_le (k i : ℕ) (a b c : ℝ) (h : i ≤ k) :
    mass (stepMass k a b c) i = i * a := by
  unfold mass
  calc
    (∑ j ∈ range i, stepMass k a b c j) = ∑ _j ∈ range i, a := by
      apply sum_congr rfl
      intro j hj
      simp [stepMass, (mem_range.mp hj).trans_le h]
    _ = i * a := by simp

theorem mass_step_of_lt (k i : ℕ) (a b c : ℝ) (h : k < i) :
    mass (stepMass k a b c) i = k * a + b + ((i : ℝ) - k - 1) * c := by
  have hs : k + 1 ≤ i := h
  unfold mass
  rw [← sum_range_add_sum_Ico _ hs, sum_range_succ]
  change mass (stepMass k a b c) k + stepMass k a b c k +
    (∑ j ∈ Ico (k + 1) i, stepMass k a b c j) = _
  rw [mass_step_of_le k k a b c le_rfl]
  have htail : (∑ j ∈ Ico (k + 1) i, stepMass k a b c j) =
      ((i : ℝ) - k - 1) * c := by
    calc
      _ = ∑ _j ∈ Ico (k + 1) i, c := by
        apply sum_congr rfl
        intro j hj
        have hj' : k < j := (mem_Ico.mp hj).1
        simp [stepMass, not_lt_of_ge hj'.le, ne_of_gt hj']
      _ = _ := by
        simp [Nat.card_Ico, Nat.cast_sub hs, Nat.cast_add, sub_add_eq_sub_sub]
  rw [htail]
  simp [stepMass]

noncomputable def unitMass (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def filling (n k : ℕ) (r : ℝ) : ℕ → ℝ := stepMass k (unitMass n) r 0

noncomputable def dualWeight (n k i : ℕ) : ℝ :=
  if i < k then
    (((n : ℝ) - k) * ((n : ℝ) - k + 1)) /
      (((n : ℝ) - i) * ((n : ℝ) - i + 1))
  else 1

theorem dualWeight_range {n k i : ℕ} (hk : k < n) :
    0 ≤ dualWeight n k i ∧ dualWeight n k i ≤ 1 := by
  unfold dualWeight
  split_ifs with hi
  · have h₁ : (k : ℝ) < n := by exact_mod_cast hk
    have h₂ : (i : ℝ) < k := by exact_mod_cast hi
    have hden : 0 < ((n : ℝ) - i) * ((n : ℝ) - i + 1) :=
      mul_pos (by linarith) (by linarith)
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
    · apply (div_le_one hden).mpr
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · norm_num

theorem dualWeight_next {n k i : ℕ} (hk : k < n) (hi : i < k) :
    ((n : ℝ) - i + 1) * dualWeight n k i =
      ((n : ℝ) - i - 1) * dualWeight n k (i + 1) := by
  have h₁ : (k : ℝ) < n := by exact_mod_cast hk
  have h₂ : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hi
  have h₃ : (i : ℝ) < n := by linarith
  have h₄ : 0 < (n : ℝ) - i - 1 := by linarith
  have hi' : i + 1 ≤ k := hi
  by_cases he : i + 1 < k
  · simp only [dualWeight, if_pos hi, if_pos he, Nat.cast_add, Nat.cast_one]
    have ha : (n : ℝ) - ((i : ℝ) + 1) = (n : ℝ) - i - 1 := by ring
    rw [ha]
    field_simp [ne_of_gt h₄, show (n : ℝ) - i ≠ 0 by linarith,
      show (n : ℝ) - i + 1 ≠ 0 by linarith,
      show (n : ℝ) - i - 1 + 1 ≠ 0 by linarith]
    ring
  · simp only [dualWeight, if_pos hi, if_neg he, mul_one]
    have he' : (k : ℝ) = (i : ℝ) + 1 := by
      exact_mod_cast (le_antisymm (le_of_not_gt he) hi')
    rw [he']
    field_simp [show (n : ℝ) - i ≠ 0 by linarith,
      show (n : ℝ) - i + 1 ≠ 0 by linarith]
    ring

noncomputable def dualCoefficient (n k i : ℕ) : ℝ :=
  ((n : ℝ) - i + 1) * dualWeight n k i +
    (mass (dualWeight n k) n - mass (dualWeight n k) (i + 1))

theorem dualCoefficient_eq_tail {n k i : ℕ} (hki : k ≤ i) (hin : i < n) :
    dualCoefficient n k i = 2 * ((n : ℝ) - i) := by
  unfold dualCoefficient mass
  rw [← sum_Ico_eq_sub _ (Nat.succ_le_of_lt hin)]
  have heq : (∑ j ∈ Ico (i + 1) n, dualWeight n k j) =
      (n : ℝ) - i - 1 := by
    calc
      _ = ∑ _j ∈ Ico (i + 1) n, (1 : ℝ) := by
        apply sum_congr rfl
        intro j hj
        have hkj : k ≤ j := hki.trans ((Nat.le_succ i).trans (mem_Ico.mp hj).1)
        simp [dualWeight, not_lt_of_ge hkj]
      _ = _ := by
        simp [Nat.card_Ico, Nat.cast_sub (Nat.succ_le_of_lt hin), Nat.cast_add,
          sub_add_eq_sub_sub]
  rw [heq]
  simp only [dualWeight, if_neg (not_lt_of_ge hki), mul_one]
  ring

theorem dualCoefficient_eq_next {n k i : ℕ} (hk : k < n) (hi : i < k) :
    dualCoefficient n k i = dualCoefficient n k (i + 1) := by
  unfold dualCoefficient
  rw [mass_succ (dualWeight n k) (i + 1), dualWeight_next hk hi]
  push_cast
  ring

theorem dualCoefficient_eq_prefix {n k i : ℕ} (hk : k < n) (hi : i ≤ k) :
    dualCoefficient n k i = 2 * ((n : ℝ) - k) := by
  obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing i with
  | zero =>
    have hik : i = k := by omega
    subst i
    exact dualCoefficient_eq_tail le_rfl hk
  | succ d ih =>
    have hik : i < k := by omega
    rw [dualCoefficient_eq_next hk hik]
    exact ih (by omega) (by omega)

theorem dualCoefficient_le {n k i : ℕ} (hk : k < n) (hi : i < n) :
    dualCoefficient n k i ≤ 2 * ((n : ℝ) - k) := by
  by_cases hik : i ≤ k
  · exact (dualCoefficient_eq_prefix hk hik).le
  · rw [dualCoefficient_eq_tail (le_of_not_ge hik) hi]
    have hcast : (k : ℝ) ≤ i := by exact_mod_cast le_of_not_ge hik
    linarith

theorem weighted_coefficients (p : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range n, dualWeight n k i * coefficient p n i) =
      mass (dualWeight n k) n - ∑ i ∈ range n, p i * dualCoefficient n k i := by
  have hcomm : (∑ i ∈ range n, dualWeight n k i * coefficient p n i) =
      ∑ i ∈ range n, coefficient p n i * dualWeight n k i := by
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hcomm, ← expectedTotal_eq]
  unfold expectedTotal stoppedPayoff survival
  have hlocal (i : ℕ) :
      p i * (mass (dualWeight n k) i - ((n : ℝ) - i) * dualWeight n k i) =
        p i * mass (dualWeight n k) n - p i * dualCoefficient n k i := by
    unfold dualCoefficient
    rw [mass_succ]
    ring
  simp_rw [hlocal, sum_sub_distrib, ← sum_mul]
  change mass p n * mass (dualWeight n k) n -
    (∑ i ∈ range n, p i * dualCoefficient n k i) +
    (1 - mass p n) * mass (dualWeight n k) n = _
  ring

theorem weighted_le_loss (p : ℕ → ℝ) (n k : ℕ) (hk : k < n) :
    (∑ i ∈ range n, dualWeight n k i * coefficient p n i) ≤
      ∑ i ∈ range n, |coefficient p n i| := by
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (dualWeight_range hk).1).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (dualWeight_range (i := i) hk).2 (abs_nonneg (coefficient p n i)))

theorem prefix_dual_lower {p : ℕ → ℝ} {n k : ℕ} (hk : k < n)
    (hp : ∀ i < n, 0 ≤ p i) :
    mass (dualWeight n k) n - 2 * ((n : ℝ) - k) * mass p n ≤
      ∑ i ∈ range n, |coefficient p n i| := by
  have h : (∑ i ∈ range n, p i * dualCoefficient n k i) ≤
      2 * ((n : ℝ) - k) * mass p n := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (2 * _) (p i)]
    exact mul_le_mul_of_nonneg_left (dualCoefficient_le hk (mem_range.mp hi))
      (hp i (mem_range.mp hi))
  rw [← sub_le_sub_iff_left (mass (dualWeight n k) n)] at h
  exact h.trans ((weighted_coefficients p n k).symm ▸ weighted_le_loss p n k hk)

theorem unitMass_pos (n : ℕ) : 0 < unitMass n := by
  unfold unitMass
  positivity

theorem unitMass_mul (n : ℕ) : ((n : ℝ) + 1) * unitMass n = 1 := by
  unfold unitMass
  field_simp

theorem filling_nonneg {n k i : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ filling n k r i := by
  unfold filling stepMass
  split_ifs
  · exact (unitMass_pos n).le
  · exact hr
  · exact le_rfl

theorem filling_mass {n k : ℕ} {r : ℝ} (hk : k < n) :
    mass (filling n k r) n = k * unitMass n + r := by
  simp [filling, mass_step_of_lt k n _ _ _ hk]

theorem filling_feasible {n k : ℕ} {r : ℝ} (hk : k < n)
    (hr : 0 ≤ r) (hq : k * unitMass n + r ≤ 1) : feasible (filling n k r) n :=
  ⟨fun _ _ => filling_nonneg hr, (filling_mass hk).trans_le hq⟩

theorem filling_coefficient_prefix {n k i : ℕ} {r : ℝ} (hi : i < k) :
    coefficient (filling n k r) n i = 0 := by
  unfold coefficient survival filling
  rw [mass_step_of_le _ _ _ _ _ hi.le]
  simp only [stepMass, if_pos hi]
  linarith [unitMass_mul n]

theorem filling_coefficient_mid (n k : ℕ) (r : ℝ) :
    coefficient (filling n k r) n k = 1 - k * unitMass n - ((n : ℝ) - k + 1) * r := by
  unfold coefficient survival filling
  rw [mass_step_of_le _ _ _ _ _ le_rfl]
  simp [stepMass]

theorem filling_coefficient_tail {n k i : ℕ} {r : ℝ} (hi : k < i) :
    coefficient (filling n k r) n i = 1 - k * unitMass n - r := by
  unfold coefficient survival filling
  rw [mass_step_of_lt _ _ _ _ _ hi]
  simp [stepMass, not_lt_of_ge hi.le, ne_of_gt hi, sub_sub]

theorem filling_optimal_sum {n k : ℕ} {r : ℝ} (hk : k < n)
    (hr' : r ≤ unitMass n) :
    (∑ i ∈ range n, |coefficient (filling n k r) n i|) =
      ((n : ℝ) - k) * (1 - k * unitMass n - 2 * r) := by
  have hk' : k + 1 ≤ n := hk
  have hkR : (k : ℝ) < n := by exact_mod_cast hk
  have hq : k * unitMass n + r ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)
      (unitMass_pos n).le
    linarith [unitMass_mul n]
  have hmid : 0 ≤ 1 - k * unitMass n - ((n : ℝ) - k + 1) * r := by
    have hmul := mul_le_mul_of_nonneg_left hr' (show 0 ≤ (n : ℝ) - k + 1 by linarith)
    linarith [unitMass_mul n]
  have htail : 0 ≤ 1 - k * unitMass n - r := by linarith
  rw [← sum_range_add_sum_Ico _ hk', sum_range_succ, filling_coefficient_mid, abs_of_nonneg hmid]
  have hz : (∑ i ∈ range k, |coefficient (filling n k r) n i|) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [filling_coefficient_prefix (mem_range.mp hi), abs_zero]
  have he : (∑ i ∈ Ico (k + 1) n, |coefficient (filling n k r) n i|) =
      ((n : ℝ) - k - 1) * (1 - k * unitMass n - r) := by
    calc
      _ = ∑ _i ∈ Ico (k + 1) n, (1 - k * unitMass n - r) := by
        apply sum_congr rfl
        intro i hi
        rw [filling_coefficient_tail ((mem_Ico.mp hi).1 : k < i), abs_of_nonneg htail]
      _ = _ := by
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk',
          Nat.cast_add, Nat.cast_one]
        ring
  rw [hz, he]
  ring

theorem filling_dual_tight {n k : ℕ} {r : ℝ} (hk : k < n)
    (hr' : r ≤ unitMass n) :
    mass (dualWeight n k) n - 2 * ((n : ℝ) - k) * mass (filling n k r) n =
      ∑ i ∈ range n, |coefficient (filling n k r) n i| := by
  have hkR : (k : ℝ) < n := by exact_mod_cast hk
  have hq : k * unitMass n + r ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)
      (unitMass_pos n).le
    linarith [unitMass_mul n]
  have hmid : 0 ≤ 1 - k * unitMass n - ((n : ℝ) - k + 1) * r := by
    have hmul := mul_le_mul_of_nonneg_left hr' (show 0 ≤ (n : ℝ) - k + 1 by linarith)
    linarith [unitMass_mul n]
  have htail : 0 ≤ 1 - k * unitMass n - r := by linarith
  have hcoeff :
      (∑ i ∈ range n, filling n k r i * dualCoefficient n k i) =
        2 * ((n : ℝ) - k) * mass (filling n k r) n := by
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ k
    · rw [dualCoefficient_eq_prefix hk hi, mul_comm]
    · have hz : filling n k r i = 0 := by
        simp [filling, stepMass, not_lt_of_ge (le_of_not_ge hi), ne_of_gt (lt_of_not_ge hi)]
      rw [hz, zero_mul, mul_zero]
  rw [← hcoeff, ← weighted_coefficients]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < k
  · rw [filling_coefficient_prefix hi, mul_zero, abs_zero]
  · simp only [dualWeight, if_neg hi, one_mul]
    apply (abs_of_nonneg _).symm
    rcases eq_or_lt_of_le (le_of_not_gt hi) with he | he
    · subst i
      rw [filling_coefficient_mid]
      exact hmid
    · rw [filling_coefficient_tail he]
      exact htail

noncomputable def profilePiece (n k : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) - k) * (1 - k * unitMass n - 2 * r) / n

theorem exact_profile_piece {n k : ℕ} {r : ℝ} (hk : k < n)
    (hr : 0 ≤ r) (hr' : r ≤ unitMass n) :
    IsLeast {v | ∃ p : ℕ → ℝ, feasible p n ∧ mass p n = k * unitMass n + r ∧
      v = loss p n} (profilePiece n k r) := by
  have hkR : (k : ℝ) < n := by exact_mod_cast hk
  have hq : k * unitMass n + r ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)
      (unitMass_pos n).le
    linarith [unitMass_mul n]
  refine ⟨⟨filling n k r, filling_feasible hk hr hq, filling_mass hk, ?_⟩, ?_⟩
  · unfold loss profilePiece
    rw [filling_optimal_sum hk hr']
  · rintro v ⟨p, hp, hmass, rfl⟩
    unfold loss profilePiece
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := prefix_dual_lower hk hp.1
    rw [hmass, ← filling_mass (r := r) hk, filling_dual_tight hk hr',
      filling_optimal_sum hk hr'] at h
    exact h

theorem profile_join (n k : ℕ) :
    profilePiece n k (unitMass n) = profilePiece n (k + 1) 0 := by
  unfold profilePiece
  congr 1
  push_cast
  nlinarith [unitMass_mul n]

theorem weighted_ge_neg_loss (p : ℕ → ℝ) (n k : ℕ) (hk : k < n) :
    -(∑ i ∈ range n, |coefficient p n i|) ≤
      ∑ i ∈ range n, dualWeight n k i * coefficient p n i := by
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  calc
    -|coefficient p n i| ≤ dualWeight n k i * (-|coefficient p n i|) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonpos_right (dualWeight_range (i := i) hk).2
          (neg_nonpos.mpr (abs_nonneg (coefficient p n i)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le _) (dualWeight_range hk).1

theorem exact_profile_above {n : ℕ} {q : ℝ} (hn : 0 < n)
    (hq : n * unitMass n ≤ q) (hq' : q ≤ 1) :
    IsLeast {v | ∃ p : ℕ → ℝ, feasible p n ∧ mass p n = q ∧ v = loss p n}
      (2 * (q - n * unitMass n) / n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := k + 1
  have hk : k < n := Nat.lt_succ_self _
  have hkR : (n : ℝ) - k = 1 := by dsimp [n]; push_cast; ring
  change (n : ℝ) * unitMass n ≤ q at hq
  change IsLeast _ (2 * (q - (n : ℝ) * unitMass n) / n)
  have hconst (p : ℕ → ℝ) :
      (∑ i ∈ range n, p i * dualCoefficient n k i) = 2 * mass p n := by
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [dualCoefficient_eq_prefix hk hi', hkR]
    ring
  have hmassdual : mass (dualWeight n k) n = 2 * (n : ℝ) * unitMass n := by
    have hh := filling_dual_tight hk le_rfl
    rw [filling_optimal_sum hk le_rfl, filling_mass hk, hkR] at hh
    have hnR : (n : ℝ) = k + 1 := by dsimp [n]; push_cast; ring
    rw [hnR]
    have hunit : (k + 2) * unitMass n = 1 := by
      have h := unitMass_mul n
      rw [hnR] at h
      nlinarith [h]
    linarith
  let r := q - k * unitMass n
  have hr : 0 ≤ r := by
    dsimp [r]
    have h := unitMass_pos n
    have hnR : (n : ℝ) = k + 1 := by dsimp [n]; push_cast; ring
    rw [hnR] at hq
    linarith
  have hm : mass (filling n k r) n = q := by
    rw [filling_mass hk]
    dsimp [r]
    ring
  refine ⟨⟨filling n k r, ⟨fun _ _ => filling_nonneg hr, hm.trans_le hq'⟩, hm, ?_⟩, ?_⟩
  · unfold loss
    congr 1
    rw [sum_range_succ]
    have hz : (∑ i ∈ range k, |coefficient (filling n k r) n i|) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [filling_coefficient_prefix (mem_range.mp hi), abs_zero]
    rw [hz, zero_add, filling_coefficient_mid, hkR]
    have hunit : ((k : ℝ) + 2) * unitMass n = 1 := by
      have h := unitMass_mul n
      have hnR : (n : ℝ) = k + 1 := by dsimp [n]; push_cast; ring
      rw [hnR] at h
      linarith
    have hnR : (n : ℝ) = k + 1 := by dsimp [n]; push_cast; ring
    rw [hnR] at hq ⊢
    dsimp [r]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rintro v ⟨p, _hp, hm', rfl⟩
    unfold loss
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := weighted_ge_neg_loss p n k hk
    rw [weighted_coefficients, hconst p, hmassdual, hm'] at h
    linarith

end BigMatchHorizons
