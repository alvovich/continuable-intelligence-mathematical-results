import GaussianLine.Sieve
import GaussianLine.Product

/-!
# Moments over an interval
-/

set_option autoImplicit false

namespace GaussianLine

open Finset

open Classical in
/-- The second moment of the reciprocal of the sifted density. -/
theorem moment_gain (N n : ℕ) (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ numClass p) :
    ∑ x ∈ Ico (0 : ℤ) N, ∏ p ∈ oddPrimes n, (if Marked R p x then 1 + gain p else 1)
      ≤ 219 / 100 * N + 4 ^ n := by
  have hpr : ∀ D ∈ (oddPrimes n).powerset, ∀ p ∈ D, p.Prime ∧ p ≠ 2 := fun D hD p hp =>
    (mem_oddPrimes.1 (mem_powerset.1 hD hp)).2
  have e1 : ∀ x : ℤ, ∏ p ∈ oddPrimes n, (if Marked R p x then 1 + gain p else 1)
      = ∑ D ∈ (oddPrimes n).powerset,
        if ∀ p ∈ D, Marked R p x then ∏ p ∈ D, gain p else 0 := by
    intro x
    have : ∀ p ∈ oddPrimes n, (if Marked R p x then 1 + gain p else 1)
        = 1 + (if Marked R p x then gain p else 0) := by
      intro p _
      split_ifs <;> simp
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun D _ => prod_ite_zero
  rw [sum_congr rfl fun x _ => e1 x, sum_comm]
  have e2 : ∀ D ∈ (oddPrimes n).powerset,
      (∑ x ∈ Ico (0 : ℤ) N, if ∀ p ∈ D, Marked R p x then ∏ p ∈ D, gain p else 0)
      ≤ N * ∏ p ∈ D, ((numClass p : ℝ) * gain p / p) + ∏ p ∈ D, ((numClass p : ℝ) * gain p) := by
    intro D hD
    have hg : 0 ≤ ∏ p ∈ D, gain p := prod_nonneg fun p hp =>
      gain_nonneg (three_le (hpr D hD p hp).1 (hpr D hD p hp).2)
    have h := card_marked N R numClass hR D (fun p hp => (hpr D hD p hp).1) 1 0 one_pos
      (fun p _ => Nat.coprime_one_right p)
    have h' : (#{x ∈ Ico (0 : ℤ) N | ∀ p ∈ D, Marked R p x} : ℝ)
        ≤ (∏ p ∈ D, (numClass p : ℝ)) * (N * ∏ p ∈ D, (1 / (p : ℝ)) + 1) := by
      simpa [Int.modEq_one] using h
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    calc _ ≤ (∏ p ∈ D, (numClass p : ℝ)) * (N * ∏ p ∈ D, (1 / (p : ℝ)) + 1)
          * ∏ p ∈ D, gain p := mul_le_mul_of_nonneg_right h' hg
      _ = _ := by
        have : ∏ p ∈ D, ((numClass p : ℝ) * gain p / p)
            = (∏ p ∈ D, (numClass p : ℝ)) * (∏ p ∈ D, gain p) * ∏ p ∈ D, (1 / (p : ℝ)) := by
          rw [← prod_mul_distrib, ← prod_mul_distrib]
          exact prod_congr rfl fun p _ => by ring
        rw [this, prod_mul_distrib]
        ring
  refine (sum_le_sum e2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← prod_one_add, ← prod_one_add]
  have h1 := prod_le n
  have h2 := prod_gain_le n
  have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- The primes in `[z, L)`, all odd. -/
def bigPrimes (z L : ℕ) : Finset ℕ := (oddPrimes L).filter fun p => z ≤ p

theorem mem_bigPrimes {z L p : ℕ} :
    p ∈ bigPrimes z L ↔ (p < L ∧ p.Prime ∧ p ≠ 2) ∧ z ≤ p := by
  simp [bigPrimes, mem_oddPrimes]

/-- The harmonic sum below `L`. -/
noncomputable def harm (L : ℕ) : ℝ := ∑ p ∈ range L, 1 / (p : ℝ)

theorem harm_nonneg (L : ℕ) : 0 ≤ harm L := sum_nonneg fun _ _ => by positivity

theorem sum_inv_le (z L : ℕ) : ∑ p ∈ bigPrimes z L, 1 / (p : ℝ) ≤ harm L := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  exact (filter_subset _ _).trans (filter_subset _ _)

theorem sum_inv_sq_le {z L : ℕ} (hz : 2 ≤ z) :
    ∑ p ∈ bigPrimes z L, 1 / (p : ℝ) ^ 2 ≤ 2 / (z : ℝ) := by
  have hsub : bigPrimes z L ⊆ Ico z (max z L) := by
    intro p hp
    obtain ⟨⟨h1, -⟩, h2⟩ := mem_bigPrimes.1 hp
    exact mem_Ico.2 ⟨h2, lt_max_of_lt_right h1⟩
  have key : ∀ m, z ≤ m → ∑ p ∈ Ico z m, 1 / (p : ℝ) ^ 2 ≤ 1 / ((z : ℝ) - 1) - 1 / (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm]
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hz.trans hm
      have : 1 / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / m := by
        rw [div_sub_div _ _ (by linarith) (by linarith),
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      push_cast
      rw [add_sub_cancel_right]
      linarith
  have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hmz : (z : ℝ) ≤ (max z L : ℕ) := by exact_mod_cast le_max_left z L
  calc _ ≤ ∑ p ∈ Ico z (max z L), 1 / (p : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / ((z : ℝ) - 1) - 1 / ((max z L : ℕ) - 1) := key _ (le_max_left _ _)
    _ ≤ 1 / ((z : ℝ) - 1) := by
        have : 0 ≤ 1 / (((max z L : ℕ) : ℝ) - 1) := by
          apply div_nonneg <;> linarith
        linarith
    _ ≤ 2 / z := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

open Classical in
/-- Marked integers for one prime. -/
theorem card_marked_one (N : ℕ) (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ numClass p) {p : ℕ}
    (hp : p.Prime) : (#{x ∈ Ico (0 : ℤ) N | Marked R p x} : ℝ) ≤ 2 * (N / p + 1) := by
  have h := card_marked N R (fun _ => 2) (fun q => (hR q).trans (numClass_le q)) {p}
    (by simpa using hp) 1 0 one_pos (fun p _ => Nat.coprime_one_right p)
  simpa [Int.modEq_one, div_eq_mul_inv] using h

open Classical in
/-- Marked integers for two primes. -/
theorem card_marked_two (N : ℕ) (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ numClass p) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (#{x ∈ Ico (0 : ℤ) N | Marked R p x ∧ Marked R q x} : ℝ) ≤ 4 * (N / (p * q) + 1) := by
  have h := card_marked N R (fun _ => 2) (fun q => (hR q).trans (numClass_le q)) {p, q}
    (by simp [hp, hq]) 1 0 one_pos (fun p _ => Nat.coprime_one_right p)
  rw [prod_pair hpq, prod_pair hpq] at h
  have e : (N : ℝ) / (p * q) = N / ((1 : ℕ) : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) := by
    push_cast
    field_simp
  rw [e]
  have e2 : (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 4 := by norm_num
  rw [e2] at h
  simpa [Int.modEq_one] using h

open Classical in
/-- First moment of the number of large marked primes. -/
theorem moment_omega (N z L : ℕ) (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ numClass p) :
    ∑ x ∈ Ico (0 : ℤ) N, (#{p ∈ bigPrimes z L | Marked R p x} : ℝ) ≤ 2 * N * harm L + 2 * L := by
  have e1 : ∑ x ∈ Ico (0 : ℤ) N, (#{p ∈ bigPrimes z L | Marked R p x} : ℝ)
      = ∑ p ∈ bigPrimes z L, (#{x ∈ Ico (0 : ℤ) N | Marked R p x} : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    exact sum_comm
  rw [e1]
  calc _ ≤ ∑ p ∈ bigPrimes z L, (2 * N * (1 / (p : ℝ)) + 2) := by
        refine sum_le_sum fun p hp => ?_
        have := card_marked_one N R hR (mem_bigPrimes.1 hp).1.2.1
        calc _ ≤ _ := this
          _ = _ := by ring
    _ = 2 * N * ∑ p ∈ bigPrimes z L, 1 / (p : ℝ) + 2 * #(bigPrimes z L) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (#_ : ℝ)]
    _ ≤ _ := by
        have hc : #(bigPrimes z L) ≤ L := by
          calc _ ≤ #(range L) := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
            _ = L := card_range L
        have hc' : (#(bigPrimes z L) : ℝ) ≤ L := by exact_mod_cast hc
        have := sum_inv_le z L
        gcongr

open Classical in
/-- Second moment of the sum of reciprocals of large marked primes. -/
theorem moment_recip (N : ℕ) {z : ℕ} (hz : 2 ≤ z) (L : ℕ) (R : ℕ → Finset ℤ)
    (hR : ∀ p, #(R p) ≤ numClass p) :
    ∑ x ∈ Ico (0 : ℤ) N, (∑ p ∈ bigPrimes z L, if Marked R p x then 1 / (p : ℝ) else 0) ^ 2
      ≤ 20 * N / z ^ 2 + 4 * harm L ^ 2 + 2 := by
  set P := bigPrimes z L with hP
  have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => (mem_bigPrimes.1 hp).1.2.1
  have hpz : ∀ p ∈ P, (z : ℝ) ≤ p := fun p hp => by exact_mod_cast (mem_bigPrimes.1 hp).2
  have e1 : ∀ x : ℤ, (∑ p ∈ P, if Marked R p x then 1 / (p : ℝ) else 0) ^ 2
      = ∑ p ∈ P, ∑ q ∈ P,
        if Marked R p x ∧ Marked R q x then 1 / (p : ℝ) * (1 / (q : ℝ)) else 0 := by
    intro x
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h1 : Marked R p x <;> by_cases h2 : Marked R q x <;> simp [h1, h2]
  rw [sum_congr rfl fun x _ => e1 x, sum_comm]
  simp_rw [sum_comm (s := Ico (0 : ℤ) N)]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e2 : ∀ p ∈ P, ∀ q ∈ P,
      (∑ x ∈ Ico (0 : ℤ) N,
        if Marked R p x ∧ Marked R q x then 1 / (p : ℝ) * (1 / (q : ℝ)) else 0)
      ≤ (4 * N * (1 / (p : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2)) + 4 * (1 / (p : ℝ) * (1 / (q : ℝ))))
        + if p = q then 2 * N / z * (1 / (p : ℝ) ^ 2) + 2 * (1 / (p : ℝ) ^ 2) else 0 := by
    intro p hp q hq
    have hp0 : (0 : ℝ) < p := by linarith [hpz p hp]
    have hq0 : (0 : ℝ) < q := by linarith [hpz q hq]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      have h := card_marked_one N R hR (hpr p hp)
      simp only [and_self, if_true]
      have h3 : (N : ℝ) / p ≤ N / z := by
        have := hpz p hp
        gcongr
      have h4 : (0 : ℝ) ≤ 4 * N * (1 / (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2))
          + 4 * (1 / (p : ℝ) * (1 / (p : ℝ))) := by positivity
      calc _ ≤ 2 * (N / p + 1) * (1 / (p : ℝ) * (1 / (p : ℝ))) := by gcongr
        _ ≤ 2 * (N / z + 1) * (1 / (p : ℝ) * (1 / (p : ℝ))) := by gcongr
        _ = 2 * N / z * (1 / (p : ℝ) ^ 2) + 2 * (1 / (p : ℝ) ^ 2) := by
          field_simp
        _ ≤ _ := by linarith
    · have h := card_marked_two N R hR (hpr p hp) (hpr q hq) hpq
      rw [if_neg hpq, add_zero]
      calc _ ≤ 4 * (N / (p * q) + 1) * (1 / (p : ℝ) * (1 / (q : ℝ))) := by gcongr
        _ = _ := by field_simp
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => e2 p hp q hq).trans ?_
  have e3 : ∑ p ∈ P, ∑ q ∈ P,
      ((4 * N * (1 / (p : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2)) + 4 * (1 / (p : ℝ) * (1 / (q : ℝ))))
        + if p = q then 2 * N / z * (1 / (p : ℝ) ^ 2) + 2 * (1 / (p : ℝ) ^ 2) else 0)
      = 4 * N * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 + 4 * (∑ p ∈ P, 1 / (p : ℝ)) ^ 2
        + (2 * N / z * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 + 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
    simp only [sum_add_distrib, sum_ite_eq, ← mul_sum, sq, sum_mul_sum]
    rw [sum_congr rfl fun p hp => if_pos hp, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [e3]
  have a1 := sum_inv_sq_le (L := L) hz
  have a2 := sum_inv_le z L
  have b1 : 0 ≤ ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := sum_nonneg fun _ _ => by positivity
  have b2 : 0 ≤ ∑ p ∈ P, 1 / (p : ℝ) := sum_nonneg fun _ _ => by positivity
  have b3 : (2 : ℝ) / z ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hz2
  calc _ ≤ 4 * N * (2 / (z : ℝ)) ^ 2 + 4 * harm L ^ 2 + (2 * N / z * (2 / z) + 2 * 1) := by
        gcongr
        exact a1.trans b3
    _ = _ := by
        field_simp
        ring

end GaussianLine
