import Mathlib

/-!
# The Euler product of the second moment
-/

set_option autoImplicit false

namespace GaussianLine

open Finset

/-- The odd primes below `n`. -/
def oddPrimes (n : ℕ) : Finset ℕ := (range n).filter fun p => p.Prime ∧ p ≠ 2

/-- The bound for the number of residue classes modulo `p`. -/
def numClass (p : ℕ) : ℕ := if p % 4 = 3 then 1 else 2

/-- The weight `(p / (p - 1)) ^ 2 - 1`. -/
noncomputable def gain (p : ℕ) : ℝ := ((p : ℝ) / (p - 1)) ^ 2 - 1

theorem mem_oddPrimes {n p : ℕ} : p ∈ oddPrimes n ↔ p < n ∧ p.Prime ∧ p ≠ 2 := by
  simp [oddPrimes]

theorem three_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

theorem gain_eq {p : ℕ} (hp : 3 ≤ p) : gain p = (2 * p - 1) / ((p : ℝ) - 1) ^ 2 := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [gain]
  field_simp
  ring

theorem gain_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ gain p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [gain_eq hp]
  apply div_nonneg <;> nlinarith

theorem numClass_le (p : ℕ) : numClass p ≤ 2 := by
  unfold numClass
  split_ifs <;> omega

theorem numClass_mul_gain {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (numClass p : ℝ) * gain p ≤ 3 := by
  have h3 := three_le hp h2
  rcases Nat.lt_or_ge p 4 with h4 | h4
  · obtain rfl : p = 3 := by omega
    norm_num [numClass, gain]
  · have h : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hc : (numClass p : ℝ) ≤ 2 := by exact_mod_cast numClass_le p
    have hg : gain p ≤ 3 / 2 := by
      rw [gain_eq h3, div_le_iff₀ (by nlinarith)]
      nlinarith
    nlinarith [gain_nonneg h3]

theorem factor_le {p : ℕ} (hp : 3 ≤ p) {J : ℕ} (hJ : p = 2 * J + 1) :
    1 + (numClass p : ℝ) * gain p / p ≤ 1 + 1 / (J : ℝ) ^ 2 := by
  have hJ1 : 1 ≤ J := by omega
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hc : (numClass p : ℝ) ≤ 2 := by exact_mod_cast numClass_le p
  have hpR : (p : ℝ) = 2 * J + 1 := by rw [hJ]; push_cast; ring
  have hp0 : (0 : ℝ) < p := by rw [hpR]; positivity
  have hg : gain p / p ≤ 1 / (2 * (J : ℝ) ^ 2) := by
    rw [gain_eq hp, div_div, hpR, div_le_div_iff₀ (by ring_nf; positivity) (by positivity)]
    nlinarith
  have hg0 : 0 ≤ gain p / p := div_nonneg (gain_nonneg hp) hp0.le
  have : (numClass p : ℝ) * gain p / p ≤ 1 / (J : ℝ) ^ 2 := by
    calc (numClass p : ℝ) * gain p / p = numClass p * (gain p / p) := by ring
      _ ≤ 2 * (1 / (2 * (J : ℝ) ^ 2)) := by gcongr
      _ = 1 / (J : ℝ) ^ 2 := by field_simp
  linarith

theorem one_le_factor {p : ℕ} (hp : 3 ≤ p) : 1 ≤ 1 + (numClass p : ℝ) * gain p / p := by
  have : 0 ≤ (numClass p : ℝ) * gain p / p := by
    have := gain_nonneg hp
    positivity
  linarith

theorem oddPrimes_seventeen : oddPrimes 17 = {3, 5, 7, 11, 13} := by decide

theorem prod_aux (J : ℕ) (hJ : 8 ≤ J) :
    ∏ p ∈ oddPrimes (2 * J + 1), (1 + (numClass p : ℝ) * gain p / p)
      ≤ 191 / 100 * (8 / 7) * ((J - 1) / J) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [show 2 * 8 + 1 = 17 from rfl, oddPrimes_seventeen]
    norm_num [numClass, gain]
  | succ J hJ ih =>
    have hJR : (8 : ℝ) ≤ J := by exact_mod_cast hJ
    have hsub : oddPrimes (2 * (J + 1) + 1) ⊆ insert (2 * J + 1) (oddPrimes (2 * J + 1)) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_oddPrimes.1 hp
      rw [mem_insert, mem_oddPrimes]
      by_cases h : p < 2 * J + 1
      · exact Or.inr ⟨h, h2, h3⟩
      · rcases h2.eq_two_or_odd with h4 | h4 <;> omega
    have hnot : 2 * J + 1 ∉ oddPrimes (2 * J + 1) := by simp [mem_oddPrimes]
    calc _ ≤ ∏ p ∈ insert (2 * J + 1) (oddPrimes (2 * J + 1)),
          (1 + (numClass p : ℝ) * gain p / p) := by
          refine prod_le_prod_of_subset_of_one_le hsub (fun p hp => ?_) (fun p hp _ => ?_)
          · obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
            linarith [one_le_factor (three_le h2 h3)]
          · rcases mem_insert.1 hp with rfl | hp
            · exact one_le_factor (by omega)
            · obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
              exact one_le_factor (three_le h2 h3)
      _ ≤ (1 + 1 / (J : ℝ) ^ 2) * (191 / 100 * (8 / 7) * ((J - 1) / J)) := by
          rw [prod_insert hnot]
          refine mul_le_mul (factor_le (by omega) rfl) ih ?_ (by positivity)
          refine prod_nonneg fun p hp => ?_
          obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
          linarith [one_le_factor (three_le h2 h3)]
      _ ≤ _ := by
          push_cast
          have e : (1 + 1 / (J : ℝ) ^ 2) * ((J - 1) / J) ≤ (J + 1 - 1) / (J + 1) := by
            have e' : 1 + 1 / (J : ℝ) ^ 2 = ((J : ℝ) ^ 2 + 1) / (J : ℝ) ^ 2 := by field_simp
            rw [e', div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc _ = 191 / 100 * (8 / 7) * ((1 + 1 / (J : ℝ) ^ 2) * ((J - 1) / J)) := by ring
            _ ≤ _ := by gcongr

/-- The Euler product of the second moment is below `2.19`. -/
theorem prod_le (n : ℕ) :
    ∏ p ∈ oddPrimes n, (1 + (numClass p : ℝ) * gain p / p) ≤ 219 / 100 := by
  have h := prod_aux (n + 8) (by omega)
  have hsub : oddPrimes n ⊆ oddPrimes (2 * (n + 8) + 1) := by
    intro p hp
    rw [mem_oddPrimes] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have h2 : ∏ p ∈ oddPrimes n, (1 + (numClass p : ℝ) * gain p / p)
      ≤ ∏ p ∈ oddPrimes (2 * (n + 8) + 1), (1 + (numClass p : ℝ) * gain p / p) := by
    refine prod_le_prod_of_subset_of_one_le hsub (fun p hp => ?_) (fun p hp _ => ?_)
    · obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
      linarith [one_le_factor (three_le h2 h3)]
    · obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
      exact one_le_factor (three_le h2 h3)
  have h3 : (((n + 8 : ℕ) : ℝ) - 1) / ((n + 8 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc _ ≤ _ := h2.trans h
    _ ≤ 191 / 100 * (8 / 7) * 1 := by gcongr
    _ ≤ _ := by norm_num

theorem prod_gain_le (n : ℕ) :
    ∏ p ∈ oddPrimes n, (1 + (numClass p : ℝ) * gain p) ≤ 4 ^ n := by
  calc ∏ p ∈ oddPrimes n, (1 + (numClass p : ℝ) * gain p)
      ≤ ∏ _p ∈ oddPrimes n, (4 : ℝ) := by
        refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
          have := gain_nonneg (three_le h2 h3)
          positivity
        · obtain ⟨-, h2, h3⟩ := mem_oddPrimes.1 hp
          linarith [numClass_mul_gain h2 h3]
    _ = 4 ^ #(oddPrimes n) := by rw [prod_const]
    _ ≤ 4 ^ n := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        calc #(oddPrimes n) ≤ #(range n) := card_filter_le _ _
          _ = n := card_range n

end GaussianLine
