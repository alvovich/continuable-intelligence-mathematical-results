import Mathlib

/-!
# Elementary bounds for primes

The bound of Chebyshev for `θ`, the bound of Mertens type for `∑ log p / p`, and a bound for the
number of primes.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

theorem prime_of_mem_primesLE {p y : ℕ} (hp : p ∈ Nat.primesLE y) : p.Prime :=
  (Nat.mem_primesBelow.1 hp).2

theorem le_of_mem_primesLE {p y : ℕ} (hp : p ∈ Nat.primesLE y) : p ≤ y :=
  Nat.lt_succ_iff.1 (Nat.mem_primesBelow.1 hp).1

/-- The bound of Chebyshev: `θ(y) ≤ y log 4`. -/
theorem sum_log_le (y : ℕ) : ∑ p ∈ Nat.primesLE y, Real.log p ≤ y * Real.log 4 := by
  have h1 : ∑ p ∈ Nat.primesLE y, Real.log p = Real.log ((primorial y : ℕ) : ℝ) := by
    rw [primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (prime_of_mem_primesLE hp).ne_zero
  have h2 : ((primorial y : ℕ) : ℝ) ≤ (4 : ℝ) ^ y := by exact_mod_cast primorial_le_four_pow y
  have h3 : (0 : ℝ) < (primorial y : ℕ) := by exact_mod_cast primorial_pos y
  rw [h1, ← Real.log_pow]
  exact Real.log_le_log h3 h2

/-- A product of powers of distinct primes that divide `n`. -/
theorem prod_pow_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {e : ℕ → ℕ} {n : ℕ}
    (h : ∀ p ∈ s, p ^ e p ∣ n) : ∏ p ∈ s, p ^ e p ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h a (mem_insert_self _ _))
      (ih (fun p hp => hs p (mem_insert_of_mem hp)) fun p hp => h p (mem_insert_of_mem hp))
    refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ ?_
    exact (Nat.coprime_primes (hs a (mem_insert_self _ _)) (hs p (mem_insert_of_mem hp))).2
      fun h' => ha (h' ▸ hp)

/-- The lower bound of Legendre for the factorial. -/
theorem prod_pow_dvd_factorial (y : ℕ) : ∏ p ∈ Nat.primesLE y, p ^ (y / p) ∣ y.factorial := by
  refine prod_pow_dvd (fun p hp => prime_of_mem_primesLE hp) fun p hp => ?_
  have hpp := prime_of_mem_primesLE hp
  rw [Nat.Prime.pow_dvd_factorial_iff hpp (Nat.lt_succ_of_lt (Nat.lt_succ_self (Nat.log p y)))]
  have h1 : (1 : ℕ) ∈ Ico 1 (Nat.log p y + 2) := by
    rw [mem_Ico]
    omega
  have := single_le_sum (f := fun i => y / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem sum_div_log_le (y : ℕ) :
    ∑ p ∈ Nat.primesLE y, ((y / p : ℕ) : ℝ) * Real.log p ≤ y * Real.log y := by
  have h1 : ∑ p ∈ Nat.primesLE y, ((y / p : ℕ) : ℝ) * Real.log p =
      Real.log (((∏ p ∈ Nat.primesLE y, p ^ (y / p) : ℕ)) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have := (prime_of_mem_primesLE hp).ne_zero
      positivity
  have h2 : ((∏ p ∈ Nat.primesLE y, p ^ (y / p) : ℕ) : ℝ) ≤ (y.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos y) (prod_pow_dvd_factorial y)
  have h3 : (y.factorial : ℝ) ≤ (y : ℝ) ^ y := by exact_mod_cast Nat.factorial_le_pow y
  have h4 : (0 : ℝ) < ((∏ p ∈ Nat.primesLE y, p ^ (y / p) : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ Nat.primesLE y, p ^ (y / p) :=
      prod_pos fun p hp => pow_pos (prime_of_mem_primesLE hp).pos _
    exact_mod_cast this
  rw [h1, ← Real.log_pow]
  exact Real.log_le_log h4 (h2.trans h3)

/-- The bound of Mertens type: `∑_{p ≤ y} log p / p ≤ log y + log 4`. -/
theorem sum_log_div_le {y : ℕ} (hy : 1 ≤ y) :
    ∑ p ∈ Nat.primesLE y, Real.log p / p ≤ Real.log y + Real.log 4 := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : ∀ p ∈ Nat.primesLE y, (y : ℝ) * (Real.log p / p) ≤
      ((y / p : ℕ) : ℝ) * Real.log p + Real.log p := by
    intro p hp
    have hpp := prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h2 : (y : ℝ) < ((y / p : ℕ) + 1 : ℝ) * p := by
      have := Nat.lt_div_mul_add (a := y) hpp.pos
      exact_mod_cast (by linarith [this] : y < (y / p + 1) * p)
    have h3 : (y : ℝ) / p ≤ ((y / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]
      exact h2.le
    calc (y : ℝ) * (Real.log p / p) = (y : ℝ) / p * Real.log p := by ring
      _ ≤ (((y / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right h3 hlog
      _ = _ := by ring
  have h4 := sum_le_sum h1
  rw [← mul_sum, sum_add_distrib] at h4
  have h5 := sum_div_log_le y
  have h6 := sum_log_le y
  have h7 : (y : ℝ) * ∑ p ∈ Nat.primesLE y, Real.log p / p ≤
      (y : ℝ) * (Real.log y + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left h7 hy'

/-- The number of primes up to `N`. -/
theorem card_primesLE_le {N : ℕ} (hN : 2 ≤ N) :
    (#(Nat.primesLE N) : ℝ) ≤ (Nat.sqrt N + 1 : ℝ) + 2 * N * Real.log 4 / Real.log N := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hsplit := card_filter_add_card_filter_not (s := Nat.primesLE N)
    (fun p : ℕ => p ≤ Nat.sqrt N)
  have h1 : #{p ∈ Nat.primesLE N | p ≤ Nat.sqrt N} ≤ Nat.sqrt N + 1 := by
    refine (card_le_card fun p hp => ?_).trans (card_range (Nat.sqrt N + 1)).le
    rw [mem_range]
    exact Nat.lt_succ_of_le (mem_filter.1 hp).2
  have h2 : (#{p ∈ Nat.primesLE N | ¬ p ≤ Nat.sqrt N} : ℝ) * (Real.log N / 2) ≤
      N * Real.log 4 := by
    refine le_trans ?_ (le_trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun p : ℕ => ¬ p ≤ Nat.sqrt N) (Nat.primesLE N))
      fun p hp _ => Real.log_nonneg (by exact_mod_cast (prime_of_mem_primesLE hp).one_lt.le))
      (sum_log_le N))
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    push Not at hp2
    have h3 : N < p ^ 2 := Nat.sqrt_lt'.1 hp2
    have h4 : (N : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h3.le
    have h5 : Real.log N ≤ 2 * Real.log p := by
      have e : Real.log ((p : ℝ) ^ 2) = 2 * Real.log p := by
        rw [Real.log_pow]
        norm_num
      rw [← e]
      exact Real.log_le_log (by positivity) h4
    linarith
  have h3 : (#{p ∈ Nat.primesLE N | ¬ p ≤ Nat.sqrt N} : ℝ) ≤ 2 * N * Real.log 4 / Real.log N := by
    rw [le_div_iff₀ hlogN]
    linarith
  have h4 : (#(Nat.primesLE N) : ℝ) = #{p ∈ Nat.primesLE N | p ≤ Nat.sqrt N} +
      #{p ∈ Nat.primesLE N | ¬ p ≤ Nat.sqrt N} := by exact_mod_cast hsplit.symm
  have h5 : (#{p ∈ Nat.primesLE N | p ≤ Nat.sqrt N} : ℝ) ≤ Nat.sqrt N + 1 := by exact_mod_cast h1
  linarith

end AliquotSmooth
