import AliquotSmooth.Statement

/-!
# Arithmetic of the sum of proper divisors

The sum of proper divisors of `m q`, the power of two in `σ` and in `φ`.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

/-- The sum of the divisors. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem aliquot_add_self (n : ℕ) : aliquot n + n = sigma n := by
  unfold aliquot sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

theorem aliquot_le (n : ℕ) : aliquot n ≤ n * n := by
  unfold aliquot
  calc ∑ d ∈ n.properDivisors, d ≤ ∑ _d ∈ n.properDivisors, n :=
        sum_le_sum fun d hd => (Nat.mem_properDivisors.1 hd).2.le
    _ = #n.properDivisors * n := by rw [sum_const, smul_eq_mul]
    _ ≤ n * n := by
        gcongr
        exact (card_le_card (fun d hd => mem_range.2 (Nat.mem_properDivisors.1 hd).2)).trans
          (card_range n).le

theorem sigma_mul {a b : ℕ} (h : a.Coprime b) : sigma (a * b) = sigma a * sigma b :=
  Nat.Coprime.sum_divisors_mul h

theorem sigma_prime {q : ℕ} (hq : q.Prime) : sigma q = q + 1 := by
  unfold sigma
  rw [Nat.Prime.sum_divisors hq]

/-- The sum of proper divisors of `m q` for a prime `q` that does not divide `m`. -/
theorem aliquot_mul_prime {m q : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) :
    aliquot (m * q) = q * aliquot m + sigma m := by
  have h1 := aliquot_add_self (m * q)
  have h2 := aliquot_add_self m
  rw [sigma_mul ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm))),
    sigma_prime hq, ← h2] at h1
  have h3 : aliquot (m * q) + m * q = aliquot m * q + aliquot m + m * q + m := by
    rw [h1]
    ring
  have h4 : aliquot (m * q) = aliquot m * q + aliquot m + m := by omega
  rw [h4, ← h2]
  ring

theorem sigma_two_pow (j : ℕ) : sigma (2 ^ j) + 1 = 2 ^ (j + 1) := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, add_right_comm, ih]
    ring

/-- The sum of proper divisors of `2 ^ j m` for odd `m`. -/
theorem aliquot_two_pow_mul {j m : ℕ} (hm : Odd m) :
    aliquot (2 ^ j * m) + 2 ^ j * m + sigma m = 2 ^ (j + 1) * sigma m := by
  have h1 := aliquot_add_self (2 ^ j * m)
  have hc : (2 ^ j).Coprime m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [sigma_mul hc] at h1
  have h2 := sigma_two_pow j
  rw [h1, ← h2]
  ring

/-- If `2 ^ (j + 1)` divides `σ(m)`, then the power of two in `s(2 ^ j m)` is exactly `2 ^ j`. -/
theorem not_dvd_aliquot {j m : ℕ} (hm : Odd m) (hσ : 2 ^ (j + 1) ∣ sigma m) :
    ¬ 2 ^ (j + 1) ∣ aliquot (2 ^ j * m) := by
  rintro ⟨u, hu⟩
  obtain ⟨t, ht⟩ := hσ
  have h := aliquot_two_pow_mul (j := j) hm
  rw [hu, ht] at h
  have h2 : 2 ^ j * (2 * u + m + 2 * t) = 2 ^ j * (2 * (2 ^ (j + 1) * t)) := by
    rw [pow_succ] at h ⊢
    linarith
  have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) h2
  obtain ⟨k, rfl⟩ := hm
  omega

/-- The primes that divide `m` exactly once. -/
def simplePrimes (m : ℕ) : Finset ℕ := {p ∈ m.primeFactors | m.factorization p = 1}

/-- For odd `m` the power of two in `σ(m)` is at least the number of primes that divide `m`
exactly once. -/
theorem two_pow_dvd_sigma {m : ℕ} (hm : Odd m) : 2 ^ #(simplePrimes m) ∣ sigma m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hmul : sigma m = m.factorization.prod fun p k => sigma (p ^ k) := by
    have := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hm0
    simp only [ArithmeticFunction.sigma_one_apply] at this
    exact this
  rw [hmul, Finsupp.prod, Nat.support_factorization]
  have hsub : simplePrimes m ⊆ m.primeFactors := filter_subset _ _
  rw [← prod_sdiff hsub, ← prod_const]
  refine Dvd.dvd.mul_left (prod_dvd_prod_of_dvd _ _ fun p hp => ?_) _
  obtain ⟨hp, hp1⟩ := mem_filter.1 hp
  rw [hp1, pow_one, sigma_prime (Nat.prime_of_mem_primeFactors hp)]
  have hodd : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, rfl⟩ := hodd
  exact ⟨k + 1, by ring⟩

/-- The odd prime factors. -/
def oddPrimes (M : ℕ) : Finset ℕ := M.primeFactors.erase 2

/-- The power of two in `φ(M)` is at least the number of odd prime factors of `M`. -/
theorem two_pow_dvd_totient (M : ℕ) : 2 ^ #(oddPrimes M) ∣ Nat.totient M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [oddPrimes]
  rw [Nat.totient_eq_prod_factorization hM.ne', Finsupp.prod, Nat.support_factorization]
  have hsub : oddPrimes M ⊆ M.primeFactors := erase_subset _ _
  rw [← prod_sdiff hsub, ← prod_const]
  refine Dvd.dvd.mul_left (prod_dvd_prod_of_dvd _ _ fun p hp => ?_) _
  have hp2 : p ≠ 2 := ne_of_mem_erase hp
  have hpp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
  refine Dvd.dvd.mul_left ⟨k, ?_⟩ _
  omega

/-- The number of odd prime factors of `M` when `φ(M) = s(2 ^ j m)`. -/
theorem card_oddPrimes_le {j m M : ℕ} (hm : Odd m) (hσ : 2 ^ (j + 1) ∣ sigma m)
    (hM : Nat.totient M = aliquot (2 ^ j * m)) : #(oddPrimes M) ≤ j := by
  by_contra h
  push Not at h
  have h1 := two_pow_dvd_totient M
  rw [hM] at h1
  exact not_dvd_aliquot hm hσ ((pow_dvd_pow 2 h).trans h1)

end AliquotSmooth
