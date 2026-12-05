import AliquotSmooth.Primes

/-!
# Smooth numbers

The number of integers below `N` all of whose prime factors are at most `y`.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

/-- The positive integers below `N` all of whose prime factors are at most `y`. -/
def smoothBelow (N y : ℕ) : Finset ℕ := {n ∈ range N | n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ≤ y}

theorem factorization_eq_card {n p N : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hnN : n < N) :
    n.factorization p = #{a ∈ Icc 1 N | p ^ a ∣ n} := by
  have h1 : {a ∈ Icc 1 N | p ^ a ∣ n} = Icc 1 (n.factorization p) := by
    ext a
    rw [mem_filter, mem_Icc, mem_Icc, hp.pow_dvd_iff_le_factorization hn]
    have := Nat.factorization_lt p hn
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by omega⟩, h2⟩
  rw [h1, Nat.card_Icc]
  omega

/-- The logarithm of a smooth integer as a sum over prime powers. -/
theorem log_eq_sum {n y N : ℕ} (hn : n ∈ smoothBelow N y) :
    Real.log n = ∑ p ∈ Nat.primesLE y, ∑ a ∈ Icc 1 N,
      if p ^ a ∣ n then Real.log p else 0 := by
  obtain ⟨hnN, hn0, hny⟩ := mem_filter.1 hn
  rw [mem_range] at hnN
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hsub : n.primeFactors ⊆ Nat.primesLE y := fun p hp =>
    Nat.mem_primesBelow.2 ⟨Nat.lt_succ_of_le (hny p hp), Nat.prime_of_mem_primeFactors hp⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun p hp => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      factorization_eq_card (Nat.prime_of_mem_primeFactors hp) hn0 hnN]
  · intro p hp hpn
    have hpp := prime_of_mem_primesLE hp
    refine sum_eq_zero fun a ha => if_neg fun h => hpn ?_
    rw [Nat.mem_primeFactors]
    exact ⟨hpp, (dvd_pow_self p (by have := (mem_Icc.1 ha).1; omega)).trans h, hn0⟩

/-- The geometric sum of the powers of `1 / p`. -/
theorem sum_inv_pow_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∑ a ∈ Icc 1 k, (1 / (p : ℝ)) ^ a ≤ 2 / p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hx1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h1 := geom_sum_Ico_le_of_lt_one (m := 1) (n := k + 1) hx0 hx1
  have h2 : Icc 1 k = Ico 1 (k + 1) := rfl
  rw [h2]
  refine h1.trans ?_
  rw [pow_one, div_le_div_iff₀ (by linarith) (by linarith)]
  have h3 : (1 : ℝ) - 1 / p = (p - 1) / p := by field_simp
  rw [h3]
  have h4 : 1 / (p : ℝ) * p = 1 := by field_simp
  nlinarith

/-- The sum of the logarithms of the smooth integers. -/
theorem sum_log_smooth {N y : ℕ} (hy : 1 ≤ y) :
    ∑ n ∈ smoothBelow N y, Real.log n ≤ 2 * N * (Real.log y + Real.log 4) := by
  rw [sum_congr rfl fun n hn => log_eq_sum hn, sum_comm]
  have hp : ∀ p ∈ Nat.primesLE y, (∑ n ∈ smoothBelow N y, ∑ a ∈ Icc 1 N,
      if p ^ a ∣ n then Real.log p else 0) ≤ 2 * N * (Real.log p / p) := by
    intro p hp
    have hpp := prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    rw [sum_comm]
    have h1 : ∀ a ∈ Icc 1 N, (∑ n ∈ smoothBelow N y, if p ^ a ∣ n then Real.log p else 0) ≤
        N * (1 / (p : ℝ)) ^ a * Real.log p := by
      intro a _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hlog
      have h2 : #{n ∈ smoothBelow N y | p ^ a ∣ n} ≤ #{x ∈ Ioc 0 N | p ^ a ∣ x} := by
        refine card_le_card fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
        obtain ⟨hnN, hn0, -⟩ := mem_filter.1 hn1
        rw [mem_range] at hnN
        exact mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.pos_of_ne_zero hn0, hnN.le⟩, hn2⟩
      rw [Nat.Ioc_filter_dvd_card_eq_div] at h2
      have h3 : ((N / p ^ a : ℕ) : ℝ) ≤ N * (1 / (p : ℝ)) ^ a := by
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ a)
        rw [Nat.cast_pow] at this
        rwa [one_div_pow, ← div_eq_mul_one_div]
      exact (Nat.cast_le.2 h2).trans h3
    refine (sum_le_sum h1).trans ?_
    have h4 := sum_inv_pow_le hpp.two_le N
    have e : ∑ a ∈ Icc 1 N, (N : ℝ) * (1 / (p : ℝ)) ^ a * Real.log p =
        (N : ℝ) * (∑ a ∈ Icc 1 N, (1 / (p : ℝ)) ^ a) * Real.log p := by
      rw [mul_sum, sum_mul]
    rw [e]
    calc (N : ℝ) * (∑ a ∈ Icc 1 N, (1 / (p : ℝ)) ^ a) * Real.log p
        ≤ (N : ℝ) * (2 / p) * Real.log p := by gcongr
      _ = 2 * N * (Real.log p / p) := by ring
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_log_div_le hy) (by positivity)

/-- The number of smooth integers: those below `N / K` and the others, whose logarithms are
large. -/
theorem card_smooth_le {N y K : ℕ} (hy : 1 ≤ y) (hK : 1 ≤ K) (hKN : K < N) :
    (#(smoothBelow N y) : ℝ) ≤
      N / K + 1 + 2 * N * (Real.log y + Real.log 4) / Real.log ((N : ℝ) / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hNK : (1 : ℝ) < (N : ℝ) / K := by
    rw [one_lt_div hK']
    exact_mod_cast hKN
  have hlog : 0 < Real.log ((N : ℝ) / K) := Real.log_pos hNK
  set big := (smoothBelow N y).filter (fun n : ℕ => (N : ℝ) / K ≤ (n : ℝ)) with hbig
  set small := (smoothBelow N y).filter (fun n : ℕ => ¬ (N : ℝ) / K ≤ (n : ℝ)) with hsmall
  have hsplit : #big + #small = #(smoothBelow N y) := card_filter_add_card_filter_not _
  have h1 : (#small : ℝ) ≤ N / K + 1 := by
    have h2 : #small ≤ #(range (⌊(N : ℝ) / K⌋₊ + 1)) := by
      refine card_le_card fun n hn => ?_
      have hn2 := (mem_filter.1 hn).2
      push Not at hn2
      rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor hn2.le)
    rw [card_range] at h2
    have h3 : (⌊(N : ℝ) / K⌋₊ : ℝ) ≤ N / K := Nat.floor_le (by positivity)
    have h4 : (#small : ℝ) ≤ ⌊(N : ℝ) / K⌋₊ + 1 := by exact_mod_cast h2
    linarith
  have h2 : (#big : ℝ) * Real.log ((N : ℝ) / K) ≤ 2 * N * (Real.log y + Real.log 4) := by
    refine le_trans ?_ (sum_log_smooth hy)
    have h3 : ∑ n ∈ big, Real.log n ≤ ∑ n ∈ smoothBelow N y, Real.log n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ =>
        Real.log_natCast_nonneg n
    refine le_trans ?_ h3
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun n hn => Real.log_le_log (by linarith) (mem_filter.1 hn).2
  have h3 : (#big : ℝ) ≤ 2 * N * (Real.log y + Real.log 4) / Real.log ((N : ℝ) / K) := by
    rw [le_div_iff₀ hlog]
    exact h2
  have h4 : (#(smoothBelow N y) : ℝ) = #big + #small := by exact_mod_cast hsplit.symm
  linarith

end AliquotSmooth
