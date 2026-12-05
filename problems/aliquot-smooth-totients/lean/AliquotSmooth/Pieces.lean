import AliquotSmooth.Arith
import AliquotSmooth.Primes

/-!
# The pieces of the count

Multiples of a power of two, integers with a square of a large prime factor, primes, and the
integers `2 ^ j m` with few simple primes in `m`.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

theorem card_multiples_le (N d : ℕ) (hd : 0 < d) : #{n ∈ range N | d ∣ n} ≤ N / d + 1 := by
  have h : {n ∈ range N | d ∣ n} ⊆ (range (N / d + 1)).image (· * d) := by
    intro n hn
    obtain ⟨hnN, t, rfl⟩ := mem_filter.1 hn
    rw [mem_range] at hnN
    refine mem_image.2 ⟨t, mem_range.2 (Nat.lt_succ_of_le ?_), mul_comm t d⟩
    exact (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact hnN.le)
  exact (card_le_card h).trans (card_image_le.trans (card_range _).le)

/-- `∑_{y < k ≤ N} 1 / k ^ 2 ≤ 1 / y`. -/
theorem sum_inv_sq_le {y : ℕ} (hy : 1 ≤ y) (N : ℕ) :
    ∑ k ∈ Ioc y N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / y := by
  have key : ∀ M : ℕ, ∑ k ∈ Ioc y (y + M), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / y - 1 / (y + M : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega)]
      have hyM : (1 : ℝ) ≤ (y + M : ℝ) := by
        have : (1 : ℝ) ≤ y := by exact_mod_cast hy
        have : (0 : ℝ) ≤ M := by positivity
        linarith
      have h1 : (1 : ℝ) / ((y + M + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (y + M : ℝ) - 1 / (((y + M + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at h1 ih ⊢
      have e : (y : ℝ) + ((M : ℝ) + 1) = (y : ℝ) + M + 1 := by ring
      rw [e]
      linarith
  rcases le_or_gt N y with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  · obtain ⟨M, rfl⟩ : ∃ M, N = y + M := ⟨N - y, by omega⟩
    refine (key M).trans ?_
    have : (0 : ℝ) ≤ 1 / (y + M : ℝ) := by positivity
    linarith

open Classical in
/-- The integers with the square of a prime larger than `y` as a factor. -/
theorem card_sq_div_le {N y : ℕ} (hy : 1 ≤ y) :
    (#{n ∈ range N | n ≠ 0 ∧ ∃ q, q.Prime ∧ y < q ∧ q ^ 2 ∣ n} : ℝ) ≤ N / y := by
  have h1 : {n ∈ range N | n ≠ 0 ∧ ∃ q, q.Prime ∧ y < q ∧ q ^ 2 ∣ n} ⊆
      (Ioc y N).biUnion fun q => {n ∈ Ioc 0 N | q ^ 2 ∣ n} := by
    intro n hn
    obtain ⟨hnN, hn0, q, hq, hyq, hqn⟩ := mem_filter.1 hn
    rw [mem_range] at hnN
    have hqn' : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
      ((dvd_pow_self q two_ne_zero).trans hqn)
    exact mem_biUnion.2 ⟨q, mem_Ioc.2 ⟨hyq, by omega⟩,
      mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.pos_of_ne_zero hn0, hnN.le⟩, hqn⟩⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at h2
  have h3 : ((∑ q ∈ Ioc y N, N / q ^ 2 : ℕ) : ℝ) ≤ ∑ q ∈ Ioc y N, (N : ℝ) * (1 / (q : ℝ) ^ 2) := by
    push_cast
    refine sum_le_sum fun q hq => ?_
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := q ^ 2)
    rw [Nat.cast_pow] at this
    rwa [← div_eq_mul_one_div]
  calc (#{n ∈ range N | n ≠ 0 ∧ ∃ q, q.Prime ∧ y < q ∧ q ^ 2 ∣ n} : ℝ)
      ≤ ((∑ q ∈ Ioc y N, N / q ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ ∑ q ∈ Ioc y N, (N : ℝ) * (1 / (q : ℝ) ^ 2) := h3
    _ = N * ∑ q ∈ Ioc y N, 1 / (q : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ N * (1 / y) := mul_le_mul_of_nonneg_left (sum_inv_sq_le hy N) (by positivity)
    _ = N / y := by ring

/-- The primes below `N`. -/
theorem card_primes_le {N : ℕ} (hN : 2 ≤ N) :
    (#{n ∈ range N | n.Prime} : ℝ) ≤ (Nat.sqrt N + 1 : ℝ) + 2 * N * Real.log 4 / Real.log N := by
  have h : {n ∈ range N | n.Prime} ⊆ Nat.primesLE N := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    exact Nat.mem_primesBelow.2 ⟨Nat.lt_succ_of_lt (mem_range.1 h1), h2⟩
  exact (by exact_mod_cast card_le_card h : (#{n ∈ range N | n.Prime} : ℝ) ≤
    #(Nat.primesLE N)).trans (card_primesLE_le hN)

open Classical in
/-- The integers `2 ^ j m` below `N` with at most `j` simple primes in `m`. -/
theorem card_two_pow_mul_le (N j : ℕ) :
    #{n ∈ range N | ∃ m, n = 2 ^ j * m ∧ #(simplePrimes m) ≤ j} ≤
      #{m ∈ range N | #(simplePrimes m) ≤ j} := by
  have h : {n ∈ range N | ∃ m, n = 2 ^ j * m ∧ #(simplePrimes m) ≤ j} ⊆
      {m ∈ range N | #(simplePrimes m) ≤ j}.image (2 ^ j * ·) := by
    intro n hn
    obtain ⟨hnN, m, rfl, hm⟩ := mem_filter.1 hn
    rw [mem_range] at hnN
    refine mem_image.2 ⟨m, mem_filter.2 ⟨mem_range.2 ?_, hm⟩, rfl⟩
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left m (by positivity)) hnN
  exact (card_le_card h).trans card_image_le

end AliquotSmooth
