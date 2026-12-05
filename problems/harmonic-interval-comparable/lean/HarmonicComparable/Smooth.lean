import HarmonicComparable.Residue
import HarmonicComparable.Bound
import HarmonicComparable.Primes

set_option autoImplicit false

/-!
# The smoothness step and Lemma 8 of the note (the top interval is short)

A disjoint pair `L = [c, d]` below `T = [a, B]` with an integral sum `H(L) + H(T)`.

`top_not_dvd` (the smoothness step in the proof of Lemma 8): a prime `q > d` with `B - a < q`
divides no element of `T` (it would divide exactly one element `m₀`, and clearing denominators
gives `m₀ ∣ D` with `D` prime to `q`).

`top_short` (Lemma 8; cited from: R. Nayak, A Research Note on Harmonic Sums over Two Integer
Intervals (2026), Theorem 7.1, a stronger statement): there is `D` such that `d ≥ D` forces
`2 (B + 1 - a) < d`. With
`k = B + 1 - a` and `d ≤ 2k`, the smoothness step makes `binom(B, k)` a `2k`-smooth number, so
`binom(B, k) ≤ B^(π(2k))` (Kummer: `p^(v_p) ≤ B`), while `B^k ≤ (2k)^k binom(B, k)` and
`B > 2^21 k` (`length_lt` with `R = 2^22`). With `x = 2k ≥ 2^32` and `π x ≤ x/4` this gives
`2^x ≤ x^(√x)`, false for `x ≥ 49`.
-/

namespace HarmonicComparable

open Finset Nat

/-- **Smoothness step (proof of Lemma 8).** -/
theorem top_not_dvd (c d a B q : ℕ) (hq : q.Prime) (hc1 : 1 ≤ c) (hda : d < a)
    (hqd : d < q) (hqk : B - a < q)
    (hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) :
    ∀ m ∈ Finset.Icc a B, ¬ q ∣ m := by
  obtain ⟨z, hz⟩ := hz
  intro m₀ hm₀ hqm₀
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hm₀
  have hm0 : m₀ ≠ 0 := by omega
  -- no multiple of `q` in `L`
  have hL : ∀ n ∈ Finset.Icc c d, ¬ q ∣ n := by
    intro n hn hqn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have := Nat.le_of_dvd (by omega) hqn
    omega
  -- the multiples of `q` in `T` are `{m₀}`
  have hM : (Finset.Icc a B).filter (fun n => q ∣ n) = {m₀} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hm₀, hqm₀⟩, ?_⟩
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hn1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hqm₀ hn2)
      omega
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hn2 hqm₀)
      omega
  set AT := (Finset.Icc a B).filter (fun n => ¬ q ∣ n) with hAT
  have hLpos : ∀ n ∈ Finset.Icc c d, n ≠ 0 := fun n hn => by
    have := (Finset.mem_Icc.1 hn).1; omega
  have hATpos : ∀ n ∈ AT, n ≠ 0 := fun n hn => by
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1; omega
  obtain ⟨XL, hXL⟩ := clear_denoms (Finset.Icc c d) hLpos
  obtain ⟨XT, hXT⟩ := clear_denoms AT hATpos
  set DL : ℕ := ∏ n ∈ Finset.Icc c d, n with hDL
  set DT : ℕ := ∏ n ∈ AT, n with hDT
  have hnDL : ¬ q ∣ DL := not_dvd_prod hq _ hL
  have hnDT : ¬ q ∣ DT := not_dvd_prod hq AT fun n hn => (Finset.mem_filter.1 hn).2
  have hsplitT : (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = 1 / m₀ + ∑ n ∈ AT, (1 : ℚ) / n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc a B) (fun n => q ∣ n), hM,
      Finset.sum_singleton]
  rw [hsplitT] at hz
  have hmQ : (m₀ : ℚ) ≠ 0 := by exact_mod_cast hm0
  set SL := ∑ n ∈ Finset.Icc c d, (1 : ℚ) / n
  set ST := ∑ n ∈ AT, (1 : ℚ) / n
  have hz' : 1 + m₀ * (SL + ST) = m₀ * z := by
    rw [← hz]; field_simp; ring
  have key : ((DL * DT : ℕ) : ℤ) = m₀ * (DL * DT * z - DT * XL - DL * XT) := by
    have : ((DL * DT : ℕ) : ℚ) = ((m₀ * (DL * DT * z - DT * XL - DL * XT) : ℤ) : ℚ) := by
      push_cast
      linear_combination ((DL : ℚ) * DT) * hz' + (-(m₀ : ℚ) * DT) * hXL
        + (-(m₀ : ℚ) * DL) * hXT
    exact_mod_cast this
  have hdiv : m₀ ∣ DL * DT := Int.natCast_dvd_natCast.1 ⟨_, key⟩
  rcases (Nat.Prime.dvd_mul hq).1 (hqm₀.trans hdiv) with h | h
  · exact hnDL h
  · exact hnDT h

/-- `(u + 1)^2 ≤ 2^u` for `u ≥ 6`. -/
theorem succ_sq_le_two_pow (u : ℕ) (hu : 6 ≤ u) : (u + 1) ^ 2 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ 2 u]
    nlinarith

/-- `x^(√x) < 2^x` for `x ≥ 49`. -/
theorem pow_sqrt_lt_two_pow (x : ℕ) (hx : 49 ≤ x) : x ^ sqrt x < 2 ^ x := by
  set u := sqrt x with hu
  have hu7 : 7 ≤ u := by rw [hu, Nat.le_sqrt]; omega
  have hlt : x < (u + 1) ^ 2 := by rw [hu, sq]; exact Nat.lt_succ_sqrt x
  have huu : u * u ≤ x := Nat.sqrt_le x
  calc x ^ u < ((u + 1) ^ 2) ^ u := Nat.pow_lt_pow_left hlt (by omega)
    _ ≤ (2 ^ u) ^ u := Nat.pow_le_pow_left (succ_sq_le_two_pow u (by omega)) u
    _ = 2 ^ (u * u) := by rw [← pow_mul]
    _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) huu

/-- A `y`-smooth binomial coefficient is at most `B^(π y)`. -/
theorem choose_le_pow_primeCounting (B k y : ℕ) (hB : 0 < B)
    (hsm : ∀ q, q.Prime → q ∣ B.choose k → q ≤ y) :
    B.choose k ≤ B ^ Nat.primeCounting y := by
  by_cases h0 : B.choose k = 0
  · rw [h0]; exact Nat.zero_le _
  have e := Nat.prod_factorization_pow_eq_self h0
  rw [Finsupp.prod, Nat.support_factorization] at e
  have hsub : (B.choose k).primeFactors ⊆ primesLE y := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    exact (Nat.mem_primesLE).2 ⟨hsm q hqp (Nat.dvd_of_mem_primeFactors hq), hqp⟩
  calc B.choose k = ∏ p ∈ (B.choose k).primeFactors, p ^ (B.choose k).factorization p := e.symm
    _ ≤ ∏ _p ∈ (B.choose k).primeFactors, B :=
        Finset.prod_le_prod' fun p _ => pow_factorization_choose_le hB
    _ = B ^ (B.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ B ^ (primesLE y).card := Nat.pow_le_pow_right hB (Finset.card_le_card hsub)
    _ = B ^ Nat.primeCounting y := by rw [primesLE_card_eq_primeCounting]

/-- `B^k ≤ (2k)^k binom(B, k)` when `2k ≤ B + 2`. -/
theorem pow_le_choose_mul (B k : ℕ) (hk : 2 * k ≤ B + 2) :
    B ^ k ≤ (2 * k) ^ k * B.choose k := by
  have h1 : (B + 1 - k) ^ k ≤ k.factorial * B.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial B k
  have h2 : B ≤ 2 * (B + 1 - k) := by omega
  calc B ^ k ≤ (2 * (B + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (B + 1 - k) ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (k.factorial * B.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ^ k * B.choose k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k))
    _ = (2 * k) ^ k * B.choose k := by rw [mul_pow]; ring

/-- `length_lt` for a pair `[c, d]`, `[a, B]` with `d < a`: `R (B + 1 - a) < 2 B`. -/
theorem pair_length_lt (c d a B R : ℕ) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hda : d < a) (haB : a ≤ B)
    (hB : R * (2 * R * R.factorial) ≤ B)
    (hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) :
    R * (B + 1 - a) < 2 * B := by
  rcases Nat.eq_zero_or_pos R with h0 | hR0
  · rw [h0]; omega
  have hlen := length_lt (ι := Fin 2) (x := ![c, a]) (y := ![d, B]) (B := B) (R := R)
    (Fin.forall_fin_two.2 ⟨by simpa using hc1, by simp; omega⟩)
    (Fin.forall_fin_two.2 ⟨by simp; omega, by simp⟩)
    (by rw [Fintype.card_fin]; exact Nat.mul_pos (by omega) (Nat.factorial_pos _))
    (by rw [Fintype.card_fin]; exact hB)
    (by
      obtain ⟨z, hz⟩ := hz
      exact ⟨z, by rw [Fin.sum_univ_two]; simpa using hz⟩) 1
  simpa using hlen

/-- **Lemma 8**, with the constant as a parameter `R ≥ 2^22`. -/
theorem top_short_core (c d a B R : ℕ) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hda : d < a) (haB : a ≤ B)
    (hR : 4194304 ≤ R) (hD1 : 2 ^ 32 ≤ d) (hD2 : R * (2 * R * R.factorial) ≤ d)
    (hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) :
    2 * (B + 1 - a) < d := by
  by_contra hcon
  push Not at hcon
  have h49 : (49 : ℕ) ≤ 2 ^ 32 := by norm_num
  have hRk0 : R * (B + 1 - a) < 2 * B :=
    pair_length_lt c d a B R hc1 hcd hda haB (hD2.trans (by omega)) hz
  have hRk : 4194304 * (B + 1 - a) < 2 * B :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hR) hRk0
  obtain ⟨k, hk⟩ : ∃ k, k = B + 1 - a := ⟨_, rfl⟩
  rw [← hk] at hRk hcon
  have hB0 : 0 < B := by omega
  -- smoothness of `binom(B, k)`
  have hsm : ∀ q, q.Prime → q ∣ B.choose k → q ≤ 2 * k := by
    intro q hq hqd
    have h1 : q ∣ B.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Dvd.dvd.mul_left hqd _
    rw [Nat.descFactorial_eq_prod_range] at h1
    obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h1
    rw [Finset.mem_range] at hi
    by_contra hgt
    push Not at hgt
    exact top_not_dvd c d a B q hq hc1 hda (by omega) (by omega) hz (B - i)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hqi
  have hup := choose_le_pow_primeCounting B k (2 * k) hB0 hsm
  have hlow := pow_le_choose_mul B k (by omega)
  -- the counting
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * k := ⟨_, rfl⟩
  rw [← hx] at hup hlow
  have hx32 : 2 ^ 32 ≤ x := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = Nat.primeCounting x := ⟨_, rfl⟩
  rw [← hP] at hup
  have hPq : P ≤ x / 4 := by rw [hP]; exact primeCounting_le_quarter x hx32
  have hBk : B ^ k ≤ x ^ k * B ^ P := hlow.trans (Nat.mul_le_mul_left _ hup)
  have hPk : P ≤ k := by omega
  have hB1 : B ^ (k - P) ≤ x ^ k := by
    have e : B ^ k = B ^ (k - P) * B ^ P := by rw [← pow_add, Nat.sub_add_cancel hPk]
    rw [e] at hBk
    exact Nat.le_of_mul_le_mul_right hBk (Nat.pow_pos hB0)
  have hBx : 2 ^ 20 * x ≤ B := by
    rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num]
    omega
  have hB2 : 2 ^ (20 * (k - P)) * x ^ (k - P) ≤ x ^ (k - P) * x ^ P := by
    calc 2 ^ (20 * (k - P)) * x ^ (k - P) = (2 ^ 20 * x) ^ (k - P) := by
          rw [mul_pow, ← pow_mul]
      _ ≤ B ^ (k - P) := Nat.pow_le_pow_left hBx _
      _ ≤ x ^ k := hB1
      _ = x ^ (k - P) * x ^ P := by rw [← pow_add, Nat.sub_add_cancel hPk]
  rw [mul_comm (x ^ (k - P))] at hB2
  have hB3 : 2 ^ (20 * (k - P)) ≤ x ^ P :=
    Nat.le_of_mul_le_mul_right hB2 (Nat.pow_pos (by omega))
  have hB4 : 2 ^ (20 * (k - P)) ≤ x ^ sqrt x * 2 ^ (8 * k) := by
    calc 2 ^ (20 * (k - P)) ≤ x ^ P := hB3
      _ ≤ x ^ sqrt x * 16 ^ x := by rw [hP]; exact pow_primeCounting_le x (by omega)
      _ = x ^ sqrt x * 2 ^ (8 * k) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, hx]; ring_nf
  have hB5 : 2 ^ (2 * k) * 2 ^ (8 * k) ≤ x ^ sqrt x * 2 ^ (8 * k) := by
    calc 2 ^ (2 * k) * 2 ^ (8 * k) = 2 ^ (10 * k) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (20 * (k - P)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ x ^ sqrt x * 2 ^ (8 * k) := hB4
  have hB6 : 2 ^ (2 * k) ≤ x ^ sqrt x :=
    Nat.le_of_mul_le_mul_right hB5 (Nat.pow_pos (by norm_num))
  rw [← hx] at hB6
  have := pow_sqrt_lt_two_pow x (by omega)
  omega

/-- **Lemma 8.** There is `D` such that in every disjoint pair with an integral sum and `d ≥ D`
the top interval has fewer than `d / 2` elements. (The constant is
`2^32 + R (2 R R!)` with `R = 2^22`; it is kept behind the existential so that no kernel check
ever evaluates it.) -/
theorem top_short : ∃ D : ℕ, ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B → D ≤ d →
    (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) →
    2 * (B + 1 - a) < d :=
  ⟨2 ^ 32 + 4194304 * (2 * 4194304 * (4194304 : ℕ).factorial),
    fun c d a B hc1 hcd hda haB hD hz => top_short_core c d a B 4194304 hc1 hcd hda haB le_rfl
      ((Nat.le_add_right _ _).trans hD) ((Nat.le_add_left _ _).trans hD) hz⟩

end HarmonicComparable
