import HarmonicComparable.Valuation

set_option autoImplicit false

/-!
# A Bertrand prime for the sieve, short intervals, and the bound for a connected union

`exists_sieve_prime`: for `K` intervals in `[1, B]` with an integral sum and any `R` with
`R * (K * R * R!) ≤ B`, Bertrand's postulate gives a prime `p` with `B < R p ≤ 2 B` which divides
no element of the intervals (Lemma 3 applies since `⌊B/p⌋ < R`).

`length_lt` (Corollary S2): under the same condition every interval has fewer than `2 B / R`
elements.

`connected_bound`: if `k ≥ 1` intervals cover exactly the interval `[a, B]` and the sum of the
reciprocals is a positive integer, then `B < 2 (k + 1) * (k * (2 (k + 1)) * (2 (k + 1))!)`. With
`R = 2 (k + 1)` the prime `p` satisfies `(k + 1) p ≤ B`; the union has no multiple of `p`, so
`a > B - p + 1`, and the sum is at most `k (B + 1 - a) / a < 1`.
-/

namespace HarmonicComparable

/-- A Bertrand prime above `B / R` divides no element of a family of `K` intervals in `[1, B]`
with an integral sum of reciprocals, when `R * (K * R * R!) ≤ B`. -/
theorem exists_sieve_prime {ι : Type*} [Fintype ι] {x y : ι → ℕ} {B R : ℕ}
    (hx : ∀ j, 1 ≤ x j) (hy : ∀ j, y j ≤ B)
    (hR : 1 ≤ Fintype.card ι * R * R.factorial)
    (hB : R * (Fintype.card ι * R * R.factorial) ≤ B)
    (hz : ∃ z : ℤ, ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m = z) :
    ∃ p, p.Prime ∧ B < R * p ∧ R * p ≤ 2 * B ∧ ∀ j, ∀ m ∈ Finset.Icc (x j) (y j), ¬ p ∣ m := by
  set C := Fintype.card ι * R * R.factorial with hC
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [hC, h, Nat.mul_zero, Nat.zero_mul] at hR
      omega
    · exact h
  have hn : C ≤ B / R := (Nat.le_div_iff_mul_le hR0).2 (by rw [Nat.mul_comm]; exact hB)
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (B / R) (by omega)
  have hp0 : 0 < p := hp.pos
  have hBp : B < R * p := by
    have := (Nat.div_lt_iff_lt_mul hR0).1 hp1
    rwa [Nat.mul_comm] at this
  have hRp : R * p ≤ 2 * B := by
    have h1 : R * p ≤ R * (2 * (B / R)) := Nat.mul_le_mul_left R hp2
    have h2 : B / R * R ≤ B := Nat.div_mul_le_self B R
    calc R * p ≤ R * (2 * (B / R)) := h1
      _ = 2 * (B / R * R) := by ring
      _ ≤ 2 * B := Nat.mul_le_mul_left 2 h2
  have hq : B / p < R := (Nat.div_lt_iff_lt_mul hp0).2 hBp
  have hc : Fintype.card ι * (B / p) * (B / p).factorial < p := by
    have h1 : Fintype.card ι * (B / p) * (B / p).factorial ≤ C :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.le) (Nat.factorial_le hq.le)
    omega
  exact ⟨p, hp, hBp, hRp, sieve hp hx hy hc hz⟩

/-- **Corollary S2** (short intervals). For `K` intervals in `[1, B]` with an integral sum of
reciprocals and any `R` with `R * (K * R * R!) ≤ B`, every interval has fewer than `2 B / R`
elements: `R * (y j + 1 - x j) < 2 * B`. -/
theorem length_lt {ι : Type*} [Fintype ι] {x y : ι → ℕ} {B R : ℕ}
    (hx : ∀ j, 1 ≤ x j) (hy : ∀ j, y j ≤ B)
    (hR : 1 ≤ Fintype.card ι * R * R.factorial)
    (hB : R * (Fintype.card ι * R * R.factorial) ≤ B)
    (hz : ∃ z : ℤ, ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m = z) :
    ∀ j, R * (y j + 1 - x j) < 2 * B := by
  obtain ⟨p, hp, -, hRp, hno⟩ := exists_sieve_prime hx hy hR hB hz
  intro j
  have hp0 : 0 < p := hp.pos
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, Nat.mul_zero, Nat.zero_mul] at hR
      omega
    · exact h
  -- the interval contains no multiple of `p`, so it is shorter than `p`
  have hlen : y j + 1 - x j < p := by
    by_contra hge
    push Not at hge
    have h1 := Nat.div_add_mod (y j) p
    have h2 := Nat.mod_lt (y j) hp0
    exact hno j (p * (y j / p)) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (Dvd.intro _ rfl)
  calc R * (y j + 1 - x j) < R * p := Nat.mul_lt_mul_of_pos_left hlen hR0
    _ ≤ 2 * B := hRp

/-- **Connected union.** If `k ≥ 1` intervals `[x j, y j]` lie in `[a, B]`, cover every integer of
`[a, B]`, `1 ≤ a`, and the sum of the reciprocals is a positive integer, then
`B < 2 (k + 1) * (k * (2 (k + 1)) * (2 (k + 1))!)`. -/
theorem connected_bound {k : ℕ} (hk : 1 ≤ k) {x y : Fin k → ℕ} {a B : ℕ} (ha : 1 ≤ a)
    (hxa : ∀ j, a ≤ x j) (hyB : ∀ j, y j ≤ B)
    (hcov : ∀ m, a ≤ m → m ≤ B → ∃ j, x j ≤ m ∧ m ≤ y j)
    (hn : ∃ n : ℕ, 1 ≤ n ∧ ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m = n) :
    B < 2 * (k + 1) * (k * (2 * (k + 1)) * (2 * (k + 1)).factorial) := by
  obtain ⟨n, hn1, hsum⟩ := hn
  by_contra hB
  push Not at hB
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hR : 1 ≤ Fintype.card (Fin k) * (2 * (k + 1)) * (2 * (k + 1)).factorial := by
    rw [hcard]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
      (Nat.factorial_ne_zero _))
  have hx : ∀ j, 1 ≤ x j := fun j => ha.trans (hxa j)
  obtain ⟨p, hp, -, hRp, hno⟩ := exists_sieve_prime (R := 2 * (k + 1)) hx hyB hR
    (by rw [hcard]; exact hB) ⟨n, by rw [hsum]; push_cast; rfl⟩
  have hp0 : 0 < p := hp.pos
  -- `(k + 1) p ≤ B`
  have hkp : k * p + p ≤ B := by nlinarith
  -- the union has no multiple of `p`, so `B + 2 ≤ a + p`
  have hgap : B + 2 ≤ a + p := by
    have h1 := Nat.div_add_mod B p
    have h2 := Nat.mod_lt B hp0
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj1, hj2⟩ := hcov (p * (B / p)) (by omega) (by omega)
    exact hno j (p * (B / p)) (Finset.mem_Icc.2 ⟨hj1, hj2⟩) (Dvd.intro _ rfl)
  have hka : k * (B + 1 - a) < a := by
    have h1 : k * (B + 1 - a) ≤ k * p := Nat.mul_le_mul_left k (by omega)
    omega
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hterm : ∀ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m ≤ ((B + 1 - a : ℕ) : ℚ) / a := by
    intro j
    calc ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m
        ≤ ∑ _m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / a := by
          refine Finset.sum_le_sum fun m hm => ?_
          have h1 := (Finset.mem_Icc.1 hm).1
          exact one_div_le_one_div_of_le haQ (by exact_mod_cast (hxa j).trans h1)
      _ = ((y j + 1 - x j : ℕ) : ℚ) / a := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one_div]
      _ ≤ ((B + 1 - a : ℕ) : ℚ) / a := by
          have h2 : y j + 1 - x j ≤ B + 1 - a := by
            have := hxa j
            have := hyB j
            omega
          gcongr
  have htot : ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m
      ≤ (k : ℚ) * (((B + 1 - a : ℕ) : ℚ) / a) := by
    calc ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m
        ≤ ∑ _j : Fin k, ((B + 1 - a : ℕ) : ℚ) / a := Finset.sum_le_sum fun j _ => hterm j
      _ = (k : ℚ) * (((B + 1 - a : ℕ) : ℚ) / a) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlt : (k : ℚ) * (((B + 1 - a : ℕ) : ℚ) / a) < 1 := by
    rw [← mul_div_assoc, div_lt_one haQ]
    exact_mod_cast hka
  have hn1Q : (1 : ℚ) ≤ n := by exact_mod_cast hn1
  linarith

end HarmonicComparable
