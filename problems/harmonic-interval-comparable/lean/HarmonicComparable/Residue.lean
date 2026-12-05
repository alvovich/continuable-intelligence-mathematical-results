import Mathlib

set_option autoImplicit false

/-!
# Residue lemma, r = 1

Cited from: R. Nayak, A Research Note on Harmonic Sums over Two Integer Intervals (2026),
Corollary 5.2. The proof below is an independent kernel proof of that statement.

Let `L = [c, d]` and `T = [B - h, B]` with `d + h < B`, and let `p` be a prime with
`c ≤ p ≤ d < 2p` and `h + 1 < p`. If `H(L) + H(T)` is an integer, then `(B + p) % p^2 ≤ h`.

Proof by clearing denominators: the only multiple of `p` in `L` is `p`; `T` has at most one
multiple `n₀ = p * j`. With `D` the product of the elements prime to `p`, the equation
`H(L) + H(T) = z` multiplied by `p * D` (no multiple in `T`) or `p * j * D` gives `p ∣ D`
(impossible) or `p ∣ (j + 1) * D`, hence `p ∣ j + 1` and `p^2 ∣ n₀ + p`.
-/

namespace HarmonicComparable

/-- Clearing the denominators of a finite sum of reciprocals of nonzero naturals. -/
theorem clear_denoms (A : Finset ℕ) (hA : ∀ n ∈ A, n ≠ 0) :
    ∃ X : ℕ, ((∏ n ∈ A, n : ℕ) : ℚ) * ∑ n ∈ A, (1 : ℚ) / n = X := by
  refine ⟨∑ n ∈ A, ∏ m ∈ A.erase n, m, ?_⟩
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.mul_prod_erase A (fun m => (m : ℚ)) hn]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hA n hn
  field_simp

theorem not_dvd_prod {p : ℕ} (hp : p.Prime) (A : Finset ℕ) (hA : ∀ n ∈ A, ¬ p ∣ n) :
    ¬ p ∣ ∏ n ∈ A, n := by
  intro h
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  exact hA a ha hpa

theorem residue_r1 (c d h B p : ℕ) (hp : p.Prime) (hc1 : 1 ≤ c) (hcp : c ≤ p)
    (hd2 : d < 2 * p) (hpd : p ≤ d) (hB : d + h < B) (hh : h + 1 < p)
    (hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc (B - h) B, (1 : ℚ) / n) = z) :
    (B + p) % p ^ 2 ≤ h := by
  obtain ⟨z, hz⟩ := hz
  have hp1 : 1 < p := hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- the multiples of `p` in `L`
  have hLf : (Finset.Icc c d).filter (fun n => p ∣ n) = {p} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, t, rfl⟩
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; omega
        · exact h0
      have ht2 : t < 2 := by
        by_contra hcon
        have : p * 2 ≤ p * t := Nat.mul_le_mul_left p (by omega)
        omega
      have : t = 1 := by omega
      subst this; ring
    · intro hn
      rw [hn]
      exact ⟨⟨hcp, hpd⟩, dvd_refl p⟩
  -- the elements prime to `p` and their products
  set AL := (Finset.Icc c d).filter (fun n => ¬ p ∣ n) with hAL
  set AT := (Finset.Icc (B - h) B).filter (fun n => ¬ p ∣ n) with hAT
  set M := (Finset.Icc (B - h) B).filter (fun n => p ∣ n) with hM
  have hALpos : ∀ n ∈ AL, n ≠ 0 := by
    intro n hn
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    omega
  have hATpos : ∀ n ∈ AT, n ≠ 0 := by
    intro n hn
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    omega
  obtain ⟨XL, hXL⟩ := clear_denoms AL hALpos
  obtain ⟨XT, hXT⟩ := clear_denoms AT hATpos
  set DL : ℕ := ∏ n ∈ AL, n with hDL
  set DT : ℕ := ∏ n ∈ AT, n with hDT
  have hnDL : ¬ p ∣ DL := not_dvd_prod hp AL fun n hn => (Finset.mem_filter.1 hn).2
  have hnDT : ¬ p ∣ DT := not_dvd_prod hp AT fun n hn => (Finset.mem_filter.1 hn).2
  have hnD : ¬ p ∣ DL * DT := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
    · exact hnDL h'
    · exact hnDT h'
  set SL := ∑ n ∈ AL, (1 : ℚ) / n with hSL
  set ST := ∑ n ∈ AT, (1 : ℚ) / n with hST
  -- splitting the two sums
  have hsplitL : (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n) = 1 / p + SL := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc c d) (fun n => p ∣ n), hLf,
      Finset.sum_singleton]
  have hsplitT : (∑ n ∈ Finset.Icc (B - h) B, (1 : ℚ) / n)
      = (∑ n ∈ M, (1 : ℚ) / n) + ST := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (B - h) B) (fun n => p ∣ n)]
  rw [hsplitL, hsplitT] at hz
  -- at most one multiple of `p` in `T`
  have huniq : ∀ n ∈ M, ∀ n' ∈ M, n = n' := by
    intro n hn n' hn'
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn1', hn2'⟩ := Finset.mem_filter.1 hn'
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 hn1
    obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hn1'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hd : p ∣ n' - n := Nat.dvd_sub hn2' hn2
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : p ∣ n - n' := Nat.dvd_sub hn2 hn2'
      have := Nat.le_of_dvd (by omega) hd
      omega
  rcases Finset.eq_empty_or_nonempty M with hM0 | ⟨n₀, hn₀⟩
  · -- no multiple of `p` in `T`: then `p ∣ DL * DT`
    exfalso
    rw [hM0, Finset.sum_empty, zero_add] at hz
    have hz' : 1 + p * (SL + ST) = p * z := by
      rw [← hz]; field_simp; ring
    have key : ((DL * DT : ℕ) : ℤ) = p * (DL * DT * z - DT * XL - DL * XT) := by
      have : ((DL * DT : ℕ) : ℚ) = ((p * (DL * DT * z - DT * XL - DL * XT) : ℤ) : ℚ) := by
        push_cast
        linear_combination ((DL : ℚ) * DT) * hz' + (-(p : ℚ) * DT) * hXL
          + (-(p : ℚ) * DL) * hXT
      exact_mod_cast this
    exact hnD (Int.natCast_dvd_natCast.1 ⟨_, key⟩)
  · -- one multiple `n₀ = p * j`
    have hMs : M = {n₀} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hn₀, fun n hn => huniq n hn n₀ hn₀⟩
    obtain ⟨hn₀I, hpn₀⟩ := Finset.mem_filter.1 hn₀
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hn₀I
    obtain ⟨j, hj⟩ := hpn₀
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp at hj
      omega
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj0
    rw [hMs, Finset.sum_singleton, hj] at hz
    push_cast at hz
    have hz' : (j + 1) + p * j * (SL + ST) = p * j * z := by
      rw [← hz]; field_simp; ring
    have key : (((j + 1) * (DL * DT) : ℕ) : ℤ)
        = p * (j * DL * DT * z - j * DT * XL - j * DL * XT) := by
      have : (((j + 1) * (DL * DT) : ℕ) : ℚ)
          = ((p * (j * DL * DT * z - j * DT * XL - j * DL * XT) : ℤ) : ℚ) := by
        push_cast
        linear_combination ((DL : ℚ) * DT) * hz' + (-(p : ℚ) * j * DT) * hXL
          + (-(p : ℚ) * j * DL) * hXT
      exact_mod_cast this
    have hdiv : p ∣ (j + 1) * (DL * DT) := Int.natCast_dvd_natCast.1 ⟨_, key⟩
    have hpj : p ∣ j + 1 := by
      rcases (Nat.Prime.dvd_mul hp).1 hdiv with h' | h'
      · exact h'
      · exact absurd h' hnD
    obtain ⟨t, ht⟩ := hpj
    have e : n₀ + p = p ^ 2 * t := by
      rw [hj, pow_two, mul_assoc, ← ht]; ring
    have e2 : B + p = (B - n₀) + (n₀ + p) := by omega
    rw [e2, e, Nat.add_mul_mod_self_left]
    exact (Nat.mod_le _ _).trans (by omega)

/-- Regression guard on a fixed instance: `1/3 + 1/4 + 1/5 + 1/6 + 1/20 = 1`
(`L = [3, 6]`, `T = {20}`, `p = 5`, `h = 0`). -/
example : (20 + 5) % 5 ^ 2 ≤ 0 :=
  residue_r1 3 6 0 20 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1, by simp [Finset.sum_Icc_succ_top]; norm_num⟩

end HarmonicComparable
