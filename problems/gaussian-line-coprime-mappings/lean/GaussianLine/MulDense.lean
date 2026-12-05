import Mathlib

/-!
# Products of powers of two primes are multiplicatively dense
-/

set_option autoImplicit false

namespace GaussianLine

/-- The chain of products `p ^ x₀ * g ^ k` meets every `[R, θ R]`. -/
theorem dense_of_ratio {p q c d : ℕ} (hp : 1 < p) (hq : 0 < q) {θ : ℝ}
    (h1 : (1 : ℝ) < (q : ℝ) ^ c / (p : ℝ) ^ d) (h2 : (q : ℝ) ^ c / (p : ℝ) ^ d ≤ θ) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∃ x y : ℕ, R ≤ (p : ℝ) ^ x * (q : ℝ) ^ y ∧
      (p : ℝ) ^ x * (q : ℝ) ^ y ≤ θ * R := by
  set g : ℝ := (q : ℝ) ^ c / (p : ℝ) ^ d with hg
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (p : ℝ) h1
  refine ⟨(p : ℝ) ^ (d * K), fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR
  have hR1 : (1 : ℝ) ≤ R := le_trans (one_le_pow₀ hp1.le) hR
  obtain ⟨x₀, hx1, hx2⟩ := exists_nat_pow_near hR1 hp1
  have hdK : d * K ≤ x₀ := by
    have : (p : ℝ) ^ (d * K) < (p : ℝ) ^ (x₀ + 1) := lt_of_le_of_lt hR hx2
    have := (pow_lt_pow_iff_right₀ hp1).1 this
    omega
  have hex : ∃ k : ℕ, R ≤ (p : ℝ) ^ x₀ * g ^ k := by
    refine ⟨K, hx2.le.trans ?_⟩
    rw [pow_succ]
    gcongr
  classical
  set k := Nat.find hex with hk
  have hkR : R ≤ (p : ℝ) ^ x₀ * g ^ k := Nat.find_spec hex
  have hkK : k ≤ K := Nat.find_min' hex (by
    refine hx2.le.trans ?_
    rw [pow_succ]
    gcongr)
  have hle : (p : ℝ) ^ x₀ * g ^ k ≤ θ * R := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, mul_one]
      nlinarith
    · have hlt : ¬ R ≤ (p : ℝ) ^ x₀ * g ^ (k - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel] at hlt
      rw [hm, pow_succ, ← mul_assoc]
      have : 0 < (p : ℝ) ^ x₀ * g ^ m := by positivity
      calc (p : ℝ) ^ x₀ * g ^ m * g ≤ R * θ := by
            apply mul_le_mul hlt.le h2 (by positivity) hR0.le
        _ = θ * R := mul_comm _ _
  have hdk : d * k ≤ x₀ := (Nat.mul_le_mul_left d hkK).trans hdK
  have heq : (p : ℝ) ^ x₀ * g ^ k = (p : ℝ) ^ (x₀ - d * k) * (q : ℝ) ^ (c * k) := by
    rw [hg, div_pow, ← pow_mul, ← pow_mul]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hdk
    rw [he, Nat.add_sub_cancel_left, pow_add]
    field_simp
  exact ⟨x₀ - d * k, c * k, heq ▸ hkR, heq ▸ hle⟩

/-- Products `p ^ x * q ^ y` of powers of two distinct primes meet `[R, θ R]` for large `R`. -/
theorem exists_pow_mul_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {θ : ℝ}
    (hθ : 1 < θ) : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∃ x y : ℕ,
      R ≤ (p : ℝ) ^ x * (q : ℝ) ^ y ∧ (p : ℝ) ^ x * (q : ℝ) ^ y ≤ θ * R := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hlθ : 0 < Real.log θ := Real.log_pos hθ
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log p / Real.log θ)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le
    (Real.log q / Real.log p) hn0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  have hk0' : 0 < k := by exact_mod_cast hk0
  have hbound : |(k : ℝ) * Real.log q - j * Real.log p| < Real.log θ := by
    have h1 : (k : ℝ) * Real.log q - j * Real.log p
        = ((k : ℝ) * (Real.log q / Real.log p) - j) * Real.log p := by field_simp
    rw [h1, abs_mul, abs_of_pos hlp]
    have hjk' : |(k : ℝ) * (Real.log q / Real.log p) - j| ≤ 1 / (n + 1) := by
      simpa using hjk
    calc _ ≤ 1 / ((n : ℝ) + 1) * Real.log p := by gcongr
      _ < Real.log θ := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hlθ] at hn
        nlinarith
  have hj0 : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0'
    have hjk' : |(k : ℝ) * (Real.log q / Real.log p) - j| ≤ 1 / (n + 1) := by
      simpa using hjk
    have h3 : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h4 : 0 < (k : ℝ) * (Real.log q / Real.log p) := by positivity
    have := (abs_le.1 (hjk'.trans h3)).2
    linarith
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  have hne : (q : ℝ) ^ k ≠ (p : ℝ) ^ j := by
    intro h
    have h' : q ^ k = p ^ j := by exact_mod_cast h
    have hdvd : q ∣ p ^ j := h' ▸ dvd_pow_self q hk0'.ne'
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdvd)).symm
  have hb : |Real.log ((q : ℝ) ^ k / (p : ℝ) ^ j)| < Real.log θ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    simpa using hbound
  have hpos : 0 < (q : ℝ) ^ k / (p : ℝ) ^ j := by positivity
  have hne1 : (q : ℝ) ^ k / (p : ℝ) ^ j ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by positivity)]
    exact hne
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hinv : (p : ℝ) ^ j / (q : ℝ) ^ k = ((q : ℝ) ^ k / (p : ℝ) ^ j)⁻¹ := (inv_div _ _).symm
    have h1 : 1 < (p : ℝ) ^ j / (q : ℝ) ^ k := by
      rw [hinv]
      exact (one_lt_inv₀ hpos).2 hlt
    have h2 : (p : ℝ) ^ j / (q : ℝ) ^ k ≤ θ := by
      rw [← Real.log_le_log_iff (by positivity) (by linarith), hinv, Real.log_inv]
      linarith [(abs_lt.1 hb).1]
    obtain ⟨R₀, hR₀⟩ := dense_of_ratio hq.one_lt hp.pos h1 h2
    refine ⟨R₀, fun R hR => ?_⟩
    obtain ⟨x, y, h3, h4⟩ := hR₀ R hR
    exact ⟨y, x, by rwa [mul_comm], by rwa [mul_comm]⟩
  · have h2 : (q : ℝ) ^ k / (p : ℝ) ^ j ≤ θ := by
      rw [← Real.log_le_log_iff hpos (by linarith)]
      linarith [(abs_lt.1 hb).2]
    exact dense_of_ratio hp.one_lt hq.pos hgt h2

end GaussianLine
