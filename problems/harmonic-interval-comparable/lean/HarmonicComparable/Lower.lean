import HarmonicComparable.Smooth

set_option autoImplicit false

/-!
# The top interval carries a small sum, and the lower interval starts below `d / 2`

`tail_lt`: in a disjoint pair `[c, d]`, `[a, B]` with an integral sum, `R ≥ 4` and
`R (2 R R!) ≤ B` give `R H(a, B) < 4` (`length_lt`: `R (B + 1 - a) < 2 B`, so `2 a > B` and
`H(a, B) ≤ (B + 1 - a) / a`).

`harmonic_le_log`: `H(c, d) ≤ log d - log (c - 1)` for `2 ≤ c ≤ d + 1`, from
`1/n ≤ log n - log (n - 1)` (mathlib's `Real.log_le_sub_one_of_pos` at `(n - 1)/n`).

`lower_half`: if moreover `d ≥ 11` and `32 (2 · 32 · 32!) ≤ B`, then `2 c ≤ d`. Otherwise
`H(c, d) ≤ log 2 + 1/10` and `H(a, B) < 1/8`, so the positive integral sum is below `1`.
-/

namespace HarmonicComparable

open Finset

/-- The sum of `1/n` over `[a, B]` is at most `(B + 1 - a) / a`. -/
theorem sum_Icc_le (a B : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n ≤ ((B + 1 - a : ℕ) : ℝ) / a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  calc ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n ≤ ∑ _n ∈ Finset.Icc a B, (1 : ℝ) / a :=
        Finset.sum_le_sum fun n hn =>
          one_div_le_one_div_of_le haR (by exact_mod_cast (Finset.mem_Icc.1 hn).1)
    _ = ((B + 1 - a : ℕ) : ℝ) / a := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one_div]

/-- **The top sum is small.** -/
theorem tail_lt (c d a B R : ℕ) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hda : d < a) (haB : a ≤ B)
    (hR : 4 ≤ R) (hB : R * (2 * R * R.factorial) ≤ B)
    (hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) :
    (R : ℝ) * ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n < 4 := by
  have hRk := pair_length_lt c d a B R hc1 hcd hda haB hB hz
  have h4k : 4 * (B + 1 - a) ≤ R * (B + 1 - a) := Nat.mul_le_mul_right _ hR
  have h2a : B < 2 * a := by omega
  have ha : 1 ≤ a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hs := sum_Icc_le a B ha
  have hRk' : (R : ℝ) * ((B + 1 - a : ℕ) : ℝ) < 2 * B := by exact_mod_cast hRk
  have h2a' : (B : ℝ) < 2 * a := by exact_mod_cast h2a
  calc (R : ℝ) * ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n ≤ R * (((B + 1 - a : ℕ) : ℝ) / a) := by
        gcongr
    _ = (R * ((B + 1 - a : ℕ) : ℝ)) / a := by ring
    _ < 4 := by rw [div_lt_iff₀ haR]; linarith

/-- `1/n ≤ log n - log (n - 1)` for `n ≥ 2`. -/
theorem one_div_le_log_sub (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) / n ≤ Real.log n - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
  rw [Real.log_div hn1.ne' hn0.ne', hcast] at h
  have e : ((n : ℝ) - 1) / n - 1 = -(1 / n) := by field_simp; ring
  rw [hcast]
  linarith

/-- `H(c, c - 1 + m) ≤ log (c - 1 + m) - log (c - 1)` for `c ≥ 2`. -/
theorem harmonic_le_log (c : ℕ) (hc : 2 ≤ c) :
    ∀ m : ℕ, ∑ n ∈ Finset.Icc c (c - 1 + m), (1 : ℝ) / n
      ≤ Real.log ((c - 1 + m : ℕ) : ℝ) - Real.log ((c - 1 : ℕ) : ℝ) := by
  intro m
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.add_zero, sub_self]
  | succ m ih =>
    rw [show c - 1 + (m + 1) = (c - 1 + m) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega)]
    have h := one_div_le_log_sub (c - 1 + m + 1) (by omega)
    rw [show c - 1 + m + 1 - 1 = c - 1 + m by omega] at h
    linarith

/-- **The lower interval starts below `d / 2`.** -/
theorem lower_half (c d a B : ℕ) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hda : d < a) (haB : a ≤ B)
    (hd : 11 ≤ d) (hB : 32 * (2 * 32 * (32 : ℕ).factorial) ≤ B)
    (hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) :
    2 * c ≤ d := by
  by_contra hcon
  push Not at hcon
  have htail := tail_lt c d a B 32 hc1 hcd hda haB (by norm_num) hB hz
  obtain ⟨z, hz⟩ := hz
  have hzR : (∑ n ∈ Finset.Icc c d, (1 : ℝ) / n) + (∑ n ∈ Finset.Icc a B, (1 : ℝ) / n) = z := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this
    exact this
  -- the lower sum
  have hc6 : 6 ≤ c := by omega
  have hL := harmonic_le_log c (by omega) (d + 1 - c)
  rw [show c - 1 + (d + 1 - c) = d by omega] at hL
  have hc1R : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c - 1)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsplit : Real.log d - Real.log ((c - 1 : ℕ) : ℝ)
      = Real.log 2 + Real.log (d / (2 * ((c - 1 : ℕ) : ℝ))) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_div hdR.ne' hc1R.ne']
    congr 1
    field_simp
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d / (2 * ((c - 1 : ℕ) : ℝ)) by
    positivity)
  have hratio : (d : ℝ) / (2 * ((c - 1 : ℕ) : ℝ)) - 1 ≤ 1 / 10 := by
    have h1 : (d : ℝ) ≤ 2 * ((c - 1 : ℕ) : ℝ) + 1 := by
      have : d ≤ 2 * (c - 1) + 1 := by omega
      exact_mod_cast this
    have h2 : (5 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ c - 1)
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  have hlog2 : Real.log 2 < 6932 / 10000 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hLsum : ∑ n ∈ Finset.Icc c d, (1 : ℝ) / n < 7932 / 10000 := by
    rw [hsplit] at hL
    linarith
  -- the integer
  have hpos : (0 : ℝ) < (∑ n ∈ Finset.Icc c d, (1 : ℝ) / n) := by
    refine Finset.sum_pos (fun n hn => ?_) ⟨c, Finset.mem_Icc.2 ⟨le_rfl, hcd⟩⟩
    have := (Finset.mem_Icc.1 hn).1
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hTnn : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n :=
    Finset.sum_nonneg fun n _ => by positivity
  have hz1 : (1 : ℝ) ≤ z := by
    have : (0 : ℝ) < z := by rw [← hzR]; linarith
    have : (0 : ℤ) < z := by exact_mod_cast this
    exact_mod_cast this
  push_cast at htail
  linarith

end HarmonicComparable
