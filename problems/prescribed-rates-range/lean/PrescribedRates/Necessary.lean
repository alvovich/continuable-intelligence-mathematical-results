import Mathlib
import PrescribedRates.Counting

set_option autoImplicit false

namespace PrescribedRates

/-- Proposition C1 (the necessary condition (NC)), in the form used for the counterexample. Let
`f > 0` grow between the exponents `θ > 0` and `Θ ≥ 0` on `[1, ∞)`. If the ratio
`(f(m)^(h-1)/m) / (f(n)^h/n)` is unbounded along pairs `m ≤ n` with `m → ∞`, then no set `A`
prescribes `f`, whatever the positive coefficients are. -/
theorem not_prescribes_of_unbounded {h : ℕ} (hh : 1 ≤ h) {f : ℝ → ℝ} {θ Θ : ℝ} (hθ : 0 < θ)
    (hΘ : 0 ≤ Θ) (hpos : ∀ x, 0 < f x)
    (hgrow : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      f x * Real.exp (θ * (Real.log y - Real.log x)) ≤ f y ∧
        f y ≤ f x * Real.exp (Θ * (Real.log y - Real.log x)))
    (hunb : ∀ K U : ℝ, ∃ m n : ℝ, U ≤ m ∧ m ≤ n ∧ K * (f n ^ h / n) < f m ^ (h - 1) / m)
    (b : Fin h → ℕ) (hb : ∀ i, 0 < b i) (A : Set ℕ) : ¬ Prescribes A b f := by
  rintro ⟨⟨c1, C1, x1, hc1, hC1, hD⟩, ⟨c2, C2, x2, hc2, hC2, hR⟩⟩
  set i0 : Fin h := ⟨0, hh⟩ with hi0
  set B : ℕ := ∑ i, b i with hB
  have hb0 : (1 : ℝ) ≤ b i0 := by exact_mod_cast hb i0
  -- the dilation `lam` that forces a new element of `A`
  set t := (|Real.log (C1 / c1)| + 1) / θ with ht
  set lam := Real.exp t with hlam
  have ht0 : 0 ≤ t := by positivity
  have hlam1 : 1 ≤ lam := Real.one_le_exp ht0
  have hlamθ : C1 < c1 * Real.exp (θ * Real.log lam) := by
    rw [hlam, Real.log_exp, ht, mul_div_cancel₀ _ hθ.ne']
    have h1 : C1 / c1 < Real.exp (|Real.log (C1 / c1)| + 1) := by
      calc C1 / c1 = Real.exp (Real.log (C1 / c1)) := (Real.exp_log (by positivity)).symm
        _ < _ := Real.exp_lt_exp.mpr (by linarith [le_abs_self (Real.log (C1 / c1))])
    rw [div_lt_iff₀ hc1] at h1
    linarith
  set Λ : ℝ := (B : ℝ) + b i0 * lam with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : (1 : ℝ) ≤ b i0 * lam := one_le_mul_of_one_le_of_one_le hb0 hlam1
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith
  set E := Real.exp (Θ * Real.log Λ) with hE
  set K := ((B : ℝ) + 1) * C2 * E ^ h / c1 ^ (h - 1) with hK
  obtain ⟨m, n, hUm, hmn, hbig⟩ := hunb K (max (max x1 x2) 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hUm
  have hmx1 : x1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hUm
  have hmx2 : x2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hUm
  have hm0 : 0 < m := by linarith
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hn0 : 0 < n := by linarith
  -- a new element `k0 ∈ A ∩ (n, lam n]`
  have hlamn : n ≤ lam * n := le_mul_of_one_le_left hn0.le hlam1
  have hcnt : (Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ n} : ℝ) <
      Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ lam * n} := by
    have a1 := (hD n (hmx1.trans hmn)).2
    have a2 := (hD (lam * n) ((hmx1.trans hmn).trans hlamn)).1
    have g := (hgrow n (lam * n) hn1 hlamn).1
    rw [Real.log_mul (by positivity) hn0.ne', add_sub_cancel_right] at g
    have hfn := hpos n
    calc (Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ n} : ℝ) ≤ C1 * f n := a1
      _ < c1 * Real.exp (θ * Real.log lam) * f n := mul_lt_mul_of_pos_right hlamθ hfn
      _ = c1 * (f n * Real.exp (θ * Real.log lam)) := by ring
      _ ≤ c1 * f (lam * n) := mul_le_mul_of_nonneg_left g hc1.le
      _ ≤ _ := a2
  obtain ⟨k0, hk0A, hnk0, hk0⟩ := exists_mem_Ioc A (by exact_mod_cast hcnt)
  -- the pigeonhole value `s` and the target `N = s + b i0 k0`
  obtain ⟨s, hsle, hs⟩ := exists_rep_ge A b hb i0 ⌊m⌋₊
  have hrep := hs k0 hk0A
  set N : ℕ := s + b i0 * k0 with hN
  have hNn : n ≤ (N : ℝ) := by
    have : (k0 : ℝ) ≤ b i0 * k0 := le_mul_of_one_le_left (Nat.cast_nonneg _) hb0
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    rw [hN]
    push_cast
    linarith
  have hNΛ : (N : ℝ) ≤ Λ * n := by
    have hfl : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le hm0.le
    have hs' : (s : ℝ) ≤ B * n := by
      have : (s : ℝ) ≤ ((B * ⌊m⌋₊ : ℕ) : ℝ) := by exact_mod_cast hsle
      push_cast at this
      have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      nlinarith
    have hk' : (b i0 : ℝ) * k0 ≤ b i0 * (lam * n) :=
      mul_le_mul_of_nonneg_left hk0 (Nat.cast_nonneg _)
    rw [hN, hΛ]
    push_cast
    nlinarith
  have hRN := (hR N (hmx2.trans (hmn.trans hNn))).2
  beta_reduce at hRN
  rw [Nat.floor_natCast] at hRN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hn0 hNn
  have hfN : f N ≤ f n * E := by
    have g := (hgrow n N hn1 hNn).2
    have hl : Real.log N - Real.log n ≤ Real.log Λ := by
      have := Real.log_le_log hN0 hNΛ
      rw [Real.log_mul (by positivity) hn0.ne'] at this
      linarith
    calc f N ≤ f n * Real.exp (Θ * (Real.log N - Real.log n)) := g
      _ ≤ f n * E := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hΘ)) (hpos n).le
  -- lower and upper bounds for `r(N)`
  have hAm : c1 * f m ≤ (lowPart A ⌊m⌋₊).card := by
    rw [← ncard_eq_card_lowPart A hm0.le]
    exact (hD m hmx1).1
  have hBM : ((B * ⌊m⌋₊ : ℕ) : ℝ) + 1 ≤ ((B : ℝ) + 1) * m := by
    have hfl : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le hm0.le
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hE0 : 0 < E := Real.exp_pos _
  have key : (c1 * f m) ^ (h - 1) ≤ ((B : ℝ) + 1) * m * (C2 * ((f n * E) ^ h / n)) := by
    calc (c1 * f m) ^ (h - 1) ≤ ((lowPart A ⌊m⌋₊).card : ℝ) ^ (h - 1) :=
          pow_le_pow_left₀ (mul_pos hc1 (hpos m)).le hAm _
      _ ≤ (((B * ⌊m⌋₊ : ℕ) : ℝ) + 1) * rep A b N := hrep
      _ ≤ (((B : ℝ) + 1) * m) * (C2 * (f N ^ h / N)) :=
          mul_le_mul hBM hRN (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((B : ℝ) + 1) * m * (C2 * ((f n * E) ^ h / n)) := by
          have hq : f N ^ h / N ≤ (f n * E) ^ h / n :=
            div_le_div₀ (pow_pos (mul_pos (hpos n) hE0) h).le
              (pow_le_pow_left₀ (hpos _).le hfN h) hn0 hNn
          gcongr
  have hc1m : 0 < c1 ^ (h - 1) * m := by positivity
  have hlt := mul_lt_mul_of_pos_left hbig hc1m
  have e1 : c1 ^ (h - 1) * m * (f m ^ (h - 1) / m) = (c1 * f m) ^ (h - 1) := by
    rw [mul_pow]
    field_simp
  have e2 : c1 ^ (h - 1) * m * (K * (f n ^ h / n)) =
      ((B : ℝ) + 1) * m * (C2 * ((f n * E) ^ h / n)) := by
    rw [hK, mul_pow]
    field_simp
  linarith

end PrescribedRates
