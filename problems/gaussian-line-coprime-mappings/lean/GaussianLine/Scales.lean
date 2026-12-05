import Mathlib

/-!
# Scales with many primes `3 mod 4`
-/

set_option autoImplicit false

namespace GaussianLine

open Finset ArithmeticFunction.vonMangoldt

/-- For every ratio `l > 1` there are arbitrarily large `i` with at least `l ^ i / (4 (i + 1))`
primes `3 mod 4`, not dividing `D`, in `[l ^ i, l ^ (i + 1))`. -/
theorem exists_scale {D : ℤ} (hD : D ≠ 0) {l : ℝ} (hl : 1 < l) (i₀ : ℕ) :
    ∃ i, i₀ ≤ i ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ D ∧ l ^ i ≤ p ∧ (p : ℝ) < l ^ (i + 1)) ∧
        l ^ i / (4 * (i + 1)) ≤ #T := by
  classical
  by_contra hcon
  push Not at hcon
  have hl0 : 0 < l := by linarith
  set ℓ := Real.log l with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hl
  have hidx : ∀ n : ℕ, ∃ i : ℕ, 1 ≤ n → l ^ i ≤ (n : ℝ) ∧ (n : ℝ) < l ^ (i + 1) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨i, h1, h2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ n by exact_mod_cast hn) hl
      exact ⟨i, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose idx hidx using hidx
  have hunit : IsUnit (3 : ZMod 4) := by decide
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound hunit
  set r : ℕ → ℝ := residueClass (3 : ZMod 4) with hr
  have hr0 : ∀ n, 0 ≤ r n := residueClass_nonneg _
  set h : ℕ → ℝ := fun n => if n.Prime then 0 else r n with hh
  set g : ℕ → ℝ := fun n => if n.Prime then r n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]
    split_ifs
    exacts [hr0 n, le_rfl]
  have hh0 : ∀ n, 0 ≤ h n := fun n => by
    simp only [hh]
    split_ifs
    exacts [le_rfl, hr0 n]
  have hsumh : Summable fun n : ℕ => h n / n := summable_residueClass_non_primes_div _
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (l ^ i₀) (|(D : ℝ)| + 1))
  set K₀ : ℝ := ∑ n ∈ range N₀, g n / n with hK₀
  have hpow : ∀ (n : ℕ) (s : ℝ), 0 < s → ∀ c : ℝ, 0 ≤ c → c / (n : ℝ) ^ (1 + s) ≤ c / n := by
    intro n s hs c hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : 1 + s ≠ 0)]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (n : ℝ) ≤ (n : ℝ) ^ (1 + s) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      gcongr
  have hgbound : ∀ s : ℝ, 0 < s → ∀ F : Finset ℕ,
      ∑ n ∈ F, g n / (n : ℝ) ^ (1 + s) ≤ K₀ + (1 / (4 * s) + ℓ / 4) := by
    intro s hs F
    set F' : Finset ℕ := {n ∈ F | N₀ ≤ n ∧ g n ≠ 0} with hF'
    have hsplit : ∑ n ∈ F, g n / (n : ℝ) ^ (1 + s)
        ≤ K₀ + ∑ n ∈ F', g n / (n : ℝ) ^ (1 + s) := by
      rw [← sum_filter_add_sum_filter_not F (fun n => N₀ ≤ n ∧ g n ≠ 0), add_comm]
      refine add_le_add ?_ le_rfl
      calc ∑ n ∈ F with ¬ (N₀ ≤ n ∧ g n ≠ 0), g n / (n : ℝ) ^ (1 + s)
          ≤ ∑ n ∈ F with ¬ (N₀ ≤ n ∧ g n ≠ 0), (if n < N₀ then g n / n else 0) := by
            refine sum_le_sum fun n hn => ?_
            have hn' := (mem_filter.1 hn).2
            split_ifs with hlt
            · exact hpow n s hs _ (hg0 n)
            · have : g n = 0 := by
                by_contra hne
                exact hn' ⟨not_lt.1 hlt, hne⟩
              simp [this]
        _ = ∑ n ∈ {n ∈ F | ¬ (N₀ ≤ n ∧ g n ≠ 0)} with n < N₀, g n / n :=
            (sum_filter _ _).symm
        _ ≤ K₀ := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => div_nonneg (hg0 n)
              (Nat.cast_nonneg n))
            intro n hn
            exact mem_range.2 (mem_filter.1 hn).2
    refine hsplit.trans (add_le_add le_rfl ?_)
    have hF'p : ∀ n ∈ F', n.Prime ∧ n % 4 = 3 ∧ ¬ (n : ℤ) ∣ D ∧ l ^ idx n ≤ (n : ℝ) ∧
        (n : ℝ) < l ^ (idx n + 1) ∧ i₀ ≤ idx n ∧ g n = Real.log n := by
      intro n hn
      obtain ⟨-, hnN, hgn⟩ := mem_filter.1 hn
      have hnp : n.Prime := by
        by_contra hnp
        exact hgn (by simp [hg, hnp])
      have hgr : g n = r n := by simp [hg, hnp]
      have hmod : (n : ZMod 4) = 3 := by
        by_contra hmod
        apply hgn
        rw [hgr, hr]
        simp [residueClass, hmod]
      have hnR : max (l ^ i₀) (|(D : ℝ)| + 1) ≤ n := hN₀.trans (by exact_mod_cast hnN)
      obtain ⟨h1, h2⟩ := hidx n hnp.one_lt.le
      refine ⟨hnp, ?_, ?_, h1, h2, ?_, ?_⟩
      · have : (n : ZMod 4) = ((3 : ℕ) : ZMod 4) := by rw [hmod]; rfl
        exact (ZMod.natCast_eq_natCast_iff' n 3 4).1 this
      · intro hdvd
        have h3 := Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd)
        have h4 : (n : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast h3
        linarith [(le_max_right _ _).trans hnR]
      · by_contra hlt
        push Not at hlt
        have h3 : l ^ (idx n + 1) ≤ l ^ i₀ := pow_le_pow_right₀ hl.le hlt
        linarith [(le_max_left _ _).trans hnR]
      · rw [hgr, hr]
        simp only [residueClass, Set.indicator, Set.mem_ofPred_eq, hmod, if_true]
        exact ArithmeticFunction.vonMangoldt_apply_prime hnp
    set ρ : ℝ := Real.exp (-(s * ℓ)) with hρ
    have hρ0 : 0 < ρ := Real.exp_pos _
    have hsℓ : 0 < s * ℓ := mul_pos hs hℓ0
    have hρ1 : ρ < 1 := by
      rw [hρ, Real.exp_lt_one_iff]
      linarith
    have hfib : ∀ i ∈ F'.image idx,
        ∑ n ∈ F' with idx n = i, g n / (n : ℝ) ^ (1 + s) ≤ ℓ / 4 * ρ ^ i := by
      intro i hi
      obtain ⟨n₀, hn₀, rfl⟩ := mem_image.1 hi
      set i := idx n₀ with hidef
      have hi₀ : i₀ ≤ i := (hF'p n₀ hn₀).2.2.2.2.2.1
      have hcard := hcon i hi₀ {n ∈ F' | idx n = i} (by
        intro p hp
        obtain ⟨hpF, hpi⟩ := mem_filter.1 hp
        obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := hF'p p hpF
        rw [hpi] at a4 a5
        exact ⟨a1, a2, a3, a4, a5⟩)
      have hlis : (l ^ i : ℝ) ^ (1 + s) = l ^ i * (ρ ^ i)⁻¹ := by
        rw [Real.rpow_add (by positivity), Real.rpow_one, hρ, ← Real.exp_nat_mul,
          ← Real.exp_neg, Real.rpow_def_of_pos (by positivity), Real.log_pow]
        congr 2
        ring
      have hterm : ∀ n ∈ ({n ∈ F' | idx n = i} : Finset ℕ),
          g n / (n : ℝ) ^ (1 + s) ≤ (i + 1) * ℓ / (l ^ i * (ρ ^ i)⁻¹) := by
        intro n hn
        obtain ⟨hnF, hni⟩ := mem_filter.1 hn
        obtain ⟨a1, -, -, a4, a5, -, a7⟩ := hF'p n hnF
        rw [hni] at a4 a5
        have hn0 : (0 : ℝ) < n := by exact_mod_cast a1.pos
        rw [a7, ← hlis]
        have hlog : Real.log n ≤ (i + 1) * ℓ := by
          have := Real.log_le_log hn0 a5.le
          rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
        have hp : (l ^ i : ℝ) ^ (1 + s) ≤ (n : ℝ) ^ (1 + s) :=
          Real.rpow_le_rpow (by positivity) a4 (by linarith)
        have : 0 < (l ^ i : ℝ) ^ (1 + s) := by positivity
        gcongr
      calc _ ≤ ∑ n ∈ F' with idx n = i, (i + 1) * ℓ / (l ^ i * (ρ ^ i)⁻¹) := sum_le_sum hterm
        _ = #{n ∈ F' | idx n = i} * ((i + 1) * ℓ / (l ^ i * (ρ ^ i)⁻¹)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ l ^ i / (4 * (i + 1)) * ((i + 1) * ℓ / (l ^ i * (ρ ^ i)⁻¹)) := by
            refine mul_le_mul_of_nonneg_right hcard.le ?_
            positivity
        _ = ℓ / 4 * ρ ^ i := by
            field_simp
    calc ∑ n ∈ F', g n / (n : ℝ) ^ (1 + s)
        = ∑ i ∈ F'.image idx, ∑ n ∈ F' with idx n = i, g n / (n : ℝ) ^ (1 + s) :=
          (sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem idx hn) _).symm
      _ ≤ ∑ i ∈ F'.image idx, ℓ / 4 * ρ ^ i := sum_le_sum hfib
      _ = ℓ / 4 * ∑ i ∈ F'.image idx, ρ ^ i := by rw [mul_sum]
      _ ≤ ℓ / 4 * (1 - ρ)⁻¹ := by
          have hgeo := hasSum_geometric_of_lt_one hρ0.le hρ1
          have := sum_le_hasSum (F'.image idx) (fun i _ => by positivity) hgeo
          gcongr
      _ ≤ 1 / (4 * s) + ℓ / 4 := by
          have h1 : ρ * (1 + s * ℓ) ≤ 1 := by
            have h2 := Real.add_one_le_exp (s * ℓ)
            have h3 : ρ * Real.exp (s * ℓ) = 1 := by
              rw [hρ, ← Real.exp_add]
              simp
            nlinarith
          have h4 : 0 < 1 - ρ := by linarith
          rw [← div_eq_mul_inv, div_le_iff₀ h4]
          have h5 : (1 / (4 * s) + ℓ / 4) * (1 - ρ) = (1 + s * ℓ) * (1 - ρ) / (4 * s) := by
            field_simp
          rw [h5, le_div_iff₀ (by positivity)]
          nlinarith
  set C₁ : ℝ := ∑' n : ℕ, h n / n with hC₁
  have hmain : ∀ s : ℝ, 0 < s → s ≤ 1 →
      1 / (2 * s) - C ≤ C₁ + (K₀ + (1 / (4 * s) + ℓ / 4)) := by
    intro s hs hs1
    have hx := hC (x := 1 + s) ⟨by linarith, by linarith⟩
    have htot : ((Nat.totient 4 : ℕ) : ℝ) = 2 := by
      have : Nat.totient 4 = 2 := by decide
      rw [this]
      norm_num
    rw [htot, add_sub_cancel_left] at hx
    have hgs : Summable fun n : ℕ => g n / (n : ℝ) ^ (1 + s) :=
      summable_of_sum_le (fun n => div_nonneg (hg0 n) (by positivity)) (hgbound s hs)
    have hhs : Summable fun n : ℕ => h n / (n : ℝ) ^ (1 + s) :=
      Summable.of_nonneg_of_le (fun n => div_nonneg (hh0 n) (by positivity))
        (fun n => hpow n s hs _ (hh0 n)) hsumh
    have hsplit : ∑' n : ℕ, r n / (n : ℝ) ^ (1 + s)
        = ∑' n : ℕ, h n / (n : ℝ) ^ (1 + s) + ∑' n : ℕ, g n / (n : ℝ) ^ (1 + s) := by
      rw [← hhs.tsum_add hgs]
      refine tsum_congr fun n => ?_
      simp only [hh, hg]
      split_ifs <;> simp
    have h1 : ∑' n : ℕ, h n / (n : ℝ) ^ (1 + s) ≤ C₁ :=
      hhs.tsum_le_tsum (fun n => hpow n s hs _ (hh0 n)) hsumh
    have h2 : ∑' n : ℕ, g n / (n : ℝ) ^ (1 + s) ≤ K₀ + (1 / (4 * s) + ℓ / 4) :=
      hgs.tsum_le_of_sum_le (hgbound s hs)
    have h3 : (2 : ℝ)⁻¹ / s = 1 / (2 * s) := by
      field_simp
    rw [h3, hsplit] at hx
    linarith
  set K : ℝ := |C + C₁ + K₀ + ℓ / 4| + 1 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    linarith [abs_nonneg (C + C₁ + K₀ + ℓ / 4)]
  have hfin := hmain (1 / (4 * K)) (by positivity) (by
    rw [div_le_one (by linarith)]
    linarith)
  have e1 : 1 / (2 * (1 / (4 * K))) = 2 * K := by
    field_simp
    norm_num
  have e2 : 1 / (4 * (1 / (4 * K))) = K := by
    field_simp
  rw [e1, e2] at hfin
  have := le_abs_self (C + C₁ + K₀ + ℓ / 4)
  linarith

end GaussianLine
