import PrescribedRates.Main

/-!
# The form over the integers

The question is printed with `r_{A,h}(n) ≍ f(n)^h / n` over the integers `n`. For the function of
the main theorem this form implies `Prescribes`, so it fails as well.
-/

set_option autoImplicit false

namespace PrescribedRates

/-- The value at the integer part: `f(⌊x⌋) ≤ f(x) ≤ 4 f(⌊x⌋)` for `x ≥ 2`. -/
lemma fOf_floor (h : ℕ) (hh : 3 ≤ h) {x : ℝ} (hx : 2 ≤ x) :
    fOf h ⌊x⌋₊ ≤ fOf h x ∧ fOf h x ≤ 4 * fOf h ⌊x⌋₊ := by
  have hn1 : (1 : ℝ) ≤ ⌊x⌋₊ := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx2 : x ≤ 2 * ⌊x⌋₊ := by
    have := Nat.lt_floor_add_one x
    linarith
  have hg := fex_growth (betaOf h) (gammaOf h) (gammaOf_nonneg h) hn1 hnx
  have hθ := slope_low_pos h hh
  have hΘ := slope_high_le h hh
  have hpos := fex_pos (betaOf h) (gammaOf h) (⌊x⌋₊ : ℝ)
  have hl : 0 ≤ Real.log x - Real.log ⌊x⌋₊ := sub_nonneg.2 (Real.log_le_log (by linarith) hnx)
  have hl2 : Real.log x - Real.log ⌊x⌋₊ ≤ Real.log 2 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  unfold fOf
  constructor
  · have hE : 1 ≤ Real.exp ((betaOf h - 2 * gammaOf h) * (Real.log x - Real.log ⌊x⌋₊)) :=
      Real.one_le_exp (mul_nonneg hθ.le hl)
    exact le_trans (le_mul_of_one_le_right hpos.le hE) hg.1
  · have hE : Real.exp ((betaOf h + 2 * gammaOf h) * (Real.log x - Real.log ⌊x⌋₊)) ≤ 4 := by
      have h4 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = Real.log 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
      rw [← h4]
      refine Real.exp_le_exp.2 ?_
      calc (betaOf h + 2 * gammaOf h) * (Real.log x - Real.log ⌊x⌋₊)
          ≤ 2 * (Real.log x - Real.log ⌊x⌋₊) := mul_le_mul_of_nonneg_right hΘ hl
        _ ≤ 2 * Real.log 2 := by linarith
    calc fex (betaOf h) (gammaOf h) x
        ≤ fex (betaOf h) (gammaOf h) ⌊x⌋₊ *
          Real.exp ((betaOf h + 2 * gammaOf h) * (Real.log x - Real.log ⌊x⌋₊)) := hg.2
      _ ≤ fex (betaOf h) (gammaOf h) ⌊x⌋₊ * 4 := mul_le_mul_of_nonneg_left hE hpos.le
      _ = 4 * fex (betaOf h) (gammaOf h) ⌊x⌋₊ := mul_comm _ _

/-- The form over the integers implies `Prescribes` for the function of the main theorem. -/
lemma prescribes_of_integers (h : ℕ) (hh : 3 ≤ h) (b : Fin h → ℕ) (A : Set ℕ)
    (hcount : SameOrder (fun x => (Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ x} : ℝ)) (fOf h))
    (hrep : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (fOf h n ^ h / n) ≤ rep A b n ∧ (rep A b n : ℝ) ≤ C * (fOf h n ^ h / n)) :
    Prescribes A b (fOf h) := by
  obtain ⟨c, C, hc, hC, n₀, hn⟩ := hrep
  refine ⟨hcount, c / 4 ^ h, 2 * C, max ((n₀ : ℝ) + 1) 2, by positivity, by positivity,
    fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxn : (n₀ : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) hx
  have hn0 : n₀ ≤ ⌊x⌋₊ := by
    have : n₀ + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  obtain ⟨hlo, hhi⟩ := hn ⌊x⌋₊ hn0
  obtain ⟨hf1, hf2⟩ := fOf_floor h hh hx2
  have hn1 : (1 : ℝ) ≤ ⌊x⌋₊ := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx2n : x ≤ 2 * ⌊x⌋₊ := by
    have := Nat.lt_floor_add_one x
    linarith
  have hfn : 0 < fOf h ⌊x⌋₊ := fex_pos _ _ _
  have hfx : 0 < fOf h x := fex_pos _ _ _
  constructor
  · have h1 : fOf h x ^ h ≤ 4 ^ h * fOf h ⌊x⌋₊ ^ h := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hfx.le hf2 h
    have h2 : fOf h x ^ h / x ≤ 4 ^ h * fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊ :=
      div_le_div₀ (by positivity) h1 (by linarith) hnx
    have e : c / 4 ^ h * (4 ^ h * fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊) = c * (fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊) := by
      field_simp
    calc c / 4 ^ h * (fOf h x ^ h / x)
        ≤ c / 4 ^ h * (4 ^ h * fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = c * (fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊) := e
      _ ≤ rep A b ⌊x⌋₊ := hlo
  · have h1 : fOf h ⌊x⌋₊ ^ h ≤ fOf h x ^ h := pow_le_pow_left₀ hfn.le hf1 h
    have h3 : fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊ ≤ 2 * (fOf h x ^ h / x) := by
      rw [div_le_iff₀ (by linarith)]
      have e : 2 * (fOf h x ^ h / x) * ⌊x⌋₊ = fOf h x ^ h * (2 * ⌊x⌋₊ / x) := by ring
      rw [e]
      have h4 : 1 ≤ 2 * (⌊x⌋₊ : ℝ) / x := (one_le_div (by linarith)).2 hx2n
      exact h1.trans (le_mul_of_one_le_right (by positivity) h4)
    calc (rep A b ⌊x⌋₊ : ℝ) ≤ C * (fOf h ⌊x⌋₊ ^ h / ⌊x⌋₊) := hhi
      _ ≤ C * (2 * (fOf h x ^ h / x)) := mul_le_mul_of_nonneg_left h3 hC.le
      _ = 2 * C * (fOf h x ^ h / x) := by ring

/-- **The answer over the integers.** For every `h ≥ 3`, the function of the main theorem admits no
set `A` and no positive coefficients with `|A ∩ [1, x]| ≍ f(x)` and `r_{A,h}(n) ≍ f(n)^h / n` over
the integers `n`. -/
theorem main_integers (h : ℕ) (hh : 3 ≤ h) (b : Fin h → ℕ) (hb : ∀ i, 0 < b i) (A : Set ℕ) :
    ¬ (SameOrder (fun x => (Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ x} : ℝ)) (fOf h) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        c * (fOf h n ^ h / n) ≤ rep A b n ∧ (rep A b n : ℝ) ≤ C * (fOf h n ^ h / n)) := by
  rintro ⟨hcount, hrep⟩
  have hθ := slope_low_pos h hh
  exact not_prescribes_of_unbounded (by omega) hθ (by linarith [gammaOf_nonneg h]) (fex_pos _ _)
    (fun x y hx hxy => fex_growth _ _ (gammaOf_nonneg h) hx hxy) (unbounded_fOf h hh) b hb A
    (prescribes_of_integers h hh b A hcount hrep)

end PrescribedRates
