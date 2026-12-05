import AliquotSmooth.Density

/-!
# Powers of two in the sum of divisors of odd integers

For every `j`, the odd `m` with `¬ 2 ^ (j + 1) ∣ σ(m)` have at most `j` primes that divide them
exactly once, so they form a set of density `0`.
-/

set_option autoImplicit false

open Finset Filter Topology

namespace AliquotSmooth

/-- An odd `m` with `¬ 2 ^ (j + 1) ∣ σ(m)` has at most `j` primes that divide it exactly once. -/
theorem card_simplePrimes_le_of_not_dvd {m j : ℕ} (hm : Odd m) (h : ¬ 2 ^ (j + 1) ∣ sigma m) :
    #(simplePrimes m) ≤ j := by
  by_contra hlt
  exact h ((pow_dvd_pow 2 (by omega)).trans (two_pow_dvd_sigma hm))

/-- For every `j` and every `θ > 0`, the odd `m < X` with `¬ 2 ^ (j + 1) ∣ σ(m)` number at most
`θ X + C`. -/
theorem card_odd_not_dvd_sigma_le (j : ℕ) {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, ∀ X : ℕ,
    (#{m ∈ range X | Odd m ∧ ¬ 2 ^ (j + 1) ∣ sigma m} : ℝ) ≤ θ * X + C := by
  obtain ⟨C, hC⟩ := density_few_simple hθ j
  refine ⟨C, fun X => le_trans ?_ (hC X)⟩
  have hsub : {m ∈ range X | Odd m ∧ ¬ 2 ^ (j + 1) ∣ sigma m} ⊆
      {m ∈ range X | #(simplePrimes m) ≤ j} := by
    intro m hm
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, card_simplePrimes_le_of_not_dvd hm.2.1 hm.2.2⟩
  exact_mod_cast card_le_card hsub

/-- The hypothesis of `card_odd_not_dvd_sigma_le` is satisfiable. -/
theorem card_odd_not_dvd_sigma_le_witness : ∃ _ : ℕ, ∃ θ : ℝ, ∃ _ : 0 < θ, True :=
  ⟨0, 1, one_pos, trivial⟩

/-- For every `j`, the odd `m` with `¬ 2 ^ (j + 1) ∣ σ(m)` have density `0`. -/
theorem density_odd_not_dvd_sigma (j : ℕ) :
    Tendsto (fun X : ℕ => (#{m ∈ range X | Odd m ∧ ¬ 2 ^ (j + 1) ∣ sigma m} : ℝ) / X)
      atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (by positivity),
    fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := card_odd_not_dvd_sigma_le j (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C 0 / ε)
  filter_upwards [eventually_gt_atTop N] with X hX
  have hXN : (N : ℝ) < X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := lt_of_le_of_lt (Nat.cast_nonneg N) hXN
  have hM : 2 * max C 0 < ε * X := by
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  rw [div_lt_iff₀ hX0]
  have := hC X
  have := le_max_left C 0
  nlinarith

end AliquotSmooth
