import ZamesFalbDiscrete.Statement
import ZamesFalbDiscrete.Sound

set_option autoImplicit false

/-!
# Frequency certificates against O'Shea-Zames-Falb multipliers

For frequencies `ω_r ∈ [0, 2π]` and weights `λ_r ≥ 0`, not all zero, put
`W(i) = ∑_r λ_r Re (Gt(ω_r) e^{-i ω_r i})` with `Gt(ω) = G(e^{iω}) - 1/κ`
(`ZamesFalbFrequencies.weighted`). For a multiplier sequence `m`,
`∑_r λ_r Re (M(ω_r) Gt(ω_r)) = ∑_j m_j W(j)`. If `W(j) ≤ W(0)` for all `j` and `W(0) ≥ 0`, then
`m_j ≤ 0` for `j ≠ 0` gives `∑_j m_j W(j) ≥ (∑_j m_j) W(0) ≥ 0`, so `Re (M Gt) < 0` cannot hold
at all `ω_r`. This is the sign of the test of arXiv:2210.14992v1, Theorem 11 (Proposition 1 of
Zhang-Carrasco-Heath), adapted from `ZamesFalbFrequencies.not_hasSuitable` (our note on two
frequencies that exclude a Zames-Falb multiplier) to the class of doubly hyperdominant sequences.
-/

namespace ZamesFalbDiscrete

open Complex

/-- The loop-transformed frequency response `ω ↦ G(e^{iω}) - 1/κ`. -/
noncomputable def shifted (G : ℂ → ℂ) (κ : ℝ) (ω : ℝ) : ℂ :=
  G (exp (ω * I)) - ((1 / κ : ℝ) : ℂ)

/-- `∑_j m_j W(j) = ∑_r λ_r Re (M(ω_r) g(ω_r))` for a summable real sequence `m`. -/
theorem hasSum_weighted_ozf {N : ℕ} {m : ℤ → ℝ} (hs : Summable m) (g : ℝ → ℂ)
    (w lam : Fin N → ℝ) :
    HasSum (fun i : ℤ => m i * ZamesFalbFrequencies.weighted g w lam i)
      (∑ r, lam r * (multiplierResponse m (w r) * g (w r)).re) := by
  have habs : Summable fun i => |m i| := summable_abs_iff.mpr hs
  have h1 : ∀ r, HasSum (fun i : ℤ => lam r * (m i * (g (w r) * exp (-(w r * i * I))).re))
      (lam r * (multiplierResponse m (w r) * g (w r)).re) := fun r =>
    (ZamesFalbFrequencies.hasSum_multiplier habs g (w r)).mul_left _
  have h2 := hasSum_sum fun r (_ : r ∈ Finset.univ) => h1 r
  convert h2 using 1
  funext i
  rw [ZamesFalbFrequencies.weighted, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- A frequency certificate excludes every O'Shea-Zames-Falb multiplier. -/
theorem not_ozfTest_of_certificate {N : ℕ} {G : ℂ → ℂ} {κ : ℝ} {w lam : Fin N → ℝ}
    (hw : ∀ r, w r ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hlam : ∀ r, 0 ≤ lam r)
    (hne : ∃ r, lam r ≠ 0)
    (h0 : 0 ≤ ZamesFalbFrequencies.weighted (shifted G κ) w lam 0)
    (hi : ∀ i : ℤ, ZamesFalbFrequencies.weighted (shifted G κ) w lam i ≤
      ZamesFalbFrequencies.weighted (shifted G κ) w lam 0) :
    ¬ OZFTest G κ := by
  rintro ⟨m, ⟨hneg, hs, hsum⟩, hM⟩
  set W := ZamesFalbFrequencies.weighted (shifted G κ) w lam with hW
  have h1 := hasSum_weighted_ozf hs (shifted G κ) w lam
  have h2 : HasSum (fun i : ℤ => m i * W 0) ((∑' i, m i) * W 0) := hs.hasSum.mul_right _
  have h3 : ∀ i, m i * W 0 ≤ m i * W i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      exact le_rfl
    · exact mul_le_mul_of_nonpos_left (hi i) (hneg i hi0)
  have h4 := hasSum_le h3 h2 h1
  have hneg' : ∀ r, (multiplierResponse m (w r) * shifted G κ (w r)).re < 0 := fun r =>
    hM (w r) (hw r)
  have h5 : 0 < ∑ r, lam r * -(multiplierResponse m (w r) * shifted G κ (w r)).re := by
    obtain ⟨r₀, hr₀⟩ := hne
    refine Finset.sum_pos' (fun r _ => mul_nonneg (hlam r) (neg_nonneg.2 (hneg' r).le))
      ⟨r₀, Finset.mem_univ _, ?_⟩
    exact mul_pos (lt_of_le_of_ne (hlam r₀) (Ne.symm hr₀)) (neg_pos.2 (hneg' r₀))
  have h6 : ∑ r, lam r * -(multiplierResponse m (w r) * shifted G κ (w r)).re =
      -∑ r, lam r * (multiplierResponse m (w r) * shifted G κ (w r)).re := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h7 := mul_nonneg hsum h0
  linarith

end ZamesFalbDiscrete
