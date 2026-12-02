import WignerDilation.OperatorProofs.DeterministicLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

private theorem signNormMax_pos_of_nonzero {d n : ℕ}
    {X : Fin d → Matrix (Fin n) (Fin n) ℂ} (hX : X ≠ 0) : 0 < signNormMax X := by
  by_contra! hn
  have hz (ε : Signs (Fin d)) : signedSum X ε = 0 := by
    have h : ‖signedSum X ε‖ ≤ signNormMax X :=
      Finset.le_sup' (f := fun e ↦ ‖signedSum X e‖) (Finset.mem_univ ε)
    exact norm_eq_zero.mp (le_antisymm (h.trans hn) (norm_nonneg _))
  apply hX
  funext i
  have h : ∑ ε : Signs (Fin d), sign ε i • signedSum X ε =
      (Fintype.card (Signs (Fin d)) : ℝ) • X i := BinarySigns.sum_sign_combination X i
  have hz' : (Fintype.card (Signs (Fin d)) : ℝ) • X i = 0 := by simpa [hz] using h.symm
  have hc : (Fintype.card (Signs (Fin d)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Signs (Fin d))).ne'
  exact (smul_eq_zero.mp hz').resolve_left hc

/-- The norm inputs to the dilation endpoints only need eventual one-sided upper estimates. -/
theorem matrix_dilation_constant_limit_bounds_of_upper_estimates {d : ℕ} (hd : 0 < d)
    (X : (N : ℕ) → Fin d → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ N i, (X N i).IsHermitian)
    (ha : Tendsto (fun N ↦ squareTraceSum (X N)) atTop (𝓝 (d : ℝ)))
    (hM : ∀ b > 2 * Real.sqrt d, ∀ᶠ N in atTop, signNormMax (X N) < b)
    (hU : ∀ u > (1 + Real.sqrt d) / 2, ∀ᶠ N in atTop,
      Real.sqrt ‖∑ i, X N i * X N i‖ / 2 < u) :
    let c := fun N ↦ matrixDilationConstant (fun i ↦ (2 : ℝ)⁻¹ • X N i)
    Real.sqrt d / 4 ≤ Filter.liminf c atTop ∧
      Filter.liminf c atTop ≤ Filter.limsup c atTop ∧
      Filter.limsup c atTop ≤ (1 + Real.sqrt d) / 2 := by
  let c := fun N ↦ matrixDilationConstant (fun i ↦ (2 : ℝ)⁻¹ • X N i)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := Real.sqrt_pos.mpr hd'
  have hXn : ∀ᶠ N in atTop, X N ≠ 0 := by
    filter_upwards [(tendsto_order.1 ha).1 0 hd'] with N hpos
    intro hz
    simp [hz, squareTraceSum, normalizedTrace] at hpos
  have hLower : ∀ r < Real.sqrt d / 4, ∀ᶠ N in atTop, r ≤ c N := by
    intro r hr
    have hrs : max r 0 < Real.sqrt d / 4 := max_lt hr (by positivity)
    obtain ⟨p, hpr, hp⟩ := exists_between hrs
    have hp₀ : 0 < p := (le_max_right r 0).trans_lt hpr
    have hb₀ : 2 * Real.sqrt d < (d : ℝ) / (2 * p) := by
      apply (lt_div_iff₀ (by positivity : 0 < 2 * p)).mpr
      nlinarith [Real.sq_sqrt hd'.le, mul_lt_mul_of_pos_left hp hs]
    obtain ⟨b, hb, hbd⟩ := exists_between hb₀
    have hdeviation : 2 * p * b < (d : ℝ) := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * p)).mp hbd
      linarith only [this]
    filter_upwards [hXn, hM b hb, (tendsto_order.1 ha).1 _ hdeviation] with N hN hNb hNa
    apply ((le_max_left r 0).trans hpr.le).trans
    apply le_trans _ (matrix_dilation_constant_bounds (hX N) hN).1
    change p ≤ squareTraceSum (X N) / (2 * signNormMax (X N))
    have hpos := signNormMax_pos_of_nonzero hN
    apply (le_div_iff₀ (by positivity : 0 < 2 * signNormMax (X N))).mpr
    nlinarith [mul_lt_mul_of_pos_left hNb hp₀]
  have hUpper : ∀ u > (1 + Real.sqrt d) / 2, ∀ᶠ N in atTop, c N ≤ u := by
    intro u hu
    filter_upwards [hXn, hU u hu] with N hN hNu
    exact (matrix_dilation_constant_bounds (hX N) hN).2.trans hNu.le
  have hboundedBelow : ∀ᶠ N in atTop, 0 ≤ c N := hLower 0 (by positivity)
  have hboundedAbove : ∀ᶠ N in atTop, c N ≤ (1 + Real.sqrt d) / 2 + 1 :=
    hUpper _ (lt_add_one _)
  refine ⟨le_of_forall_lt fun r hr ↦ ?_,
    Filter.liminf_le_limsup (isBoundedUnder_of_eventually_le hboundedAbove)
      (isBoundedUnder_of_eventually_ge hboundedBelow),
    le_of_forall_gt fun r hr ↦ ?_⟩
  · obtain ⟨p, hrp, hp⟩ := exists_between hr
    exact hrp.trans_le (Filter.le_liminf_of_le
      (isCoboundedUnder_ge_of_eventually_le atTop hboundedAbove) (hLower p hp))
  · obtain ⟨p, hp, hpr⟩ := exists_between hr
    exact (Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le atTop hboundedBelow) (hUpper p hp)).trans_lt hpr

end WignerDilation.OperatorProofs
