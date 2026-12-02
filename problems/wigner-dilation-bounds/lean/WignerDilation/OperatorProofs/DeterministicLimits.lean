import WignerDilation.OperatorProofs.ExactBounds

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter
open scoped Topology BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Normalized traces of a finite tuple's square sum. -/
noncomputable def squareTraceSum {d N : ℕ} (Y : Fin d → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i, normalizedTrace (Y i * Y i)

/-- The actual deterministic finite-matrix bounds transfer to the displayed infimum
dilation constants whenever the three scalar limits in the theorem hold. -/
theorem matrix_dilation_constant_limit_bounds {d : ℕ} (hd : 0 < d)
    (X : (N : ℕ) → Fin d → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ N i, (X N i).IsHermitian)
    (ha : Tendsto (fun N ↦ squareTraceSum (X N)) atTop (𝓝 (d : ℝ)))
    (hb : Tendsto (fun N ↦ signNormMax (X N)) atTop (𝓝 (2 * Real.sqrt d)))
    (hu : Tendsto (fun N ↦ Real.sqrt ‖∑ i, X N i * X N i‖ / 2)
      atTop (𝓝 ((1 + Real.sqrt d) / 2))) :
    let c := fun N ↦ matrixDilationConstant (fun i ↦ (2 : ℝ)⁻¹ • X N i)
    Real.sqrt d / 4 ≤ Filter.liminf c atTop ∧
      Filter.liminf c atTop ≤ Filter.limsup c atTop ∧
      Filter.limsup c atTop ≤ (1 + Real.sqrt d) / 2 := by
  let c := fun N ↦ matrixDilationConstant (fun i ↦ (2 : ℝ)⁻¹ • X N i)
  let a := fun N ↦ squareTraceSum (X N)
  let b := fun N ↦ signNormMax (X N)
  let u := fun N ↦ Real.sqrt ‖∑ i, X N i * X N i‖ / 2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : ∀ᶠ N in atTop, X N ≠ 0 := by
    filter_upwards [(tendsto_order.1 ha).1 0 hd'] with N hN
    intro h
    simp [h, squareTraceSum, normalizedTrace] at hN
  have hdet : ∀ᶠ N in atTop, a N / (2 * b N) ≤ c N ∧ c N ≤ u N := by
    filter_upwards [hs] with N hN
    exact matrix_dilation_constant_bounds (hX N) hN
  have h := limitTransfer hd' ha hb hu (hdet.mono fun _ hN ↦ hN.1) (hdet.mono fun _ hN ↦ hN.2)
  have hLower : ∀ᶠ N in atTop, 0 ≤ c N := (h.1 0 (by positivity)).mono fun _ hN ↦ hN.le
  have hUpper : ∀ᶠ N in atTop, c N ≤ (1 + Real.sqrt d) / 2 + 1 :=
    (h.2 _ (lt_add_one _)).mono fun _ hN ↦ hN.le
  refine ⟨le_of_forall_lt fun q hq ↦ ?_,
    Filter.liminf_le_limsup (isBoundedUnder_of_eventually_le hUpper)
      (isBoundedUnder_of_eventually_ge hLower),
    le_of_forall_gt fun q hq ↦ ?_⟩
  · obtain ⟨r, hqr, hr⟩ := exists_between hq
    exact hqr.trans_le (Filter.le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hUpper)
      ((h.1 r hr).mono fun _ hN ↦ hN.le))
  · obtain ⟨r, hr, hrq⟩ := exists_between hq
    exact (Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hLower)
      ((h.2 r hr).mono fun _ hN ↦ hN.le)).trans_lt hrq

end WignerDilation.OperatorProofs
