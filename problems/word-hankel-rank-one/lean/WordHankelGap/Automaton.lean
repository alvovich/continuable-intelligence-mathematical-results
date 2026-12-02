import WordHankelGap.Singular

/-!
# The one-state error

The empty-word series is realized by a one-state automaton with unit initial and final
weights and zero transitions. Every bounded word Hankel operator of a one-state series has
rank at most one, so the exact one-state error of the example is the structured minimum
`√2`, which exceeds the second singular number `1`.
-/

namespace WordHankelGap

open private rankAtMostOne_iff from WordHankelGap.Basic

private instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- The series of a one-state real weighted automaton with initial weight `α`, final weight
`β` and transition weight `A σ` for the letter `σ`: `w ↦ α · ∏ A(wᵢ) · β`. -/
def oneStateSeries (α β : ℝ) (A : Bool → ℝ) (w : Word) : ℝ := α * (w.map A).prod * β

/-- Unit initial and final weights with zero transitions realize the empty-word series. -/
theorem oneStateSeries_vacuum : oneStateSeries 1 1 (fun _ => 0) = vacuumSeries := by
  funext w
  cases w <;> simp [oneStateSeries, vacuumSeries]

/-- A bounded word Hankel operator of a one-state series has rank at most one. -/
theorem oneState_rank {T : Operator} {α β : ℝ} {A : Bool → ℝ}
    (h : HasCoefficients T (oneStateSeries α β A)) : RankAtMostOne T := by
  apply (rankAtMostOne_iff T).mpr
  refine ⟨T (basis []), fun x => ?_⟩
  have hcol (v : Word) : T (basis v) = (v.map A).prod • T (basis []) := by
    ext u
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [h u v, h u []]
    simp only [oneStateSeries, List.map_append, List.prod_append, List.append_nil]
    ring
  have hsum := (lp.hasSum_single (p := 2) (by norm_num) x).mapL T
  have hmem : T x ∈ Submodule.span ℝ {T (basis [])} := by
    rw [← hsum.tsum_eq]
    apply tsum_mem (Submodule.closed_of_finiteDimensional _)
    intro v
    have hs : lp.single 2 v (x v) = x v • basis v := by
      ext u
      simp [basis, lp.single_apply, Pi.single_apply]
    rw [hs, map_smul, hcol v]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc⟩

/-- The exact one-state error of the example in the full word Hankel norm is `√2`, attained
by the empty-word series. -/
theorem oneState_optimum :
    IsLeast {r : ℝ | ∃ T : Operator, ∃ α β : ℝ, ∃ A : Bool → ℝ,
      HasCoefficients T (oneStateSeries α β A) ∧ ‖hankel - T‖ = r} (Real.sqrt 2) := by
  refine ⟨⟨vacuum, 1, 1, fun _ => 0, oneStateSeries_vacuum ▸ vacuum_coefficients,
    vacuum_error⟩, ?_⟩
  rintro r ⟨T, α, β, A, hT, rfl⟩
  exact structured_lower hT (oneState_rank hT)

/-- The exact one-state error `√2` exceeds the second singular number `1`. -/
theorem oneState_error_gt_second_singular :
    IsLeast {r : ℝ | ∃ T : Operator, ∃ α β : ℝ, ∃ A : Bool → ℝ,
      HasCoefficients T (oneStateSeries α β A) ∧ ‖hankel - T‖ = r} (Real.sqrt 2) ∧
      singularNumber 1 < Real.sqrt 2 :=
  ⟨oneState_optimum, by simpa [singularNumber] using gap_strict⟩

end WordHankelGap
