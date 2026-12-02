import SharpSDPRegularizer.Selector

/-!
# Local approximation bound

The comparison is with every enclosing ball of the feasible target image.
-/

namespace SharpSDPRegularizer

open Set

variable {H E F Z : Type*}
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The local worst-case error at a candidate target. -/
noncomputable def localError (Q : H →L[ℝ] Z) (K : Set H) (z : Z) : ℝ :=
  sSup ((fun x => ‖Q x - z‖) '' K)

/-- The minimax radius of the target image. -/
noncomputable def minimaxRadius (Q : H →L[ℝ] Z) (K : Set H) : ℝ :=
  ⨅ z : Z, localError Q K z

omit [FiniteDimensional ℝ H] in
private theorem errors_bddAbove (Q : H →L[ℝ] Z) {K : Set H} (hK : IsCompact K) (z : Z) :
    BddAbove ((fun x => ‖Q x - z‖) '' K) := by
  apply IsCompact.bddAbove
  exact hK.image (by fun_prop)

/-- At any attained optimum of the original SDP, every weighted minimizer has local
error at most twice the minimax radius. -/
theorem factor_two (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z) (y : F)
    (hinj : Function.Injective (P.prod L)) {R S c d t : ℝ}
    (hF : (Fiber P L y R S).Nonempty) (hD : Dominates P L Q c d) (hB : Block P L y c d t)
    (hopt : ∀ c' d' t', Dominates P L Q c' d' → Block P L y c' d' t' →
      blockObjective y R S c d t ≤ blockObjective y R S c' d' t')
    {x : H} (hx : Minimizer (residual P 0) (residual L y) c d x) :
    localError Q (Fiber P L y R S) (Q x) ≤ 2 * minimaxRadius Q (Fiber P L y R S) := by
  let K := Fiber P L y R S
  have hK : IsCompact K := compact_residual_pair P L 0 y hinj R S
  obtain ⟨w, hw, hwQ⟩ := feasible_target P L Q y hinj hD hF
    (reduced_optimal P L Q y hD hB hopt) hx
  have hball (z : Z) (v : H) (hv : v ∈ K) : ‖Q v - z‖ ≤ localError Q K z :=
    le_csSup (errors_bddAbove Q hK z) ⟨v, hv, rfl⟩
  have hbound (z : Z) : localError Q K (Q x) ≤ 2 * localError Q K z := by
    apply csSup_le (hF.image _)
    rintro _ ⟨v, hv, rfl⟩
    rw [← hwQ]
    have h := dist_triangle (Q v) z (Q w)
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev z (Q w)] at h
    linarith [hball z v hv, hball z w hw]
  have hr : localError Q K (Q x) / 2 ≤ minimaxRadius Q K := by
    apply le_ciInf
    intro z
    linarith [hbound z]
  linarith

end SharpSDPRegularizer
