import SharpSDPRegularizer.Bounds
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Attainment for strict data

The weight objective has closed sublevels and is coercive on the nonnegative
weight quadrant when a state satisfies both inequalities strictly.
-/

namespace SharpSDPRegularizer

open Set

variable {H E F Z : Type*}
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [FiniteDimensional ℝ H] in
private theorem dominance_closed (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z) :
    IsClosed {w : ℝ × ℝ | Dominates P L Q w.1 w.2} := by
  have he : {w : ℝ × ℝ | Dominates P L Q w.1 w.2} =
      (Ici 0 ×ˢ Ici 0) ∩ ⋂ h : H, {w : ℝ × ℝ |
        ‖Q h‖ ^ 2 ≤ w.1 * ‖P h‖ ^ 2 + w.2 * ‖L h‖ ^ 2} := by
    ext w
    simp only [Dominates, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Ici, mem_iInter]
    tauto
  rw [he]
  exact (isClosed_Ici.prod isClosed_Ici).inter (isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop))

/-- The common-kernel condition provides feasible weights for any target map. -/
theorem weights_exist (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z)
    (hinj : Function.Injective (P.prod L)) : ∃ c d, Dominates P L Q c d := by
  obtain ⟨K, _, hK⟩ := (P.prod L).injective_iff_antilipschitz.mp hinj
  refine ⟨(‖Q‖ * (K : ℝ)) ^ 2, (‖Q‖ * (K : ℝ)) ^ 2, sq_nonneg _, sq_nonneg _, ?_⟩
  intro x
  have hK' := (P.prod L).bound_of_antilipschitz hK x
  change ‖x‖ ≤ (K : ℝ) * max ‖P x‖ ‖L x‖ at hK'
  have hq := Q.le_opNorm x
  have hm : ‖Q x‖ ≤ (‖Q‖ * (K : ℝ)) * max ‖P x‖ ‖L x‖ := by
    calc
      _ ≤ ‖Q‖ * ‖x‖ := hq
      _ ≤ ‖Q‖ * ((K : ℝ) * max ‖P x‖ ‖L x‖) :=
        mul_le_mul_of_nonneg_left hK' (norm_nonneg Q)
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (norm_nonneg (Q x)) hm 2
  rcases le_total ‖P x‖ ‖L x‖ with h | h
  · rw [max_eq_right h, mul_pow] at hs
    linarith [mul_nonneg (sq_nonneg (‖Q‖ * (K : ℝ))) (sq_nonneg ‖P x‖)]
  · rw [max_eq_left h, mul_pow] at hs
    linarith [mul_nonneg (sq_nonneg (‖Q‖ * (K : ℝ))) (sq_nonneg ‖L x‖)]

/-- Strict feasibility implies attainment in the original SDP. -/
theorem sdp_attains_of_strict (P : H →L[ℝ] E) (L : H →L[ℝ] F) (Q : H →L[ℝ] Z) (y : F)
    (hinj : Function.Injective (P.prod L)) {R S : ℝ} {x₀ : H}
    (hR : residual P 0 x₀ < R) (hS : residual L y x₀ < S) :
    ∃ c d t, Dominates P L Q c d ∧ Block P L y c d t ∧
      ∀ c' d' t', Dominates P L Q c' d' → Block P L y c' d' t' →
        blockObjective y R S c d t ≤ blockObjective y R S c' d' t' := by
  let a := residual P 0
  let b := residual L y
  let J : ℝ × ℝ → ℝ := fun w => objective a b R S w.1 w.2
  let W := {w : ℝ × ℝ | Dominates P L Q w.1 w.2}
  have hW : IsClosed W := dominance_closed P L Q
  have sublevel_iff (w : ℝ × ℝ) (hw : w ∈ W) (k : ℝ) :
      J w ≤ k ↔ ∀ x, w.1 * (R - a x) + w.2 * (S - b x) ≤ k := by
    obtain ⟨v, hv⟩ := leastSquares_attains P L 0 y hw.1 hw.2.1
    unfold J objective
    rw [minimum_eq_of_minimizer hv]
    constructor
    · intro h x
      have hmin := hv x
      unfold weighted at hmin h
      linarith
    · intro h
      have hx := h v
      unfold weighted
      linarith
  have sublevel_closed (k : ℝ) : IsClosed (W ∩ J ⁻¹' Iic k) := by
    have hset : W ∩ J ⁻¹' Iic k = W ∩ ⋂ x : H, {w : ℝ × ℝ |
        w.1 * (R - a x) + w.2 * (S - b x) ≤ k} := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
      exact and_congr_right fun hw => sublevel_iff w hw k
    rw [hset]
    exact hW.inter (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  obtain ⟨c₀, d₀, hw₀⟩ := weights_exist P L Q hinj
  let j₀ := J (c₀, d₀)
  let T := W ∩ J ⁻¹' Iic j₀
  have hT : T.Nonempty := ⟨(c₀, d₀), hw₀, show J (c₀, d₀) ≤ j₀ from le_rfl⟩
  have hTc : IsCompact T := by
    have hbox := (isCompact_Icc (a := (0 : ℝ)) (b := j₀ / (R - a x₀))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := j₀ / (S - b x₀)))
    apply hbox.of_isClosed_subset (sublevel_closed j₀)
    intro w hw
    have h := (sublevel_iff w hw.1 j₀).mp hw.2 x₀
    exact ⟨⟨hw.1.1, (le_div_iff₀ (sub_pos.mpr hR)).2
      (le_trans (le_add_of_nonneg_right (mul_nonneg hw.1.2.1 (sub_nonneg.mpr hS.le))) h)⟩,
      ⟨hw.1.2.1, (le_div_iff₀ (sub_pos.mpr hS)).2
        (le_trans (le_add_of_nonneg_left (mul_nonneg hw.1.1 (sub_nonneg.mpr hR.le))) h)⟩⟩
  have hsemi : LowerSemicontinuousOn J T := by
    rw [← lowerSemicontinuous_restrict_iff]
    apply lowerSemicontinuous_iff_isClosed_preimage.2
    intro k
    have hset : (T.domRestrict J) ⁻¹' Iic k = Subtype.val ⁻¹' (W ∩ J ⁻¹' Iic k) := by
      ext w
      exact ⟨fun h => ⟨w.2.1, h⟩, And.right⟩
    rw [hset]
    exact (sublevel_closed k).preimage continuous_subtype_val
  obtain ⟨w, hwT, hwmin⟩ := hsemi.exists_isMinOn hT hTc
  have hw : w ∈ W := hwT.1
  obtain ⟨v, hv⟩ := leastSquares_attains P L 0 y hw.1 hw.2.1
  let t := w.2 * ‖y‖ ^ 2 - minimum a b w.1 w.2
  have ht : Block P L y w.1 w.2 t := (block_iff P L y hw.1 hw.2.1 hv).2 le_rfl
  refine ⟨w.1, w.2, t, hw, ht, ?_⟩
  intro c d t' hD hB
  have hJ : J w ≤ J (c, d) := by
    by_cases h : J (c, d) ≤ j₀
    · exact hwmin (show (c, d) ∈ T from ⟨hD, h⟩)
    · exact hwT.2.trans (le_of_not_ge h)
  obtain ⟨v', hv'⟩ := leastSquares_attains P L 0 y hD.1 hD.2.1
  have ht' := (block_iff P L y hD.1 hD.2.1 hv').1 hB
  dsimp [J, objective] at hJ
  dsimp [blockObjective, t]
  change d * ‖y‖ ^ 2 - minimum a b c d ≤ t' at ht'
  linarith

end SharpSDPRegularizer
