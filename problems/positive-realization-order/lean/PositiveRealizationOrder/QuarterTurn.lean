import PositiveRealizationOrder.LiteralCompanion
import PositiveRealizationOrder.RankBridges
import PositiveRealizationOrder.Reciprocal

/-! # Positive realization order at quarter-turn poles -/

namespace PositiveRealizationOrder

/-- The reduced-denominator boundary criterion, both families' orders and Hankel ranks,
and the displayed strictly positive amplitude. -/
theorem quarter_turn_positive_realization :
    (∀ (r : ℝ) (h : ℕ → ℝ), r ^ 2 = 1 / 3 → HasReducedQuarterTurnLaurentDenominator r h →
      (HasPositiveOrder h 3 ↔ ∀ i, 0 ≤ boundaryMoments h i)) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      MinimalPositiveOrder (cosine r) (if r ^ 2 ≤ 1 / 3 then 3 else 4) ∧
      (PositiveCompanion (cosine r) 4 ∧ ∀ m < 4, ¬ PositiveCompanion (cosine r) m) ∧
      (∀ m n, ∃ hp : EntryNonneg (hankel (cosine r) m n),
        NonnegativeRank.rank (asNonnegativeMatrix (hankel (cosine r) m n) hp) ≤ 3) ∧
      (∃ hp : EntryNonneg (hankel (cosine r) 3 3),
        NonnegativeRank.rank (asNonnegativeMatrix (hankel (cosine r) 3 3) hp) = 3)) ∧
    (∀ r a : ℝ, 0 < r → r ≤ 1 → 0 < a → a ≤ 1 →
      (r ^ 2 = 1 / 3 → MinimalPositiveOrder (sine r a) (if a ≤ 2 / 9 then 3 else 4)) ∧
      (PositiveCompanion (sine r a) 4 ∧ ∀ m < 4, ¬ PositiveCompanion (sine r a) m) ∧
      ((1 - a) * (1 + a / r ^ 2) < 1 / 9 →
        MinimalPositiveOrder (sine r a) 4 ∧
        ∃ hp : EntryNonneg (hankel (sine r a) 4 4),
          NonnegativeRank.rank (asNonnegativeMatrix (hankel (sine r a) 4 4) hp) = 4)) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      let a := 1 - 1 / (18 * (1 + 1 / r ^ 2))
      0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
        MinimalPositiveOrder (sine r a) 4 ∧ (∀ j, 0 < sine r a j) ∧
        ∃ hp : EntryNonneg (hankel (sine r a) 4 4),
          NonnegativeRank.rank (asNonnegativeMatrix (hankel (sine r a) 4 4) hp) = 4) := by
  refine ⟨fun _ _ hr hd => boundary_order_three_iff_of_laurent_denominator hr hd, ?_, ?_, ?_⟩
  · intro r hr hr₁
    refine ⟨cosine_minimal_order hr hr₁, cosine_companion_order_four hr hr₁, ?_, ?_⟩
    · intro m n
      exact ⟨entryNonneg_of_factor (cosine_hankel_width_three hr.le hr₁ m n),
        cosine_nonnegative_rank_le_three hr.le hr₁ m n⟩
    · exact ⟨entryNonneg_of_factor (cosine_hankel_width_three hr.le hr₁ 3 3),
        cosine_leading_nonnegative_rank hr hr₁⟩
  · intro r a hr hr₁ ha ha₁
    refine ⟨fun h => sine_boundary_minimal_order hr h ha ha₁,
      sine_companion_order_four hr hr₁ ha ha₁, ?_⟩
    intro hg
    exact ⟨sine_robust_minimal_order_four hr hr₁ ha ha₁ hg,
      entryNonneg_of_factor (hankel_nonneg_factor (sine_positive_order_four hr hr₁ ha.le ha₁)),
      sine_robust_nonnegative_rank_four hr hr₁ ha ha₁ hg⟩
  · intro r hr hr₁
    exact sine_exact_amplitude hr hr₁

end PositiveRealizationOrder
