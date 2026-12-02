import PositiveRealizationOrder.NonnegativeRank
import PositiveRealizationOrder.Hankel

/-! # Exact nonnegative rank of scalar Hankel blocks -/

open Matrix
open scoped BigOperators NNReal

namespace PositiveRealizationOrder

/-- Lift a real matrix whose entries are already known nonnegative. -/
def asNonnegativeMatrix {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (hH : EntryNonneg H) :
    Matrix (Fin m) (Fin n) ℝ≥0 := fun i j => ⟨H i j, hH i j⟩

theorem hasNonnegFactor_iff_factorizes {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (hH : EntryNonneg H) (k : ℕ) :
    HasNonnegFactor H k ↔ NonnegativeRank.Factorizes (asNonnegativeMatrix H hH) k := by
  constructor
  · rintro ⟨L, R, hL, hR, h⟩
    let left : Fin k → Fin m → ℝ≥0 := fun p i => ⟨L i p, hL i p⟩
    let right : Fin k → Fin n → ℝ≥0 := fun p j => ⟨R p j, hR p j⟩
    refine ⟨left, right, fun i j => ?_⟩
    apply Subtype.ext
    change H i j = ↑(∑ p : Fin k, left p i * right p j : ℝ≥0)
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mul]
    exact (congrFun (congrFun h i) j).symm
  · rintro ⟨u, v, h⟩
    refine ⟨fun i p => u p i, fun p j => v p j, fun i p => (u p i).property,
      fun p j => (v p j).property, ?_⟩
    ext i j
    have he := congrArg (fun w : ℝ≥0 => (w : ℝ)) (h i j)
    change (∑ p, (u p i : ℝ) * (v p j : ℝ)) = H i j
    change H i j = _ at he
    simpa only [NNReal.coe_sum, NNReal.coe_mul] using he.symm

theorem entryNonneg_of_factor {m n k : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hf : HasNonnegFactor H k) : EntryNonneg H := by
  obtain ⟨L, R, hL, hR, h⟩ := hf
  exact h ▸ fun i j => dotProduct_nonneg_of_nonneg (hL i) (fun p => hR p j)

theorem hankel_nonnegative_rank_le_order {n m l : ℕ} {h : ℕ → ℝ}
    (hp : HasPositiveOrder h n) :
    NonnegativeRank.rank (asNonnegativeMatrix (hankel h m l)
      (entryNonneg_of_factor (hankel_nonneg_factor hp))) ≤ n :=
  NonnegativeRank.rank_le_of_factorizes
    ((hasNonnegFactor_iff_factorizes _ _ _).mp (hankel_nonneg_factor hp))

theorem cosine_nonnegative_rank_le_three {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (m n : ℕ) :
    NonnegativeRank.rank (asNonnegativeMatrix (hankel (cosine r) m n)
      (entryNonneg_of_factor (cosine_hankel_width_three hr hr₁ m n))) ≤ 3 :=
  NonnegativeRank.rank_le_of_factorizes
    ((hasNonnegFactor_iff_factorizes _ _ _).mp (cosine_hankel_width_three hr hr₁ m n))

theorem cosine_leading_nonnegative_rank {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    NonnegativeRank.rank (asNonnegativeMatrix (hankel (cosine r) 3 3)
      (entryNonneg_of_factor (cosine_hankel_width_three hr.le hr₁ 3 3))) = 3 := by
  refine le_antisymm (cosine_nonnegative_rank_le_three hr.le hr₁ 3 3) ?_
  have h := NonnegativeRank.real_rank_le
    (asNonnegativeMatrix (hankel (cosine r) 3 3)
      (entryNonneg_of_factor (cosine_hankel_width_three hr.le hr₁ 3 3)))
  change (hankel (cosine r) 3 3).rank ≤ _ at h
  rwa [Matrix.rank_of_det_ne_zero (cosine_hankel_nonsingular hr), Fintype.card_fin] at h

theorem sine_robust_nonnegative_rank_four {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hgap : (1 - a) * (1 + a / r ^ 2) < 1 / 9) :
    NonnegativeRank.rank (asNonnegativeMatrix (hankel (sine r a) 4 4)
      (entryNonneg_of_factor (hankel_nonneg_factor
        (sine_positive_order_four hr hr₁ ha.le ha₁)))) = 4 := by
  let H := hankel (sine r a) 4 4
  obtain ⟨hfour, hsmall⟩ := sine_robust_hankel_exact_four hr hr₁ ha ha₁ hgap
  let hn : EntryNonneg H := entryNonneg_of_factor hfour
  let M := asNonnegativeMatrix H hn
  change NonnegativeRank.rank M = 4
  refine le_antisymm (NonnegativeRank.rank_le_of_factorizes ((hasNonnegFactor_iff_factorizes _ hn
    _).mp hfour)) (le_of_not_gt fun hlt => ?_)
  exact hsmall (NonnegativeRank.rank M) hlt
    ((hasNonnegFactor_iff_factorizes _ hn _).mpr (NonnegativeRank.rank_attained M))

/-- The stricter amplitude bound guarantees strict positivity at every index. -/
theorem sine_moments_strictly_positive {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 ≤ a) (ha₁ : a < 1) (j : ℕ) : 0 < sine r a j := by
  obtain ⟨h₀, h₁, h₂, _, _⟩ := sine_initial (a := a) hr.ne'
  obtain _ | _ | _ | j := j
  · rw [h₀]
    norm_num
  · rw [h₁]
    positivity
  · rw [h₂]
    norm_num
  have hp : ‖phase r (j + 3)‖ ≤ r ^ 3 := by
    rw [phase, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le,
      Complex.norm_I, one_mul, add_comm j 3, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr₁)
  have him := (Complex.abs_im_le_norm (phase r (j + 3))).trans hp
  have hbound : -(r ^ 3) ≤ (phase r (j + 3)).im := (abs_le.mp him).1
  have hscale := mul_le_mul_of_nonneg_left hbound (show 0 ≤ a / r ^ 3 by positivity)
  have heq : (a / r ^ 3) * -(r ^ 3) = -a := by field_simp
  rw [heq] at hscale
  change 0 < 1 + 0 * (phase r (j + 3)).re + (a / r ^ 3) * (phase r (j + 3)).im
  linarith

theorem sine_strictly_positive_order_four {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ a, 0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
      MinimalPositiveOrder (sine r a) 4 ∧ ∀ j, 0 < sine r a j := by
  obtain ⟨a, ha, ha₁, hg, ho⟩ := sine_strict_gap_amplitude hr hr₁
  exact ⟨a, ha, ha₁, hg, ho, sine_moments_strictly_positive hr hr₁ ha.le ha₁⟩

/-- The displayed amplitude gives positive moments and both exact order-four
certificates for every allowed radius. -/
theorem sine_exact_amplitude {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    let a := 1 - 1 / (18 * (1 + 1 / r ^ 2))
    0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
      MinimalPositiveOrder (sine r a) 4 ∧ (∀ j, 0 < sine r a j) ∧
      ∃ h : EntryNonneg (hankel (sine r a) 4 4),
        NonnegativeRank.rank (asNonnegativeMatrix (hankel (sine r a) 4 4) h) = 4 := by
  let a := 1 - 1 / (18 * (1 + 1 / r ^ 2))
  change 0 < a ∧ a < 1 ∧ (1 - a) * (1 + a / r ^ 2) < 1 / 9 ∧
    MinimalPositiveOrder (sine r a) 4 ∧ (∀ j, 0 < sine r a j) ∧
    ∃ h : EntryNonneg (hankel (sine r a) 4 4),
      NonnegativeRank.rank (asNonnegativeMatrix (hankel (sine r a) 4 4) h) = 4
  obtain ⟨ha, ha₁, hgap, horder⟩ := sine_exact_gap_amplitude hr hr₁
  refine ⟨ha, ha₁, hgap, horder,
    sine_moments_strictly_positive hr hr₁ ha.le ha₁, ?_⟩
  refine ⟨entryNonneg_of_factor (hankel_nonneg_factor
    (sine_positive_order_four hr hr₁ ha.le ha₁.le)), ?_⟩
  exact sine_robust_nonnegative_rank_four hr hr₁ ha ha₁.le hgap

end PositiveRealizationOrder
