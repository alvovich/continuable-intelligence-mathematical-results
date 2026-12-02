import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted least-squares selector

The proof compares finite increases of one weight. Compactness is only used on
joint residual sublevels, so the argument also applies at a zero weight.
-/

namespace SharpSDPRegularizer

open Set

section Residuals

variable {X : Type*}

/-- The residual cost at a pair of nonnegative weights. -/
def weighted (a b : X → ℝ) (c d : ℝ) (x : X) : ℝ := c * a x + d * b x

/-- The minimum of the residual cost, expressed as an infimum for all weights. -/
noncomputable def minimum (a b : X → ℝ) (c d : ℝ) : ℝ :=
  ⨅ x : X, weighted a b c d x

/-- The objective after minimizing over the block inequality's scalar coordinate. -/
noncomputable def objective (a b : X → ℝ) (R S c d : ℝ) : ℝ :=
  c * R + d * S - minimum a b c d

/-- A representative attains the infimum of the weighted residual. -/
def Minimizer (a b : X → ℝ) (c d : ℝ) (x : X) : Prop :=
  ∀ z, weighted a b c d x ≤ weighted a b c d z

theorem minimum_eq_of_minimizer {a b : X → ℝ} {c d : ℝ} {x : X}
    (hx : Minimizer a b c d x) : minimum a b c d = weighted a b c d x := by
  exact IsLeast.csInf_eq ⟨mem_range_self _, by rintro _ ⟨z, rfl⟩; exact hx z⟩

theorem swap_minimum (a b : X → ℝ) (c d : ℝ) : minimum a b c d = minimum b a d c := by
  unfold minimum
  congr 1
  funext x
  exact add_comm _ _

theorem swap_objective (a b : X → ℝ) (R S c d : ℝ) :
    objective a b R S c d = objective b a S R d c := by
  simp only [objective, swap_minimum a b c d, add_comm (c * R) (d * S)]

/-- Increasing one weight at an optimum forces some old minimizer to satisfy that residual
bound, provided the other weight is positive. -/
theorem residual_at_optimum [TopologicalSpace X] {a b : X → ℝ} {R S c d : ℝ}
    (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (compact : ∀ u v : ℝ, IsCompact {x : X | a x ≤ u ∧ b x ≤ v})
    (hc : 0 ≤ c) (hd : 0 < d) (hR : 0 ≤ R)
    (attains : ∀ s > 0, ∃ x, Minimizer a b (c + s) d x)
    (optimal : ∀ s > 0, objective a b R S c d ≤ objective a b R S (c + s) d) :
    ∃ x, Minimizer a b c d x ∧ a x ≤ R := by
  let m := minimum a b c d
  have base_lower (x : X) : m ≤ weighted a b c d x := by
    apply ciInf_le
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact add_nonneg (mul_nonneg hc (ha0 z)) (mul_nonneg hd.le (hb0 z))
  have bound (s : ℝ) (hs : 0 < s) {x : X} (hx : Minimizer a b (c + s) d x) :
      a x ≤ R ∧ weighted a b c d x ≤ m + s * R := by
    have ho := optimal s hs
    rw [objective, objective, minimum_eq_of_minimizer hx] at ho
    dsimp only [weighted] at ho
    have h := base_lower x
    unfold weighted at h ⊢
    constructor
    · by_contra! hxa
      have hprod := mul_pos hs (sub_pos.mpr hxa)
      dsimp [m] at *
      nlinarith
    · dsimp [m] at *
      nlinarith [mul_nonneg hs.le (ha0 x)]
  let K := {x : X | a x ≤ R ∧ b x ≤ (m + R) / d}
  have in_K (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) {x : X}
      (hx : Minimizer a b (c + s) d x) : x ∈ K := by
    obtain ⟨hax, hcost⟩ := bound s hs hx
    refine ⟨hax, (le_div_iff₀ hd).2 ?_⟩
    dsimp [weighted] at hcost
    nlinarith [mul_nonneg hc (ha0 x), mul_nonneg (sub_nonneg.mpr hs₁) hR]
  have hK : K.Nonempty := by
    obtain ⟨x, hx⟩ := attains 1 zero_lt_one
    exact ⟨x, in_K 1 zero_lt_one le_rfl hx⟩
  have hcont : Continuous (weighted a b c d) :=
    (continuous_const.mul ha).add (continuous_const.mul hb)
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (compact R ((m + R) / d)).exists_isMinOn hK hcont.continuousOn
  have heq : weighted a b c d x₀ = m := by
    by_contra hne
    have hgap := lt_of_le_of_ne (base_lower x₀) (Ne.symm hne)
    let s := min 1 ((weighted a b c d x₀ - m) / (R + 1))
    have hden : 0 < R + 1 := by linarith
    have hs : 0 < s := lt_min zero_lt_one (div_pos (sub_pos.mpr hgap) hden)
    obtain ⟨x, hx⟩ := attains s hs
    have hxK := in_K s hs (min_le_left _ _) hx
    have hmin' : weighted a b c d x₀ ≤ weighted a b c d x := hmin hxK
    have hcost := (bound s hs hx).2
    have hsmall : s * (R + 1) ≤ weighted a b c d x₀ - m :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith
  exact ⟨x₀, fun z => heq ▸ base_lower z, hx₀.1⟩

end Residuals

section LeastSquares

variable {H E F Z : Type*}
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The squared residual of a continuous linear observation at a prescribed datum. -/
def residual (L : H →L[ℝ] E) (y : E) (x : H) : ℝ := ‖L x - y‖ ^ 2

omit [FiniteDimensional ℝ H] in
theorem continuous_residual (L : H →L[ℝ] E) (y : E) : Continuous (residual L y) := by
  unfold residual
  fun_prop

omit [FiniteDimensional ℝ H] in
theorem residual_nonneg (L : H →L[ℝ] E) (y : E) (x : H) : 0 ≤ residual L y x :=
  sq_nonneg _

/-- The residual pair has compact sublevels when the two linear maps have trivial common kernel. -/
theorem compact_residual_pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (P : H →L[ℝ] E) (L : H →L[ℝ] F) (p : E) (y : F)
    (hinj : Function.Injective (P.prod L)) (R S : ℝ) :
    IsCompact {x : H | residual P p x ≤ R ∧ residual L y x ≤ S} := by
  obtain ⟨K, _, hK⟩ := (P.prod L).injective_iff_antilipschitz.mp hinj
  have hclosed := hK.isClosedEmbedding (P.prod L).uniformContinuous
  have hcompact := hclosed.isCompact_preimage
    ((isCompact_closedBall p (Real.sqrt R)).prod (isCompact_closedBall y (Real.sqrt S)))
  apply hcompact.of_isClosed_subset
  · exact (isClosed_le (continuous_residual P p) continuous_const).inter
      (isClosed_le (continuous_residual L y) continuous_const)
  · intro x hx
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_eq_norm]
      exact (Real.le_sqrt (norm_nonneg _) (le_trans (sq_nonneg _) hx.1)).2 hx.1
    · rw [dist_eq_norm]
      exact (Real.le_sqrt (norm_nonneg _) (le_trans (sq_nonneg _) hx.2)).2 hx.2

/-- A weighted least-squares minimum exists even when one or both weights vanish. -/
theorem leastSquares_attains (P : H →L[ℝ] E) (L : H →L[ℝ] F) (p : E) (y : F)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ x, Minimizer (residual P p) (residual L y) c d x := by
  let L₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
  let W := L₂.comp ((Real.sqrt c • P).prod (Real.sqrt d • L))
  let v := WithLp.toLp 2 (Real.sqrt c • p, Real.sqrt d • y)
  let U := LinearMap.range W.toLinearMap
  obtain ⟨x, hx⟩ := U.starProjection_apply_mem v
  have hcost (z : H) : ‖W z - v‖ ^ 2 =
      weighted (residual P p) (residual L y) c d z := by
    have he : W z - v = WithLp.toLp 2
        (Real.sqrt c • (P z - p), Real.sqrt d • (L z - y)) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
      simp [W, L₂, v, smul_sub]
    rw [he, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hd, weighted, residual]
  refine ⟨x, fun z => ?_⟩
  rw [← hcost x, ← hcost z]
  have hx' : W x = U.starProjection v := hx
  rw [hx', norm_sub_rev (U.starProjection v) v, norm_sub_rev (W z) v]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [U.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨W z, ⟨z, rfl⟩⟩ : U)

end LeastSquares

end SharpSDPRegularizer
