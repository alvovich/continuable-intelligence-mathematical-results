import ChebyshevRegularization.Statement

set_option autoImplicit false

/-!
# Existence and uniqueness of Chebyshev centers
-/

namespace ChebyshevRegularization

open Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A nonempty set has at most one Chebyshev center. -/
theorem IsChebyshevCenter.eq {K : Set H} (hK : K.Nonempty) {c₁ c₂ : H}
    (h₁ : IsChebyshevCenter K c₁) (h₂ : IsChebyshevCenter K c₂) : c₁ = c₂ := by
  obtain ⟨r₁, hb₁, hm₁⟩ := h₁
  obtain ⟨r₂, hb₂, hm₂⟩ := h₂
  have hr : r₁ = r₂ := le_antisymm (hm₁ c₂ r₂ hb₂) (hm₂ c₁ r₁ hb₁)
  subst hr
  obtain ⟨x₀, hx₀⟩ := hK
  have hr0 : 0 ≤ r₁ := dist_nonneg.trans (mem_closedBall.1 (hb₁ hx₀))
  by_contra hne
  have hd : 0 < ‖c₁ - c₂‖ ^ 2 := by
    have : c₁ - c₂ ≠ 0 := sub_ne_zero.2 hne
    positivity
  have key : ∀ x ∈ K, ‖x - (1 / 2 : ℝ) • (c₁ + c₂)‖ ^ 2 ≤ r₁ ^ 2 - ‖c₁ - c₂‖ ^ 2 / 4 := by
    intro x hx
    have h1 : ‖x - c₁‖ ≤ r₁ := by simpa [dist_eq_norm] using hb₁ hx
    have h2 : ‖x - c₂‖ ≤ r₁ := by simpa [dist_eq_norm] using hb₂ hx
    have hp := parallelogram_law_with_norm ℝ (x - c₁) (x - c₂)
    have e1 : x - c₁ + (x - c₂) = (2 : ℝ) • (x - (1 / 2 : ℝ) • (c₁ + c₂)) := by
      module
    have e2 : x - c₁ - (x - c₂) = -(c₁ - c₂) := by abel
    rw [e1, e2, norm_smul, norm_neg] at hp
    have h2' : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [h2'] at hp
    have s1 : ‖x - c₁‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have s2 : ‖x - c₂‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  have hnn : 0 ≤ r₁ ^ 2 - ‖c₁ - c₂‖ ^ 2 / 4 := (sq_nonneg _).trans (key x₀ hx₀)
  have hsub : K ⊆ closedBall ((1 / 2 : ℝ) • (c₁ + c₂)) (√(r₁ ^ 2 - ‖c₁ - c₂‖ ^ 2 / 4)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (key x hx)
  have hle := hm₁ _ _ hsub
  have hlt : √(r₁ ^ 2 - ‖c₁ - c₂‖ ^ 2 / 4) < r₁ := by
    rw [Real.sqrt_lt' (lt_of_le_of_ne hr0 ?_)]
    · linarith
    · rintro rfl
      nlinarith
  linarith

/-- A nonempty bounded set of a finite-dimensional space has a Chebyshev center. -/
theorem exists_isChebyshevCenter [FiniteDimensional ℝ H] {K : Set H} (hK : K.Nonempty)
    (hb : Bornology.IsBounded K) : ∃ c, IsChebyshevCenter K c := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r₀, hr₀⟩ := hb.subset_closedBall x₀
  set S : Set (H × ℝ) := (closedBall x₀ r₀ ×ˢ Set.Icc 0 r₀) ∩ {p | ∀ x ∈ K, dist x p.1 ≤ p.2}
    with hS
  have hclosed : IsClosed {p : H × ℝ | ∀ x ∈ K, dist x p.1 ≤ p.2} := by
    have : {p : H × ℝ | ∀ x ∈ K, dist x p.1 ≤ p.2} = ⋂ x ∈ K, {p : H × ℝ | dist x p.1 ≤ p.2} := by
      ext p; simp
    rw [this]
    exact isClosed_biInter fun x _ =>
      isClosed_le (continuous_const.dist continuous_fst) continuous_snd
  have hcomp : IsCompact S :=
    ((isCompact_closedBall x₀ r₀).prod isCompact_Icc).inter_right hclosed
  have h0 : 0 ≤ r₀ := dist_nonneg.trans (mem_closedBall.1 (hr₀ hx₀))
  have hne : S.Nonempty :=
    ⟨(x₀, r₀), ⟨mem_closedBall_self h0, h0, le_rfl⟩, fun x hx => mem_closedBall.1 (hr₀ hx)⟩
  obtain ⟨⟨c, r⟩, hcS, hmin⟩ := hcomp.exists_isMinOn hne continuous_snd.continuousOn
  refine ⟨c, r, fun x hx => mem_closedBall.2 (hcS.2 x hx), fun c' r' hsub => ?_⟩
  by_contra hlt
  push Not at hlt
  have hrr : r ≤ r₀ := hcS.1.2.2
  have hdist : dist x₀ c' ≤ r' := mem_closedBall.1 (hsub hx₀)
  have hmem : ((c', r') : H × ℝ) ∈ S := by
    refine ⟨⟨?_, ?_, ?_⟩, fun x hx => mem_closedBall.1 (hsub hx)⟩
    · rw [mem_closedBall, dist_comm]; linarith
    · exact dist_nonneg.trans hdist
    · change r' ≤ r₀
      linarith
  have := isMinOn_iff.1 hmin _ hmem
  exact absurd this (not_le.2 hlt)

omit [InnerProductSpace ℝ H] in
/-- If the two points `a, b` of `K` are the ends of a diameter of a ball containing `K`, then the
midpoint of `a` and `b` is a Chebyshev center of `K`. -/
theorem isChebyshevCenter_of_diameter {K : Set H} {a b m : H} {r : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hsub : K ⊆ closedBall m r) (hr : 2 * r ≤ ‖a - b‖) : IsChebyshevCenter K m := by
  refine ⟨r, hsub, fun c' r' h => ?_⟩
  have h1 := mem_closedBall.1 (h ha)
  have h2 := mem_closedBall'.1 (h hb)
  have h3 : ‖a - b‖ ≤ dist a c' + dist c' b := by
    rw [← dist_eq_norm]; exact dist_triangle _ _ _
  linarith

end ChebyshevRegularization
