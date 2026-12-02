import PositiveRealizationOrder.Hankel

/-! # Comparison with positive companion realizations -/

open Matrix
open scoped BigOperators

namespace PositiveRealizationOrder

def PositiveRecurrence (h : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i : Fin n, 0 ≤ h i.val) ∧ ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧
    ∀ j, h (j + n) = ∑ i, a i * h (j + i.val)

def MinimalMarkovOrder (h : ℕ → ℝ) (n : ℕ) : Prop :=
  PositiveRecurrence h n ∧ ∀ m < n, ¬PositiveRecurrence h m

theorem positive_recurrence_four {r : ℝ} {h : ℕ → ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hh : Rec3 r h) (hm : ∀ i : Fin 4, 0 ≤ h i.val) :
    PositiveRecurrence h 4 := by
  have hrsq : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  refine ⟨hm, ![r ^ 4, r ^ 2 * (1 - r ^ 2), 0, 1 - r ^ 2], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact pow_nonneg hr 4
    · exact mul_nonneg (sq_nonneg r) hrsq
    · norm_num
    · exact hrsq
  · intro j
    rw [rec4_of_rec3 hh j]
    simp [Fin.sum_univ_four, cons_val_two, cons_val_three]
    ring

theorem not_positive_recurrence_below_four {r : ℝ} {h : ℕ → ℝ} (hr : 0 < r)
    (hh : Rec3 r h) (hd : (hankel h 3 3).det ≠ 0) :
    ∀ n < 4, ¬ PositiveRecurrence h n := by
  intro n hn ⟨_, a, ha, hrn⟩
  have hrow : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ hankel h 3 3 *ᵥ x = 0 := by
    obtain rfl | rfl | rfl | h3 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · intro heq
        have h0 := congrFun heq (0 : Fin 3)
        norm_num at h0
      · ext i
        have hp := hrn i.val
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hankel, cons_val_two] using hp
    · refine ⟨![-a 0, 1, 0], ?_, ?_⟩
      · intro heq
        have h0 := congrFun heq (1 : Fin 3)
        norm_num at h0
      · ext i
        have hp := hrn i.val
        simp at hp
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hankel, cons_val_two]
        linear_combination hp
    · refine ⟨![-a 0, -a 1, 1], ?_, ?_⟩
      · intro heq
        have h0 := congrFun heq (2 : Fin 3)
        norm_num [cons_val_two] at h0
      · ext i
        have hp := hrn i.val
        simp [Fin.sum_univ_two] at hp
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hankel, cons_val_two]
        linear_combination hp
    · subst n
      have hp (j : ℕ) : h (j + 3) =
          a 2 * h (j + 2) - (-a 1) * h (j + 1) + a 0 * h j := by
        rw [hrn j]
        simp [Fin.sum_univ_three]
        ring
      obtain ⟨_,h₁,_⟩ := rec3_coefficients hh hd hp
      exfalso
      nlinarith [ha 1, sq_pos_of_pos hr]
  obtain ⟨x,hx,hx0⟩ := hrow
  have hunit : IsUnit (hankel h 3 3) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd
  exact hx (Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (show hankel h 3 3 *ᵥ x = hankel h 3 3 *ᵥ 0 by simpa using hx0))

theorem cosine_markov_order_four {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    MinimalMarkovOrder (cosine r) 4 := by
  have hc : Rec3 r (cosine r) := signal_rec3 r 1 (1 / 4) 0
  exact ⟨positive_recurrence_four hr.le hr₁ hc (cosine_moments_nonneg hr.le hr₁),
    not_positive_recurrence_below_four hr hc (cosine_hankel_nonsingular hr)⟩

theorem sine_markov_order_four {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) : MinimalMarkovOrder (sine r a) 4 := by
  have hc : Rec3 r (sine r a) := signal_rec3 r 1 0 (a / r ^ 3)
  have hm : ∀ i : Fin 4, 0 ≤ sine r a i.val := by
    obtain ⟨h0,h1,h2,h3,_⟩ := sine_initial (a := a) hr.ne'
    intro i
    fin_cases i
    · rw [show sine r a 0 = _ from h0]
      norm_num
    · rw [show sine r a 1 = _ from h1]
      positivity
    · rw [show sine r a 2 = _ from h2]
      norm_num
    · rw [show sine r a 3 = _ from h3]
      linarith
  exact ⟨positive_recurrence_four hr.le hr₁ hc hm,
    not_positive_recurrence_below_four hr hc (sine_hankel_nonsingular hr ha)⟩

end PositiveRealizationOrder
