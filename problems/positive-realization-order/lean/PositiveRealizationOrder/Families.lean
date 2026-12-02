import PositiveRealizationOrder.Construction

/-! # Exact positive orders at the quarter-turn poles -/

open Matrix
open scoped BigOperators

namespace PositiveRealizationOrder

noncomputable def cosine (r : ℝ) : ℕ → ℝ := signal r 1 (1 / 4) 0

noncomputable def sine (r a : ℝ) : ℕ → ℝ := signal r 1 0 (a / r ^ 3)

theorem cosine_moments_nonneg {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∀ i : Fin 4, 0 ≤ cosine r i.val := by
  obtain ⟨h0,h1,h2,h3,_⟩ := signal_initial r 1 (1 / 4) 0
  have hsq : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  intro i
  fin_cases i
  · rw [show cosine r 0 = _ from h0]
    norm_num
  · rw [show cosine r 1 = _ from h1]
    norm_num
  · rw [show cosine r 2 = _ from h2]
    linarith
  · rw [show cosine r 3 = _ from h3]
    norm_num

theorem cosine_hankel_nonsingular {r : ℝ} (hr : 0 < r) :
    (hankel (cosine r) 3 3).det ≠ 0 :=
  hankel_signal_nonsingular hr zero_lt_one (by norm_num)

theorem cosine_minimal_order {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    MinimalPositiveOrder (cosine r) (if r ^ 2 ≤ 1 / 3 then 3 else 4) := by
  have hd := cosine_hankel_nonsingular hr
  by_cases hrs : r ^ 2 ≤ 1 / 3
  · rw [if_pos hrs]
    refine ⟨cosine_positive_order_three hr.le hrs, fun n hn hp => ?_⟩
    obtain ⟨A,b,c,_,_,_,hm⟩ := hp
    exact (not_le_of_gt hn) (order_at_least_three hm hd)
  · rw [if_neg hrs]
    refine ⟨positive_order_four hr.le hr₁ (signal_rec3 r 1 (1 / 4) 0)
      (cosine_moments_nonneg hr.le hr₁), fun n hn hp => ?_⟩
    obtain ⟨A,b,c,hA,hb,hc,hm⟩ := hp
    have h3 := order_at_least_three hm hd
    have heq : n = 3 := by omega
    subst n
    exact hrs (radius_sq_le_third (signal_rec3 r 1 (1 / 4) 0) hd ⟨A,b,c,hA,hb,hc,hm⟩)

theorem sine_initial {r a : ℝ} (hr : r ≠ 0) :
    sine r a 0 = 1 ∧ sine r a 1 = 1 + a / r ^ 2 ∧ sine r a 2 = 1 ∧
    sine r a 3 = 1 - a ∧ sine r a 4 = 1 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := signal_initial r 1 0 (a / r ^ 3)
  unfold sine
  rw [h0,h1,h2,h3,h4]
  refine ⟨by ring, ?_, by ring, ?_, by ring⟩
  · field_simp
  · field_simp

theorem sine_hankel_nonsingular {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (hankel (sine r a) 3 3).det ≠ 0 :=
  hankel_signal_nonsingular hr zero_lt_one (by positivity)

theorem sine_positive_order_four {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) : HasPositiveOrder (sine r a) 4 := by
  obtain ⟨h0,h1,h2,h3,_⟩ := sine_initial (a := a) hr.ne'
  apply positive_order_four (h := sine r a) hr.le hr₁ (signal_rec3 r 1 0 (a / r ^ 3))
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

theorem sine_boundary_order_three_iff {r a : ℝ} (hr : 0 < r) (hrs : r ^ 2 = 1 / 3)
    (ha : 0 < a) : HasPositiveOrder (sine r a) 3 ↔ a ≤ 2 / 9 := by
  obtain ⟨h0,h1,h2,_,_⟩ := sine_initial (a := a) hr.ne'
  have h1' : sine r a 1 = 1 + 3 * a := by rw [h1, hrs]; ring
  rw [boundary_order_three_iff (h := sine r a) hrs (signal_rec3 r 1 0 (a / r ^ 3))
    (sine_hankel_nonsingular hr ha)]
  constructor
  · intro h
    have h₂ := h (2 : Fin 3)
    norm_num [boundaryMoments, cons_val_two, h0, h1', h2] at h₂
    linarith
  · intro ham i
    fin_cases i <;> norm_num [boundaryMoments, cons_val_two, h0, h1', h2] <;> linarith

theorem sine_boundary_minimal_order {r a : ℝ} (hr : 0 < r) (hrs : r ^ 2 = 1 / 3)
    (ha : 0 < a) (ha₁ : a ≤ 1) :
    MinimalPositiveOrder (sine r a) (if a ≤ 2 / 9 then 3 else 4) := by
  have hd := sine_hankel_nonsingular hr ha
  have hiff := sine_boundary_order_three_iff hr hrs ha
  by_cases ham : a ≤ 2 / 9
  · rw [if_pos ham]
    refine ⟨hiff.mpr ham, fun n hn hp => ?_⟩
    obtain ⟨A,b,c,_,_,_,hm⟩ := hp
    exact (not_le_of_gt hn) (order_at_least_three hm hd)
  · rw [if_neg ham]
    have hr₁ : r ≤ 1 := by nlinarith
    refine ⟨sine_positive_order_four hr hr₁ ha.le ha₁, fun n hn hp => ?_⟩
    obtain ⟨A,b,c,hA,hb,hc,hm⟩ := hp
    have h3 := order_at_least_three hm hd
    have heq : n = 3 := by omega
    subst n
    exact ham (hiff.mp ⟨A,b,c,hA,hb,hc,hm⟩)

end PositiveRealizationOrder
