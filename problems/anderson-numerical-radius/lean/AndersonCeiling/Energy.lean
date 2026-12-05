import AndersonCeiling.RealForm

/-!
# The energy of a tail

For a sequence with `⟨y_{t+1}, A y_t⟩ = ‖y_{t+1}‖²` the adjoint defects
`2 y_{t+1} - A y_t - A† y_{t+2}` are square summable, with a bound by the first term alone.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The one-sequence case of the Fourier inequality. -/
theorem Contr.abs_le {A : V →L[ℝ] V} (hA : Contr A) (L : ℕ) (u : ℕ → V)
    (hu : ∀ t, L ≤ t → u t = 0) :
    |∑ t ∈ range L, ⟪u (t + 1), A (u t)⟫_ℝ| ≤ ∑ t ∈ range L, ‖u t‖ ^ 2 := by
  have h := hA L u (fun _ => 0) hu (fun _ _ => rfl)
  simp only [inner_zero_left, map_zero, inner_zero_right, add_zero, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h
  exact abs_le_of_sq_le_sq h (sum_nonneg fun _ _ => by positivity)

variable [CompleteSpace V]

/-- The adjoint defect of a sequence. -/
noncomputable def defect (A : V →L[ℝ] V) (y : ℕ → V) (t : ℕ) : V :=
  (2 : ℝ) • y (t + 1) - A (y t) - (ContinuousLinearMap.adjoint A) (y (t + 2))

theorem inner_defect (A : V →L[ℝ] V) (y : ℕ → V) (t : ℕ) (v : V) :
    ⟪defect A y t, v⟫_ℝ = 2 * ⟪y (t + 1), v⟫_ℝ - ⟪v, A (y t)⟫_ℝ - ⟪y (t + 2), A v⟫_ℝ := by
  rw [defect, inner_sub_left, inner_sub_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A (y t)) v]

/-- The energy bound: the adjoint defects of the whole tail are controlled by its first term. -/
theorem sum_defect_le {A : V →L[ℝ] V} (hA : Contr A) (y : ℕ → V)
    (hy : ∀ t, ⟪y (t + 1), A (y t)⟫_ℝ = ‖y (t + 1)‖ ^ 2) (L : ℕ) :
    ∑ t ∈ range L, ‖defect A y t‖ ^ 2 ≤ 8 * ‖y 0‖ ^ 2 := by
  set a : ℕ → V := defect A y with ha
  set S : ℝ := ∑ t ∈ range L, ‖a t‖ ^ 2 with hS
  set x : ℕ → V := fun t => if t < L + 2 then y t else 0 with hx
  set h : ℕ → V := fun t => match t with | 0 => 0 | t + 1 => if t < L then a t else 0 with hh
  have hx0 : ∀ t, L + 2 ≤ t → x t = 0 := fun t ht => by simp only [hx]; rw [if_neg (by omega)]
  have hh0 : ∀ t, L + 2 ≤ t → h t = 0 := by
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [hh]; rw [if_neg (by omega)]
  have hxy : ∀ t, t < L + 2 → x t = y t := fun t ht => by simp only [hx]; rw [if_pos ht]
  have hha : ∀ t, t < L → h (t + 1) = a t := fun t ht => by simp only [hh]; rw [if_pos ht]
  have hh00 : h 0 = 0 := rfl
  have hhL : h (L + 1) = 0 := by simp only [hh]; rw [if_neg (by omega)]
  -- sums against `h`
  have key : ∀ (f : ℕ → ℝ), f 0 = 0 → f (L + 1) = 0 →
      ∑ t ∈ range (L + 2), f t = ∑ t ∈ range L, f (t + 1) := by
    intro f h0 h1
    rw [sum_range_succ, sum_range_succ', h0, h1, add_zero, add_zero]
  have hxh : ∑ t ∈ range (L + 2), ⟪x t, h t⟫_ℝ = ∑ t ∈ range L, ⟪y (t + 1), a t⟫_ℝ := by
    rw [key _ (by rw [hh00, inner_zero_right]) (by rw [hhL, inner_zero_right])]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [hxy _ (by omega), hha _ this]
  have hBxh : ∑ t ∈ range (L + 2), ⟪x (t + 1), A (h t)⟫_ℝ =
      ∑ t ∈ range L, ⟪y (t + 2), A (a t)⟫_ℝ := by
    rw [key _ (by rw [hh00, map_zero, inner_zero_right])
      (by rw [hhL, map_zero, inner_zero_right])]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [hxy _ (by omega), hha _ this]
  have hBhx : ∑ t ∈ range (L + 2), ⟪h (t + 1), A (x t)⟫_ℝ =
      ∑ t ∈ range L, ⟪a t, A (y t)⟫_ℝ := by
    rw [sum_range_succ, sum_range_succ, hhL, hh0 (L + 1 + 1) le_rfl, inner_zero_left,
      inner_zero_left, add_zero, add_zero]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [hxy _ (by omega), hha _ this]
  have hhh : ∑ t ∈ range (L + 2), ‖h t‖ ^ 2 = S := by
    rw [key _ (by rw [hh00]; simp) (by rw [hhL]; simp)]
    refine sum_congr rfl fun t ht => ?_
    rw [hha _ (mem_range.1 ht)]
  -- the pairing of the gradient with `h`
  have hpair : 2 * ∑ t ∈ range (L + 2), ⟪x t, h t⟫_ℝ - ∑ t ∈ range (L + 2), ⟪x (t + 1), A (h t)⟫_ℝ -
      ∑ t ∈ range (L + 2), ⟪h (t + 1), A (x t)⟫_ℝ = S := by
    rw [hxh, hBxh, hBhx, hS, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have h1 := inner_defect A y t (a t)
    rw [← ha, real_inner_self_eq_norm_sq] at h1
    linarith
  -- the energy of `x`
  have hQx : ∑ t ∈ range (L + 2), ‖x t‖ ^ 2 - ∑ t ∈ range (L + 2), ⟪x (t + 1), A (x t)⟫_ℝ =
      ‖y 0‖ ^ 2 := by
    rw [sum_range_succ (fun t => ⟪x (t + 1), A (x t)⟫_ℝ), hx0 (L + 1 + 1) le_rfl, inner_zero_left,
      add_zero, sum_range_succ' (fun t => ‖x t‖ ^ 2), hxy 0 (by omega)]
    have : ∑ t ∈ range (L + 1), ⟪x (t + 1), A (x t)⟫_ℝ = ∑ t ∈ range (L + 1), ‖x (t + 1)‖ ^ 2 := by
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 ht
      rw [hxy _ (by omega), hxy _ (by omega), hy]
    rw [this]; ring
  -- the energy of `h`
  have hQh := (abs_le.1 (hA.abs_le (L + 2) h hh0)).1
  -- the test sequence
  set u : ℕ → V := fun t => x t - (1 / 4 : ℝ) • h t with hu
  have hu0 : ∀ t, L + 2 ≤ t → u t = 0 := fun t ht => by
    simp only [hu, hx0 t ht, hh0 t ht, smul_zero, sub_zero]
  have hQu := (abs_le.1 (hA.abs_le (L + 2) u hu0)).2
  have e1 : ∑ t ∈ range (L + 2), ‖u t‖ ^ 2 = ∑ t ∈ range (L + 2), ‖x t‖ ^ 2 -
      (1 / 2) * ∑ t ∈ range (L + 2), ⟪x t, h t⟫_ℝ + (1 / 16) * ∑ t ∈ range (L + 2), ‖h t‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [hu]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have e2 : ∑ t ∈ range (L + 2), ⟪u (t + 1), A (u t)⟫_ℝ =
      ∑ t ∈ range (L + 2), ⟪x (t + 1), A (x t)⟫_ℝ -
      (1 / 4) * ∑ t ∈ range (L + 2), ⟪x (t + 1), A (h t)⟫_ℝ -
      (1 / 4) * ∑ t ∈ range (L + 2), ⟪h (t + 1), A (x t)⟫_ℝ +
      (1 / 16) * ∑ t ∈ range (L + 2), ⟪h (t + 1), A (h t)⟫_ℝ := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [hu]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [e1, e2] at hQu
  rw [hhh] at hQu hQh
  linarith

end AndersonCeiling
