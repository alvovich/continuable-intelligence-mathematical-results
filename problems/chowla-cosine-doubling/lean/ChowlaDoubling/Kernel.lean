import ChowlaDoubling.Core

/-!
# Smoothing kernels from finite sets

The square of the modulus of an exponential sum, divided by the number of its terms.
-/

set_option autoImplicit false

open Finset MeasureTheory

namespace ChowlaDoubling

/-- The proportion of the elements of `X` whose translate by `a` is in `X`. -/
noncomputable def phi (X : Finset ℤ) (a : ℤ) : ℝ := (#{t ∈ X | t + a ∈ X} : ℝ) / #X

theorem phi_nonneg (X : Finset ℤ) (a : ℤ) : 0 ≤ phi X a := by
  unfold phi
  positivity

theorem phi_le_one (X : Finset ℤ) (a : ℤ) : phi X a ≤ 1 := by
  unfold phi
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast card_filter_le _ _

/-- The kernel of a finite set. -/
noncomputable def ker (X : Finset ℤ) (y : ℝ) : ℝ :=
  ((∑ s ∈ X, cs s y) ^ 2 + (∑ s ∈ X, sn s y) ^ 2) / #X

theorem continuous_ker (X : Finset ℤ) : Continuous (ker X) := by
  unfold ker
  fun_prop

theorem ker_nonneg (X : Finset ℤ) (y : ℝ) : 0 ≤ ker X y := by
  unfold ker
  positivity

theorem ker_le {X : Finset ℤ} (hX : X.Nonempty) (y : ℝ) : ker X y ≤ #X := by
  have h0 : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  unfold ker
  rw [div_le_iff₀ h0]
  have h1 := sq_sum_le_card_mul_sum_sq (s := X) (f := fun s => cs s y)
  have h2 := sq_sum_le_card_mul_sum_sq (s := X) (f := fun s => sn s y)
  have h3 : (∑ s ∈ X, cs s y ^ 2) + ∑ s ∈ X, sn s y ^ 2 = #X := by
    rw [← sum_add_distrib, sum_congr rfl fun s _ => ?_, sum_const, nsmul_eq_mul, mul_one]
    unfold cs sn
    rw [Real.cos_sq_add_sin_sq]
  calc _ ≤ (#X : ℝ) * ∑ s ∈ X, cs s y ^ 2 + #X * ∑ s ∈ X, sn s y ^ 2 := add_le_add h1 h2
    _ = _ := by rw [← mul_add, h3]

theorem ker_eq (X : Finset ℤ) (y : ℝ) :
    ker X y = (∑ s ∈ X, ∑ t ∈ X, cs (s - t) y) / #X := by
  unfold ker
  congr 1
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [cs_mul_cs, sn_mul_sn]
  ring

theorem integral_cs_mul_cs (k a : ℤ) :
    ∫ x in (0 : ℝ)..1, cs k x * cs a x =
      ((if k = a then 1 else 0) + if k = -a then 1 else 0) / 2 := by
  simp_rw [cs_mul_cs]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (int01 (by fun_prop))
    (int01 (by fun_prop)), integral_cs, integral_cs]
  have h1 : (k - a = 0) ↔ k = a := sub_eq_zero
  have h2 : (k + a = 0) ↔ k = -a := add_eq_zero_iff_eq_neg
  simp only [h1, h2]

/-- Integration of the kernel against a continuous function. -/
theorem integral_ker_mul {u : ℝ → ℝ} (hu : Continuous u) (X : Finset ℤ) :
    ∫ y in (0 : ℝ)..1, ker X y * u y =
      (∑ s ∈ X, ∑ t ∈ X, ∫ y in (0 : ℝ)..1, cs (s - t) y * u y) / #X := by
  have e : ∀ y, ker X y * u y = (∑ s ∈ X, ∑ t ∈ X, cs (s - t) y * u y) / #X := by
    intro y
    rw [ker_eq, div_mul_eq_mul_div, sum_mul]
    congr 1
    exact sum_congr rfl fun s _ => by rw [sum_mul]
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun s _ =>
    int01 (by fun_prop)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [intervalIntegral.integral_finsetSum fun t _ => int01 (by fun_prop)]

theorem integral_ker {X : Finset ℤ} (hX : X.Nonempty) : ∫ y in (0 : ℝ)..1, ker X y = 1 := by
  have h0 : (#X : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have h := integral_ker_mul (u := fun _ => 1) continuous_const X
  simp only [mul_one] at h
  rw [h, div_eq_one_iff_eq h0]
  have e : ∀ s ∈ X, ∑ t ∈ X, ∫ y in (0 : ℝ)..1, cs (s - t) y = 1 := by
    intro s hs
    have e1 : ∀ t ∈ X, ∫ y in (0 : ℝ)..1, cs (s - t) y = if s = t then 1 else 0 := by
      intro t _
      rw [integral_cs]
      simp only [sub_eq_zero]
    rw [sum_congr rfl e1, sum_ite_eq, if_pos hs]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, mul_one]

theorem cf_ker (X : Finset ℤ) (a : ℤ) : cf (ker X) a = phi X a := by
  unfold cf phi
  rw [integral_ker_mul (continuous_cs a)]
  congr 1
  simp_rw [integral_cs_mul_cs, ← sum_div, sum_add_distrib]
  have e1 : ∑ s ∈ X, ∑ t ∈ X, (if s - t = a then (1 : ℝ) else 0) = #{t ∈ X | t + a ∈ X} := by
    rw [sum_comm, card_filter]
    push_cast
    refine sum_congr rfl fun t _ => ?_
    have : ∀ s ∈ X, (if s - t = a then (1 : ℝ) else 0) = if t + a = s then 1 else 0 := by
      intro s _
      have : s - t = a ↔ t + a = s := by omega
      simp only [this]
    rw [sum_congr rfl this, sum_ite_eq]
  have e2 : ∑ s ∈ X, ∑ t ∈ X, (if s - t = -a then (1 : ℝ) else 0) = #{t ∈ X | t + a ∈ X} := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun t _ => ?_
    have : ∀ s ∈ X, (if t - s = -a then (1 : ℝ) else 0) = if t + a = s then 1 else 0 := by
      intro s _
      have : t - s = -a ↔ t + a = s := by omega
      simp only [this]
    rw [sum_congr rfl this, sum_ite_eq]
  rw [e1, e2]
  ring

theorem sf_ker (X : Finset ℤ) (a : ℤ) : sf (ker X) a = 0 := by
  unfold sf
  rw [integral_ker_mul (continuous_sn a)]
  have e : ∀ s ∈ X, ∑ t ∈ X, ∫ y in (0 : ℝ)..1, cs (s - t) y * sn a y = 0 := by
    intro s _
    refine sum_eq_zero fun t _ => ?_
    exact (intervalIntegral.integral_congr fun x _ => mul_comm _ _).trans (integral_sn_cs a _)
  rw [sum_congr rfl e]
  simp

/-- The kernel of a finite set is a smoothing kernel. -/
theorem smoothing_ker (A : Finset ℤ) {X : Finset ℤ} (hX : X.Nonempty) :
    Smoothing A (phi X) (ker X) #X where
  cont := continuous_ker X
  nonneg := ker_nonneg X
  le := ker_le hX
  mean := integral_ker hX
  cos := fun a _ => cf_ker X a
  sin := fun a _ => sf_ker X a

end ChowlaDoubling
