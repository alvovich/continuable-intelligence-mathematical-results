import Mathlib

/-!
# Cosines and sines of period one

Orthogonality on the unit interval, trigonometric polynomials and their coefficients.
-/

set_option autoImplicit false

open Finset MeasureTheory

namespace ChowlaDoubling

/-- The cosine of frequency `a`. -/
noncomputable def cs (a : ℤ) (x : ℝ) : ℝ := Real.cos (2 * Real.pi * a * x)

/-- The sine of frequency `a`. -/
noncomputable def sn (a : ℤ) (x : ℝ) : ℝ := Real.sin (2 * Real.pi * a * x)

@[fun_prop]
theorem continuous_cs (a : ℤ) : Continuous (cs a) := by
  unfold cs
  fun_prop

@[fun_prop]
theorem continuous_sn (a : ℤ) : Continuous (sn a) := by
  unfold sn
  fun_prop

theorem cs_sub (a : ℤ) (x y : ℝ) : cs a (x - y) = cs a x * cs a y + sn a x * sn a y := by
  unfold cs sn
  rw [mul_sub, Real.cos_sub]

theorem sn_sub (a : ℤ) (x y : ℝ) : sn a (x - y) = sn a x * cs a y - cs a x * sn a y := by
  unfold cs sn
  rw [mul_sub, Real.sin_sub]

theorem cs_zero_right (a : ℤ) : cs a 0 = 1 := by
  simp [cs]

theorem sn_zero_right (a : ℤ) : sn a 0 = 0 := by
  simp [sn]

theorem cs_neg_right (a : ℤ) (x : ℝ) : cs a (-x) = cs a x := by
  unfold cs
  rw [mul_neg, Real.cos_neg]

theorem cs_neg_left (a : ℤ) (x : ℝ) : cs (-a) x = cs a x := by
  unfold cs
  rw [← Real.cos_neg]
  congr 1
  push_cast
  ring

theorem cs_add_one (a : ℤ) (x : ℝ) : cs a (x + 1) = cs a x := by
  unfold cs
  have : 2 * Real.pi * a * (x + 1) = 2 * Real.pi * a * x + a * (2 * Real.pi) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

theorem abs_cs_le (a : ℤ) (x : ℝ) : |cs a x| ≤ 1 := Real.abs_cos_le_one _

theorem cs_mul_cs (a b : ℤ) (x : ℝ) : cs a x * cs b x = (cs (a - b) x + cs (a + b) x) / 2 := by
  unfold cs
  have h1 : 2 * Real.pi * ((a - b : ℤ) : ℝ) * x =
      2 * Real.pi * a * x - 2 * Real.pi * b * x := by
    push_cast
    ring
  have h2 : 2 * Real.pi * ((a + b : ℤ) : ℝ) * x =
      2 * Real.pi * a * x + 2 * Real.pi * b * x := by
    push_cast
    ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

theorem sn_mul_sn (a b : ℤ) (x : ℝ) : sn a x * sn b x = (cs (a - b) x - cs (a + b) x) / 2 := by
  unfold cs sn
  have h1 : 2 * Real.pi * ((a - b : ℤ) : ℝ) * x =
      2 * Real.pi * a * x - 2 * Real.pi * b * x := by
    push_cast
    ring
  have h2 : 2 * Real.pi * ((a + b : ℤ) : ℝ) * x =
      2 * Real.pi * a * x + 2 * Real.pi * b * x := by
    push_cast
    ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

theorem sn_mul_cs (a b : ℤ) (x : ℝ) : sn a x * cs b x = (sn (a - b) x + sn (a + b) x) / 2 := by
  unfold cs sn
  have h1 : 2 * Real.pi * ((a - b : ℤ) : ℝ) * x =
      2 * Real.pi * a * x - 2 * Real.pi * b * x := by
    push_cast
    ring
  have h2 : 2 * Real.pi * ((a + b : ℤ) : ℝ) * x =
      2 * Real.pi * a * x + 2 * Real.pi * b * x := by
    push_cast
    ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

theorem integral_cs (k : ℤ) : ∫ x in (0 : ℝ)..1, cs k x = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [cs]
  · have hne : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have := Real.pi_ne_zero
      positivity
    unfold cs
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hne, integral_cos]
    have h1 : Real.sin (2 * Real.pi * k * 1) = 0 := by
      have : 2 * Real.pi * k * 1 = ((2 * k : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [this, Real.sin_int_mul_pi]
    rw [h1]
    simp

theorem integral_sn (k : ℤ) : ∫ x in (0 : ℝ)..1, sn k x = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [sn]
  · have hne : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have := Real.pi_ne_zero
      positivity
    unfold sn
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t) hne, integral_sin]
    have h1 : Real.cos (2 * Real.pi * k * 1) = 1 := by
      have : 2 * Real.pi * k * 1 = (k : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_int_mul_two_pi]
    rw [h1]
    simp

/-- A continuous function is integrable on the unit interval. -/
theorem int01 {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable _ _

theorem integral_cs_cs {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, cs a x * cs b x = if a = b then 1 / 2 else 0 := by
  simp_rw [cs_mul_cs]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (int01 (by fun_prop))
    (int01 (by fun_prop)), integral_cs, integral_cs, if_neg (by omega : ¬ a + b = 0)]
  by_cases h : a = b
  · rw [if_pos (by omega), if_pos h]
    norm_num
  · rw [if_neg (by omega), if_neg h]
    norm_num

theorem integral_sn_sn {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, sn a x * sn b x = if a = b then 1 / 2 else 0 := by
  simp_rw [sn_mul_sn]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (int01 (by fun_prop))
    (int01 (by fun_prop)), integral_cs, integral_cs, if_neg (by omega : ¬ a + b = 0)]
  by_cases h : a = b
  · rw [if_pos (by omega), if_pos h]
    norm_num
  · rw [if_neg (by omega), if_neg h]
    norm_num

theorem integral_sn_cs (a b : ℤ) : ∫ x in (0 : ℝ)..1, sn a x * cs b x = 0 := by
  simp_rw [sn_mul_cs]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (int01 (by fun_prop))
    (int01 (by fun_prop)), integral_sn, integral_sn]
  norm_num

/-- A trigonometric polynomial with frequencies in `A`. -/
noncomputable def tp (A : Finset ℤ) (p q : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ a ∈ A, (p a * cs a x + q a * sn a x)

@[fun_prop]
theorem continuous_tp (A : Finset ℤ) (p q : ℤ → ℝ) : Continuous (tp A p q) := by
  unfold tp
  fun_prop

/-- The cosine coefficient. -/
noncomputable def cf (u : ℝ → ℝ) (a : ℤ) : ℝ := ∫ x in (0 : ℝ)..1, u x * cs a x

/-- The sine coefficient. -/
noncomputable def sf (u : ℝ → ℝ) (a : ℤ) : ℝ := ∫ x in (0 : ℝ)..1, u x * sn a x

/-- The inner product with a trigonometric polynomial. -/
theorem integral_mul_tp {u : ℝ → ℝ} (hu : Continuous u) (A : Finset ℤ) (p q : ℤ → ℝ) :
    ∫ x in (0 : ℝ)..1, u x * tp A p q x = ∑ a ∈ A, (p a * cf u a + q a * sf u a) := by
  unfold tp cf sf
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun a _ => int01 (by fun_prop)]
  refine sum_congr rfl fun a _ => ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop))]
  congr 1
  ext x
  ring

/-- The cosine coefficients of a trigonometric polynomial. -/
theorem cf_tp {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) (p q : ℤ → ℝ) {b : ℤ} (hb : b ∈ A) :
    cf (tp A p q) b = p b / 2 := by
  have h := integral_mul_tp (continuous_cs b) A p q
  have e : cf (tp A p q) b = ∫ x in (0 : ℝ)..1, cs b x * tp A p q x := by
    unfold cf
    congr 1
    ext x
    ring
  rw [e, h, sum_eq_single b]
  · have h1 : cf (cs b) b = 1 / 2 := by
      unfold cf
      rw [integral_cs_cs (hA b hb) (hA b hb), if_pos rfl]
    have h2 : sf (cs b) b = 0 :=
      (intervalIntegral.integral_congr fun x _ => mul_comm _ _).trans (integral_sn_cs b b)
    rw [h1, h2]
    ring
  · intro a ha hab
    have h1 : cf (cs b) a = 0 := by
      unfold cf
      rw [integral_cs_cs (hA b hb) (hA a ha), if_neg (Ne.symm hab)]
    have h2 : sf (cs b) a = 0 :=
      (intervalIntegral.integral_congr fun x _ => mul_comm _ _).trans (integral_sn_cs a b)
    rw [h1, h2]
    ring
  · exact fun h => absurd hb h

/-- The sine coefficients of a trigonometric polynomial. -/
theorem sf_tp {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) (p q : ℤ → ℝ) {b : ℤ} (hb : b ∈ A) :
    sf (tp A p q) b = q b / 2 := by
  have h := integral_mul_tp (continuous_sn b) A p q
  have e : sf (tp A p q) b = ∫ x in (0 : ℝ)..1, sn b x * tp A p q x := by
    unfold sf
    congr 1
    ext x
    ring
  rw [e, h, sum_eq_single b]
  · have h1 : sf (sn b) b = 1 / 2 := by
      unfold sf
      rw [integral_sn_sn (hA b hb) (hA b hb), if_pos rfl]
    have h2 : cf (sn b) b = 0 := by
      unfold cf
      rw [integral_sn_cs]
    rw [h1, h2]
    ring
  · intro a ha hab
    have h1 : sf (sn b) a = 0 := by
      unfold sf
      rw [integral_sn_sn (hA b hb) (hA a ha), if_neg (Ne.symm hab)]
    have h2 : cf (sn b) a = 0 := by
      unfold cf
      rw [integral_sn_cs]
    rw [h1, h2]
    ring
  · exact fun h => absurd hb h

/-- A trigonometric polynomial without constant term has mean zero. -/
theorem integral_tp {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) (p q : ℤ → ℝ) :
    ∫ x in (0 : ℝ)..1, tp A p q x = 0 := by
  unfold tp
  rw [intervalIntegral.integral_finsetSum fun a _ => int01 (by fun_prop)]
  refine sum_eq_zero fun a ha => ?_
  rw [intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cs,
    integral_sn, if_neg (hA a ha).ne']
  ring

/-- The projection onto the trigonometric polynomials with frequencies in `A`. -/
noncomputable def proj (A : Finset ℤ) (u : ℝ → ℝ) : ℝ → ℝ :=
  tp A (fun a => 2 * cf u a) (fun a => 2 * sf u a)

@[fun_prop]
theorem continuous_proj (A : Finset ℤ) (u : ℝ → ℝ) : Continuous (proj A u) :=
  continuous_tp A _ _

theorem proj_tp {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) (p q : ℤ → ℝ) :
    proj A (tp A p q) = tp A p q := by
  ext x
  change ∑ a ∈ A, (2 * cf (tp A p q) a * cs a x + 2 * sf (tp A p q) a * sn a x) =
    ∑ a ∈ A, (p a * cs a x + q a * sn a x)
  refine sum_congr rfl fun a ha => ?_
  have h1 := cf_tp hA p q ha
  have h2 := sf_tp hA p q ha
  rw [h1, h2]
  ring

/-- The projection is orthogonal. -/
theorem integral_proj_sq {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) {u : ℝ → ℝ} (hu : Continuous u) :
    ∫ x in (0 : ℝ)..1, proj A u x * proj A u x = ∫ x in (0 : ℝ)..1, u x * proj A u x := by
  have h1 := integral_mul_tp (continuous_proj A u) A (fun a => 2 * cf u a) (fun a => 2 * sf u a)
  have h2 := integral_mul_tp hu A (fun a => 2 * cf u a) (fun a => 2 * sf u a)
  change ∫ x in (0 : ℝ)..1, proj A u x * tp A _ _ x = ∫ x in (0 : ℝ)..1, u x * tp A _ _ x
  rw [h1, h2]
  refine sum_congr rfl fun a ha => ?_
  have e1 : cf (proj A u) a = cf u a := by
    unfold proj
    rw [cf_tp hA _ _ ha]
    ring
  have e2 : sf (proj A u) a = sf u a := by
    unfold proj
    rw [sf_tp hA _ _ ha]
    ring
  rw [e1, e2]

/-- The distance to the projection. -/
theorem integral_sub_proj_sq {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) {u : ℝ → ℝ}
    (hu : Continuous u) : ∫ x in (0 : ℝ)..1, (u x - proj A u x) ^ 2 =
      (∫ x in (0 : ℝ)..1, u x * u x) - ∫ x in (0 : ℝ)..1, u x * proj A u x := by
  have h := integral_proj_sq hA hu
  have e : ∀ x, (u x - proj A u x) ^ 2 =
      u x * u x - 2 * (u x * proj A u x) + proj A u x * proj A u x := fun x => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_sub (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_const_mul, h]
  ring

/-- The even trigonometric polynomial with the weights `φ`. -/
noncomputable def ev (A : Finset ℤ) (φ : ℤ → ℝ) (x : ℝ) : ℝ := ∑ a ∈ A, 2 * φ a * cs a x

@[fun_prop]
theorem continuous_ev (A : Finset ℤ) (φ : ℤ → ℝ) : Continuous (ev A φ) := by
  unfold ev
  fun_prop

theorem ev_eq_tp (A : Finset ℤ) (φ : ℤ → ℝ) : ev A φ = tp A (fun a => 2 * φ a) 0 := by
  ext x
  simp [ev, tp]

theorem ev_neg (A : Finset ℤ) (φ : ℤ → ℝ) (x : ℝ) : ev A φ (-x) = ev A φ x := by
  simp [ev, cs_neg_right]

theorem ev_add_one (A : Finset ℤ) (φ : ℤ → ℝ) (x : ℝ) : ev A φ (x + 1) = ev A φ x := by
  simp [ev, cs_add_one]

theorem ev_zero (A : Finset ℤ) (φ : ℤ → ℝ) : ev A φ 0 = ∑ a ∈ A, 2 * φ a := by
  simp [ev, cs_zero_right]

/-- A translate of an even trigonometric polynomial. -/
theorem ev_sub (A : Finset ℤ) (φ : ℤ → ℝ) (x y : ℝ) :
    ev A φ (x - y) = tp A (fun a => 2 * φ a * cs a y) (fun a => 2 * φ a * sn a y) x := by
  unfold ev tp
  refine sum_congr rfl fun a _ => ?_
  rw [cs_sub]
  ring

/-- Convolution with an even trigonometric polynomial. -/
theorem integral_ev_sub_mul {u : ℝ → ℝ} (hu : Continuous u) (A : Finset ℤ) (φ : ℤ → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, u y * ev A φ (x - y) =
      ∑ a ∈ A, 2 * φ a * (cs a x * cf u a + sn a x * sf u a) := by
  have e : ∀ y, ev A φ (x - y) = ev A φ (y - x) := fun y => by
    rw [← ev_neg A φ (x - y), neg_sub]
  simp_rw [e, ev_sub]
  rw [integral_mul_tp hu]
  exact sum_congr rfl fun a _ => by ring

/-- The projection is the convolution with the sum of the characters. -/
theorem proj_eq_conv {u : ℝ → ℝ} (hu : Continuous u) (A : Finset ℤ) (x : ℝ) :
    proj A u x = ∫ y in (0 : ℝ)..1, u y * ev A 1 (x - y) := by
  rw [integral_ev_sub_mul hu]
  unfold proj tp
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.one_apply]
  ring

end ChowlaDoubling
