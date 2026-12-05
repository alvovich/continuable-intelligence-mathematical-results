import ChowlaDoubling.Trig

/-!
# The main inequality

`ev A 1` is the sum of the characters with frequencies in `A ∪ -A`, `ev A φ` is its smoothing by a
kernel `κ` with Fourier coefficients `φ`.
-/

set_option autoImplicit false

open Finset MeasureTheory

namespace ChowlaDoubling

/-- The integral of a function of period one over a translated and reflected period. -/
theorem integral_comp_sub_left_one {h : ℝ → ℝ} (hp : ∀ y, h (y + 1) = h y) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, h (x - y) = ∫ y in (0 : ℝ)..1, h y := by
  rw [intervalIntegral.integral_comp_sub_left]
  have hper : Function.Periodic h 1 := hp
  have e := hper.intervalIntegral_add_eq (x - 1) 0
  rw [sub_add_cancel, zero_add] at e
  rw [sub_zero]
  exact e

/-- The integral of a function of period one over a translated period. -/
theorem integral_comp_sub_right_one {h : ℝ → ℝ} (hp : ∀ y, h (y + 1) = h y) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, h (y - x) = ∫ y in (0 : ℝ)..1, h y := by
  rw [intervalIntegral.integral_comp_sub_right]
  have hper : Function.Periodic h 1 := hp
  have e := hper.intervalIntegral_add_eq (0 - x) 0
  rw [zero_add] at e
  have e1 : (0 : ℝ) - x + 1 = 1 - x := by ring
  rw [e1] at e
  exact e

theorem integral_mono01 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_mono_on zero_le_one (int01 hf) (int01 hg) fun x _ => h x

theorem integral_nonneg01 {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x in (0 : ℝ)..1, f x :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ => h x

/-- Jensen's inequality for the square. -/
theorem sq_integral_le {κ w : ℝ → ℝ} (hκ : Continuous κ) (hw : Continuous w) (h0 : ∀ x, 0 ≤ κ x)
    (h1 : ∫ x in (0 : ℝ)..1, κ x = 1) :
    (∫ x in (0 : ℝ)..1, κ x * w x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, κ x * w x ^ 2 := by
  set t := ∫ x in (0 : ℝ)..1, κ x * w x with ht
  have h : 0 ≤ ∫ x in (0 : ℝ)..1, κ x * (w x - t) ^ 2 :=
    integral_nonneg01 fun x => mul_nonneg (h0 x) (sq_nonneg _)
  have e : ∀ x, κ x * (w x - t) ^ 2 = κ x * w x ^ 2 - 2 * t * (κ x * w x) + t ^ 2 * κ x :=
    fun x => by ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_sub (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, ← ht] at h
  nlinarith

section lattice

variable {A : Finset ℤ} {m : ℝ}

theorem integral_ev (hA : ∀ a ∈ A, 0 < a) (φ : ℤ → ℝ) : ∫ x in (0 : ℝ)..1, ev A φ x = 0 := by
  rw [ev_eq_tp]
  exact integral_tp hA _ _

/-- The bound for the negative part is not negative. -/
theorem nonneg_of_floor (hA : ∀ a ∈ A, 0 < a) (hF : ∀ x, -m ≤ ev A 1 x) : 0 ≤ m := by
  have h := integral_mono01 (f := fun _ => -m) continuous_const (continuous_ev A 1) hF
  rw [integral_ev hA] at h
  simpa using h

/-- A function bounded below by `-m` with mean zero has mean absolute value at most `2 m`. -/
theorem integral_abs_le {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∫ x in (0 : ℝ)..1, h x = 0)
    (hm : 0 ≤ m) (hl : ∀ x, -m ≤ h x) : ∫ x in (0 : ℝ)..1, |h x| ≤ 2 * m := by
  have e := integral_mono01 (f := fun x => |h x|) (g := fun x => h x + 2 * m) (by fun_prop)
    (by fun_prop) fun x => by
      rw [abs_le]
      constructor <;> linarith [hl x]
  rw [intervalIntegral.integral_add (int01 hh) (int01 continuous_const), h0] at e
  simpa using e

/-- The absolute value of a trigonometric polynomial is close to its projection. -/
theorem lattice (hA : ∀ a ∈ A, 0 < a) (hF : ∀ x, -m ≤ ev A 1 x) (p q : ℤ → ℝ) :
    ∫ x in (0 : ℝ)..1, (|tp A p q x| - proj A (fun y => |tp A p q y|) x) ^ 2 ≤
      m * (∫ x in (0 : ℝ)..1, |tp A p q x|) ^ 2 := by
  set g := tp A p q with hg
  set u : ℝ → ℝ := fun y => |g y| with hu
  set I := ∫ x in (0 : ℝ)..1, u x with hI
  have hgc : Continuous g := continuous_tp A p q
  have huc : Continuous u := hgc.abs
  have hpt : ∀ x, u x ≤ proj A u x + m * I := by
    intro x
    have hk : Continuous fun y => ev A 1 (x - y) := (continuous_ev A 1).comp (by fun_prop)
    have hk1 : Continuous fun y => g y * ev A 1 (x - y) := hgc.mul hk
    have hk2 : Continuous fun y => u y * ev A 1 (x - y) := huc.mul hk
    have hk3 : Continuous fun y => g y * m := hgc.mul continuous_const
    have hk4 : Continuous fun y => u y * m := huc.mul continuous_const
    have e1 : g x = ∫ y in (0 : ℝ)..1, g y * (ev A 1 (x - y) + m) := by
      simp_rw [mul_add]
      rw [intervalIntegral.integral_add (int01 hk1) (int01 hk3),
        intervalIntegral.integral_mul_const, hg, integral_tp hA, ← proj_eq_conv hgc, proj_tp hA]
      ring
    have e2 : proj A u x + m * I = ∫ y in (0 : ℝ)..1, u y * (ev A 1 (x - y) + m) := by
      simp_rw [mul_add]
      rw [intervalIntegral.integral_add (int01 hk2) (int01 hk4),
        intervalIntegral.integral_mul_const, ← proj_eq_conv huc, ← hI]
      ring
    have e3 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := 0) (b := 1)
      (f := fun y => g y * (ev A 1 (x - y) + m)) zero_le_one
    rw [← e1] at e3
    refine e3.trans (le_of_eq ?_)
    rw [e2]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hu]
    rw [abs_mul, abs_of_nonneg (a := ev A 1 (x - y) + m) (by linarith [hF (x - y)])]
  have h1 : ∫ x in (0 : ℝ)..1, u x * u x ≤ (∫ x in (0 : ℝ)..1, u x * proj A u x) + m * I ^ 2 := by
    have h := integral_mono01 (f := fun x => u x * u x) (g := fun x => u x * (proj A u x + m * I))
      (by fun_prop) (by fun_prop) fun x =>
        mul_le_mul_of_nonneg_left (hpt x) (abs_nonneg _)
    simp_rw [mul_add] at h
    rw [intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)),
      intervalIntegral.integral_mul_const, ← hI] at h
    linarith
  have h2 := integral_sub_proj_sq hA huc
  change ∫ x in (0 : ℝ)..1, (u x - proj A u x) ^ 2 ≤ _
  linarith

end lattice

/-- The half angle function of a frequency. -/
noncomputable def half (a : ℤ) (y : ℝ) : ℝ := 2 * |Real.sin (Real.pi * a * y)|

@[fun_prop]
theorem continuous_half (a : ℤ) : Continuous (half a) := by
  unfold half
  fun_prop

theorem half_nonneg (a : ℤ) (y : ℝ) : 0 ≤ half a y := by
  unfold half
  positivity

theorem half_sq (a : ℤ) (y : ℝ) : half a y ^ 2 = 2 * (1 - cs a y) := by
  unfold half cs
  have h : 2 * Real.pi * a * y = 2 * (Real.pi * a * y) := by ring
  rw [h, Real.cos_two_mul, mul_pow, sq_abs, Real.sin_sq]
  ring

theorem abs_cs_sub_le (a : ℤ) (x y : ℝ) : |cs a (y - x) - cs a (-x)| ≤ half a y := by
  unfold half cs
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h : (2 * Real.pi * a * (y - x) - 2 * Real.pi * a * -x) / 2 = Real.pi * a * y := by ring
  rw [h]
  have h1 := Real.abs_sin_le_one ((2 * Real.pi * a * (y - x) + 2 * Real.pi * a * -x) / 2)
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  have h3 := abs_nonneg (Real.sin (Real.pi * a * y))
  nlinarith

theorem abs_ev_sub_le (A : Finset ℤ) {φ : ℤ → ℝ} (hφ : ∀ a ∈ A, 0 ≤ φ a) (x y : ℝ) :
    |ev A φ (y - x) - ev A φ (-x)| ≤ ∑ a ∈ A, 2 * φ a * half a y := by
  unfold ev
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hφ a ha])]
  exact mul_le_mul_of_nonneg_left (abs_cs_sub_le a x y) (by linarith [hφ a ha])

/-- A nonnegative smoothing kernel of mean one with coefficients `φ` on `A`, bounded by `S`. -/
structure Smoothing (A : Finset ℤ) (φ : ℤ → ℝ) (κ : ℝ → ℝ) (S : ℝ) : Prop where
  cont : Continuous κ
  nonneg : ∀ x, 0 ≤ κ x
  le : ∀ x, κ x ≤ S
  mean : ∫ x in (0 : ℝ)..1, κ x = 1
  cos : ∀ a ∈ A, cf κ a = φ a
  sin : ∀ a ∈ A, sf κ a = 0

section core

variable {A : Finset ℤ} {φ : ℤ → ℝ} {κ : ℝ → ℝ} {m S : ℝ}

/-- The smoothed sum as an average. -/
theorem Smoothing.ev_eq (hs : Smoothing A φ κ S) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, κ y * ev A 1 (x - y) = ev A φ x := by
  rw [integral_ev_sub_mul hs.cont]
  unfold ev
  refine sum_congr rfl fun a ha => ?_
  rw [hs.cos a ha, hs.sin a ha]
  simp only [Pi.one_apply]
  ring

/-- The smoothed sum has the same floor. -/
theorem Smoothing.floor (hs : Smoothing A φ κ S) (hF : ∀ x, -m ≤ ev A 1 x) (x : ℝ) :
    -m ≤ ev A φ x := by
  have hk : Continuous fun y => ev A 1 (x - y) := (continuous_ev A 1).comp (by fun_prop)
  have h := integral_mono01 (f := fun y => κ y * -m) (g := fun y => κ y * ev A 1 (x - y))
    (hs.cont.mul continuous_const) (hs.cont.mul hk) fun y =>
      mul_le_mul_of_nonneg_left (hF _) (hs.nonneg y)
  rw [hs.ev_eq, intervalIntegral.integral_mul_const, hs.mean] at h
  linarith

/-- The mean of the half angle function under the kernel. -/
theorem Smoothing.half_le (hs : Smoothing A φ κ S) {a : ℤ} (ha : a ∈ A) :
    ∫ y in (0 : ℝ)..1, κ y * half a y ≤ Real.sqrt (2 * (1 - φ a)) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (sq_integral_le hs.cont (continuous_half a) hs.nonneg hs.mean).trans (le_of_eq ?_)
  simp_rw [half_sq]
  have hκ := hs.cont
  have e : ∀ y, κ y * (2 * (1 - cs a y)) = 2 * κ y - 2 * (κ y * cs a y) := fun y => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs.mean]
  have := hs.cos a ha
  unfold cf at this
  rw [this]
  ring

/-- The mean of the modulus of continuity under the kernel. -/
theorem Smoothing.modulus (hs : Smoothing A φ κ S) (hφ : ∀ a ∈ A, 0 ≤ φ a) :
    ∫ y in (0 : ℝ)..1, κ y * ∑ a ∈ A, 2 * φ a * half a y ≤
      ∑ a ∈ A, 2 * φ a * Real.sqrt (2 * (1 - φ a)) := by
  have hκ := hs.cont
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun a _ => int01 (by fun_prop)]
  refine sum_le_sum fun a ha => ?_
  have e : ∀ y, κ y * (2 * φ a * half a y) = 2 * φ a * (κ y * half a y) := fun y => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hs.half_le ha) (by linarith [hφ a ha])

/-- At a point where the smoothed sum is half of its maximum, the smoothed sum is almost
orthogonal to the difference of its translate and its half. -/
theorem Smoothing.near (hA : ∀ a ∈ A, 0 < a) (hs : Smoothing A φ κ S)
    (hφ : ∀ a ∈ A, 0 ≤ φ a) (hF : ∀ x, -m ≤ ev A 1 x) {x : ℝ}
    (hx : ev A φ x = ev A φ 0 / 2) :
    ∫ y in (0 : ℝ)..1, ev A φ y * |ev A φ (y - x) - ev A φ y / 2| ≤
      3 / 2 * ∑ a ∈ A, 2 * φ a * Real.sqrt (2 * (1 - φ a)) + 3 * Real.sqrt (S * m ^ 3) := by
  have hκ := hs.cont
  have hm := nonneg_of_floor hA hF
  set p : ℤ → ℝ := fun a => 2 * φ a * cs a x - φ a with hp
  set q : ℤ → ℝ := fun a => 2 * φ a * sn a x with hq
  have hPc : Continuous fun y => ev A φ (y - x) := (continuous_ev A φ).comp (by fun_prop)
  have hg : ∀ y, ev A φ (y - x) - ev A φ y / 2 = tp A p q y := by
    intro y
    rw [ev_sub]
    unfold ev tp
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hp, hq]
    ring
  set u : ℝ → ℝ := fun y => |tp A p q y| with hu
  have huc : Continuous u := (continuous_tp A p q).abs
  -- the mean of `u`
  have hI : ∫ y in (0 : ℝ)..1, u y ≤ 3 * m := by
    have h1 := integral_abs_le (continuous_ev A φ) (integral_ev hA φ) hm (hs.floor hF)
    have h2 : ∫ y in (0 : ℝ)..1, |ev A φ (y - x)| = ∫ y in (0 : ℝ)..1, |ev A φ y| :=
      integral_comp_sub_right_one (h := fun y => |ev A φ y|) (fun y => by rw [ev_add_one]) x
    have h3 := integral_mono01 (f := u) (g := fun y => |ev A φ (y - x)| + |ev A φ y| / 2) huc
      (by fun_prop) fun y => by
        simp only [hu]
        rw [← hg]
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_two]
    rw [intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)),
      intervalIntegral.integral_div, h2] at h3
    linarith
  have hI0 : 0 ≤ ∫ y in (0 : ℝ)..1, u y := integral_nonneg01 fun y => abs_nonneg _
  have hlat := lattice hA hF p q
  have hlat' : ∫ y in (0 : ℝ)..1, (u y - proj A u y) ^ 2 ≤ 9 * m ^ 3 := by
    refine hlat.trans ?_
    have : (∫ y in (0 : ℝ)..1, |tp A p q y|) ^ 2 ≤ (3 * m) ^ 2 := by
      have : (∫ y in (0 : ℝ)..1, |tp A p q y|) ≤ 3 * m := hI
      gcongr
    calc m * (∫ y in (0 : ℝ)..1, |tp A p q y|) ^ 2 ≤ m * (3 * m) ^ 2 := by gcongr
      _ = 9 * m ^ 3 := by ring
  -- the kernel against the projection
  have h1 : ∫ y in (0 : ℝ)..1, κ y * proj A u y = ∫ y in (0 : ℝ)..1, u y * ev A φ y := by
    unfold proj
    rw [integral_mul_tp hκ, ev_eq_tp, integral_mul_tp huc]
    refine sum_congr rfl fun a ha => ?_
    rw [hs.cos a ha, hs.sin a ha]
    simp only [Pi.zero_apply]
    ring
  -- the kernel against `u`
  have h2 : ∫ y in (0 : ℝ)..1, κ y * u y ≤
      3 / 2 * ∑ a ∈ A, 2 * φ a * Real.sqrt (2 * (1 - φ a)) := by
    have hb : ∀ y, u y ≤ 3 / 2 * ∑ a ∈ A, 2 * φ a * half a y := by
      intro y
      simp only [hu]
      rw [← hg]
      have b1 := abs_ev_sub_le A hφ x y
      have b2 := abs_ev_sub_le A hφ 0 y
      rw [sub_zero, neg_zero] at b2
      rw [ev_neg, hx] at b1
      have e : ev A φ (y - x) - ev A φ y / 2 =
          (ev A φ (y - x) - ev A φ 0 / 2) - (ev A φ y - ev A φ 0) / 2 := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_two]
      linarith
    have h := integral_mono01 (f := fun y => κ y * u y)
      (g := fun y => 3 / 2 * (κ y * ∑ a ∈ A, 2 * φ a * half a y)) (by fun_prop) (by fun_prop)
      fun y => by
        have := mul_le_mul_of_nonneg_left (hb y) (hs.nonneg y)
        linarith
    rw [intervalIntegral.integral_const_mul] at h
    linarith [hs.modulus hφ]
  -- the difference
  have h3 : ∫ y in (0 : ℝ)..1, κ y * (proj A u y - u y) ≤ 3 * Real.sqrt (S * m ^ 3) := by
    have e : 3 * Real.sqrt (S * m ^ 3) = Real.sqrt (S * (9 * m ^ 3)) := by
      have e1 : S * (9 * m ^ 3) = 3 ^ 2 * (S * m ^ 3) := by ring
      rw [e1, Real.sqrt_mul (x := 3 ^ 2) (by norm_num) (S * m ^ 3), Real.sqrt_sq (by norm_num)]
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    refine (sq_integral_le hκ (w := fun y => proj A u y - u y) (by fun_prop) hs.nonneg
      hs.mean).trans ?_
    have hS : 0 ≤ S := (hs.nonneg 0).trans (hs.le 0)
    have h := integral_mono01 (f := fun y => κ y * (proj A u y - u y) ^ 2)
      (g := fun y => S * (u y - proj A u y) ^ 2) (by fun_prop) (by fun_prop) fun y => by
        have e2 : (proj A u y - u y) ^ 2 = (u y - proj A u y) ^ 2 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_right (hs.le y) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlat' hS)
  simp_rw [mul_sub] at h3
  rw [intervalIntegral.integral_sub (int01 (by fun_prop)) (int01 (by fun_prop)), h1] at h3
  have e4 : ∫ y in (0 : ℝ)..1, ev A φ y * |ev A φ (y - x) - ev A φ y / 2| =
      ∫ y in (0 : ℝ)..1, u y * ev A φ y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hu]
    rw [hg, mul_comm]
  rw [e4]
  linarith

/-- The smoothed sum takes half of its maximum. -/
theorem exists_half (hA : ∀ a ∈ A, 0 < a) (h0 : 0 < ev A φ 0) :
    ∃ x, ev A φ x = ev A φ 0 / 2 := by
  have hz : ∃ z, ev A φ z ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (int01 (continuous_ev A φ))
      (fun x _ => hcon x) zero_lt_one
    rw [integral_ev hA] at this
    exact lt_irrefl _ this
  obtain ⟨z, hz⟩ := hz
  have := intermediate_value_univ z 0 (continuous_ev A φ)
  exact this ⟨by linarith, by linarith⟩

/-- The pointwise inequality. -/
theorem pointwise {a b : ℝ} (hm : 0 ≤ m) (ha : -m ≤ a) (hb : -m ≤ b) :
    a * b / 2 - 2 * m * (|a| + |b|) ≤ a * |b - a / 2| + b * |a - b / 2| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (b - a / 2) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b / 2) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  rw [h1, h2, h3, h4] <;> nlinarith

/-- The main inequality. -/
theorem Smoothing.core (hA : ∀ a ∈ A, 0 < a) (hs : Smoothing A φ κ S)
    (hφ : ∀ a ∈ A, 0 ≤ φ a) (hφ1 : ∀ a ∈ A, φ a ≤ 1) (hF : ∀ x, -m ≤ ev A 1 x) {η : ℝ}
    (hη : 0 ≤ η) (hV : ∑ a ∈ A, 2 * φ a * (1 - φ a) ≤ η * ev A φ 0) :
    (1 / 4 - η / 2) * ev A φ 0 ≤
      3 * Real.sqrt (2 * η) * ev A φ 0 + 6 * Real.sqrt (S * m ^ 3) + 8 * m ^ 2 := by
  have hm := nonneg_of_floor hA hF
  have hD : ev A φ 0 = ∑ a ∈ A, 2 * φ a := ev_zero A φ
  have hD0 : 0 ≤ ev A φ 0 := by
    rw [hD]
    exact sum_nonneg fun a ha => by linarith [hφ a ha]
  rcases hD0.eq_or_lt with hD1 | hD1
  · rw [← hD1]
    have := Real.sqrt_nonneg (S * m ^ 3)
    have := sq_nonneg m
    nlinarith
  obtain ⟨x, hx⟩ := exists_half hA hD1
  have hPc : Continuous fun y => ev A φ (y - x) := (continuous_ev A φ).comp (by fun_prop)
  have hnear := hs.near hA hφ hF hx
  -- the sum of the square roots
  have hW : ∑ a ∈ A, 2 * φ a * Real.sqrt (2 * (1 - φ a)) ≤ Real.sqrt (2 * η) * ev A φ 0 := by
    have hcs := sum_mul_sq_le_sq_mul_sq A (fun a => Real.sqrt (2 * φ a))
      (fun a => Real.sqrt (2 * φ a) * Real.sqrt (2 * (1 - φ a)))
    have e1 : ∀ a ∈ A, Real.sqrt (2 * φ a) * (Real.sqrt (2 * φ a) * Real.sqrt (2 * (1 - φ a))) =
        2 * φ a * Real.sqrt (2 * (1 - φ a)) := fun a ha => by
      rw [← mul_assoc, Real.mul_self_sqrt (by linarith [hφ a ha])]
    have e2 : ∀ a ∈ A, Real.sqrt (2 * φ a) ^ 2 = 2 * φ a := fun a ha =>
      Real.sq_sqrt (by linarith [hφ a ha])
    have e3 : ∀ a ∈ A, (Real.sqrt (2 * φ a) * Real.sqrt (2 * (1 - φ a))) ^ 2 =
        2 * (2 * φ a * (1 - φ a)) := fun a ha => by
      rw [mul_pow, Real.sq_sqrt (by linarith [hφ a ha]), Real.sq_sqrt (by linarith [hφ1 a ha])]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, ← hD, sum_congr rfl e3, ← mul_sum] at hcs
    have hle : (∑ a ∈ A, 2 * φ a * Real.sqrt (2 * (1 - φ a))) ^ 2 ≤
        (Real.sqrt (2 * η) * ev A φ 0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact le_of_sq_le_sq hle (by positivity)
  -- the reflected integral
  have hrefl : ∫ y in (0 : ℝ)..1, ev A φ (y - x) * |ev A φ y - ev A φ (y - x) / 2| =
      ∫ y in (0 : ℝ)..1, ev A φ y * |ev A φ (y - x) - ev A φ y / 2| := by
    rw [← integral_comp_sub_left_one
      (h := fun y => ev A φ y * |ev A φ (y - x) - ev A φ y / 2|) _ x]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      have e1 : ev A φ (x - y) = ev A φ (y - x) := by rw [← ev_neg A φ (x - y), neg_sub]
      have e2 : ev A φ (x - y - x) = ev A φ y := by
        rw [← ev_neg A φ (x - y - x)]
        congr 1
        ring
      rw [e1, e2]
    · intro y
      have e1 : y + 1 - x = (y - x) + 1 := by ring
      rw [e1, ev_add_one, ev_add_one]
  -- the product of the two translates
  have hprod : (1 / 2 - η) * ev A φ 0 ≤ ∫ y in (0 : ℝ)..1, ev A φ y * ev A φ (y - x) := by
    have e1 : ∫ y in (0 : ℝ)..1, ev A φ y * ev A φ (y - x) =
        ∫ y in (0 : ℝ)..1, ev A φ y * ev A φ (x - y) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← ev_neg A φ (x - y), neg_sub]
    rw [e1, integral_ev_sub_mul (continuous_ev A φ)]
    have e2 : ∑ a ∈ A, 2 * φ a * (cs a x * cf (ev A φ) a + sn a x * sf (ev A φ) a) =
        ∑ a ∈ A, 2 * φ a * φ a * cs a x := by
      refine sum_congr rfl fun a ha => ?_
      rw [ev_eq_tp, cf_tp hA _ _ ha, sf_tp hA _ _ ha]
      simp only [Pi.zero_apply]
      ring
    rw [e2]
    have e3 : ev A φ x - ∑ a ∈ A, 2 * φ a * (1 - φ a) ≤ ∑ a ∈ A, 2 * φ a * φ a * cs a x := by
      unfold ev
      rw [← sum_sub_distrib]
      refine sum_le_sum fun a ha => ?_
      have b1 := (abs_le.1 (abs_cs_le a x)).2
      have b2 : 0 ≤ 2 * φ a * (1 - φ a) :=
        mul_nonneg (by linarith [hφ a ha]) (by linarith [hφ1 a ha])
      nlinarith
    rw [hx] at e3
    linarith
  -- integration of the pointwise inequality
  have habs := integral_abs_le (continuous_ev A φ) (integral_ev hA φ) hm (hs.floor hF)
  have habs' : ∫ y in (0 : ℝ)..1, |ev A φ (y - x)| ≤ 2 * m := by
    rw [integral_comp_sub_right_one (h := fun y => |ev A φ y|) (fun y => by rw [ev_add_one]) x]
    exact habs
  have hint := integral_mono01
    (f := fun y => ev A φ y * ev A φ (y - x) / 2 - 2 * m * (|ev A φ y| + |ev A φ (y - x)|))
    (g := fun y => ev A φ y * |ev A φ (y - x) - ev A φ y / 2| +
      ev A φ (y - x) * |ev A φ y - ev A φ (y - x) / 2|) (by fun_prop) (by fun_prop)
    fun y => pointwise hm (hs.floor hF y) (hs.floor hF (y - x))
  rw [intervalIntegral.integral_sub (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (int01 (by fun_prop)) (int01 (by fun_prop)), hrefl] at hint
  nlinarith

end core

end ChowlaDoubling
