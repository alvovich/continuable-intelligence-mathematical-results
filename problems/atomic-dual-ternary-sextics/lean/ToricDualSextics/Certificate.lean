import ToricDualSextics.Gram
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt

/-!
# An explicit atomic separator

The two square levels and the independent sign changes give eight chart
vectors. One tail vector completes the matrix to consistent sextic moments.
-/

open scoped BigOperators
open MvPolynomial

namespace ToricDualSextics

noncomputable section

def a : ℝ := 5 / 32
def b : ℝ := 1 / 8
def δ : ℝ := 1 / 32
def A : ℝ := 1 + a * b
def B : ℝ := 1 + b ^ 2
def C : ℝ := 1 + a ^ 2
def R : ℝ := A * (C - A) + δ * a * (1 - a ^ 2)
def H : ℝ := A ^ 2 + δ ^ 2 * (1 - a ^ 2) - A * B

theorem residual_values : R = 10215 / 1048576 ∧ H = 5175 / 1048576 := by
  norm_num [R, H, A, B, C, a, b, δ]

theorem residual_pos : 0 < R := by
  rw [residual_values.1]
  norm_num

def sign (s : Fin 2) : ℝ := ![1, -1] s

def yLevel (w : Fin 2) : ℝ := 1 + a * sign w

def zLevel (w : Fin 2) : ℝ := 1 + b * sign w

def yRoot (w : Fin 2) : ℝ := Real.sqrt (yLevel w)

def zRoot (w : Fin 2) : ℝ := Real.sqrt (zLevel w)

theorem yRoot_sq (w : Fin 2) : yRoot w ^ 2 = yLevel w := by
  apply Real.sq_sqrt
  fin_cases w <;> norm_num [yLevel, a, sign]

theorem zRoot_sq (w : Fin 2) : zRoot w ^ 2 = zLevel w := by
  apply Real.sq_sqrt
  fin_cases w <;> norm_num [zLevel, b, sign]

def tailFactor (w : Fin 2) : ℝ := A + δ * (sign w - a)

def signedPoint (w s t : Fin 2) : Coords ℝ :=
  let y := sign s * yRoot w
  let z := sign t * zRoot w
  prefixVector 1 y z (z * A) (y * tailFactor w) (z * B)

def tailPoint : Coords ℝ :=
  prefixVector 0 0 0 1 0 (H / R)

abbrev Atom := (Fin 2 × Fin 2 × Fin 2) ⊕ Unit

def point : Atom → Coords ℝ
  | .inl (w, s, t) => signedPoint w s t
  | .inr _ => tailPoint

def weight : Atom → ℝ
  | .inl _ => 1 / 8
  | .inr _ => R

theorem point_equations (i : Atom) : Equations (point i) := by
  rcases i with ⟨w, s, t⟩ | j <;> exact prefix_equations ..

theorem weight_nonnegative (i : Atom) : 0 ≤ weight i := by
  rcases i with j | j
  · norm_num [weight]
  · exact residual_pos.le

def values (e : Exponent) : ℝ :=
  match e 0, e 1, e 2 with
  | 6, 0, 0 => 1
  | 4, 2, 0 => 1
  | 4, 0, 2 => 1
  | 2, 4, 0 => C
  | 2, 2, 2 => A
  | 2, 0, 4 => B
  | 0, 6, 0 => 1099 / 1024
  | 0, 4, 2 => A ^ 2 + R
  | 0, 2, 4 => A * B + H
  | 0, 0, 6 => B ^ 2 + H ^ 2 / R
  | _, _, _ => 0

def separator : Form →ₗ[ℝ] ℝ := functional values

/-- First average over the independent sign changes, then over the two levels. -/
theorem atom_sum (i j : Fin 10) :
    (∑ k, weight k * (point k i * point k j)) =
      (∑ w : Fin 2, ∑ s : Fin 2, ∑ t : Fin 2,
        (1 / 8 : ℝ) * (signedPoint w s t i * signedPoint w s t j)) +
      R * (tailPoint i * tailPoint j) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, weight, point]

/-- Exponents of y and z in the lifted coordinates, including the three tails. -/
def yPower : Fin 10 → ℕ := ![0, 1, 0, 2, 1, 0, 3, 0, 1, 0]
def zPower : Fin 10 → ℕ := ![0, 0, 1, 0, 1, 2, 0, 1, 0, 1]

def coefficient (w : Fin 2) : Fin 10 → ℝ :=
  ![1, 1, 1, 1, 1, 1, 1, A, tailFactor w, B]

theorem signedPoint_factor (w s t : Fin 2) (i : Fin 10) :
    signedPoint w s t i =
      coefficient w i * ((sign s * yRoot w) ^ yPower i * (sign t * zRoot w) ^ zPower i) := by
  fin_cases i <;> simp [signedPoint, prefixVector, coefficient, yPower, zPower] <;> ring

/-- Averaging signs kills every odd power. -/
theorem sum_sign_pow (n : ℕ) :
    (∑ s : Fin 2, sign s ^ n) = if n % 2 = 0 then 2 else 0 := by
  rw [Fin.sum_univ_two]
  change (1 : ℝ) ^ n + (-1 : ℝ) ^ n = _
  have h : n = 2 * (n / 2) + n % 2 := by omega
  rw [show (-1 : ℝ) ^ n = (-1 : ℝ) ^ (2 * (n / 2) + n % 2) by rw [← h]]
  rw [pow_add, pow_mul]
  by_cases hn : n % 2 = 0
  · norm_num [hn]
  · have he : n % 2 = 1 := by omega
    norm_num [he]

theorem average_at_level (w : Fin 2) (i j : Fin 10) :
    (∑ s : Fin 2, ∑ t : Fin 2, (1 / 8 : ℝ) *
      (signedPoint w s t i * signedPoint w s t j)) =
      if (yPower i + yPower j) % 2 = 0 ∧ (zPower i + zPower j) % 2 = 0 then
        (1 / 2 : ℝ) * (coefficient w i * coefficient w j) *
          (yRoot w ^ (yPower i + yPower j) * zRoot w ^ (zPower i + zPower j))
      else 0 := by
  let c := (1 / 8 : ℝ) * (coefficient w i * coefficient w j) *
    (yRoot w ^ (yPower i + yPower j) * zRoot w ^ (zPower i + zPower j))
  have ht (s t : Fin 2) : (1 / 8 : ℝ) * (signedPoint w s t i * signedPoint w s t j) =
      c * sign s ^ (yPower i + yPower j) * sign t ^ (zPower i + zPower j) := by
    simp only [signedPoint_factor, c, mul_pow, pow_add]
    ring
  simp_rw [ht, ← Finset.mul_sum]
  rw [show (∑ s : Fin 2, c * sign s ^ (yPower i + yPower j) *
      (∑ t : Fin 2, sign t ^ (zPower i + zPower j))) =
        (c * ∑ s : Fin 2, sign s ^ (yPower i + yPower j)) *
          (∑ t : Fin 2, sign t ^ (zPower i + zPower j)) by
        simp only [mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]]
  rw [sum_sign_pow, sum_sign_pow]
  by_cases hy : (yPower i + yPower j) % 2 = 0 <;>
    by_cases hz : (zPower i + zPower j) % 2 = 0
  all_goals simp [hy, hz, c]
  ring

private theorem yRoot_fourth (w : Fin 2) : yRoot w ^ 4 = yLevel w ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, yRoot_sq]

private theorem yRoot_sixth (w : Fin 2) : yRoot w ^ 6 = yLevel w ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, yRoot_sq]

private theorem zRoot_fourth (w : Fin 2) : zRoot w ^ 4 = zLevel w ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, zRoot_sq]

private theorem exponent_coords (i j k : ℕ) :
    exponent i j k 0 = i ∧ exponent i j k 1 = j ∧ exponent i j k 2 = k := by
  norm_num [exponent, Finsupp.single_apply, Fin.ext_iff]

set_option maxHeartbeats 3000000 in
-- The fixed certificate normalizes its one hundred scalar entry identities.
theorem signed_moments (i j : Fin 10) :
    values (cubicExponent i + cubicExponent j) =
      (∑ w : Fin 2, ∑ s : Fin 2, ∑ t : Fin 2,
        (1 / 8 : ℝ) * (signedPoint w s t i * signedPoint w s t j)) +
      R * (tailPoint i * tailPoint j) := by
  simp_rw [average_at_level]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, values, cubicExponent, yPower, zPower, coefficient,
      tailPoint, prefixVector, Matrix.cons_val_succ', exponent_coords, Finsupp.add_apply,
      yRoot_sq, zRoot_sq, yRoot_fourth, zRoot_fourth, yRoot_sixth,
      yLevel, zLevel, sign, tailFactor, R, H, A, B, C, a, b, δ]

theorem certificate_matrix (i j : Fin 10) :
    momentMatrix separator i j = ∑ k, weight k * (point k i * point k j) := by
  rw [separator, functional_matrix, atom_sum]
  exact signed_moments i j

theorem separator_in_dual : InDualC4 separator :=
  atom_certificate separator weight point weight_nonnegative point_equations certificate_matrix

def motzkin : Form :=
  monomial (exponent 4 2 0) 1 + monomial (exponent 2 4 0) 1 +
    monomial (exponent 0 0 6) 1 - monomial (exponent 2 2 2) 3

theorem motzkin_value : separator motzkin = -44107 / 238026752 := by
  simp only [separator, motzkin, map_sub, map_add, functional_monomial, one_mul]
  have hval (i j k : ℕ) :
      values (exponent i j k) = (match i, j, k with
        | 6, 0, 0 => 1
        | 4, 2, 0 => 1
        | 4, 0, 2 => 1
        | 2, 4, 0 => C
        | 2, 2, 2 => A
        | 2, 0, 4 => B
        | 0, 6, 0 => 1099 / 1024
        | 0, 4, 2 => A ^ 2 + R
        | 0, 2, 4 => A * B + H
        | 0, 0, 6 => B ^ 2 + H ^ 2 / R
        | _, _, _ => 0) := by
    rw [values, (exponent_coords i j k).1, (exponent_coords i j k).2.1,
      (exponent_coords i j k).2.2]
  norm_num [hval, R, H, A, B, C, a, b, δ]

theorem motzkin_value_negative : separator motzkin < 0 := by
  rw [motzkin_value]
  norm_num

end

end ToricDualSextics
