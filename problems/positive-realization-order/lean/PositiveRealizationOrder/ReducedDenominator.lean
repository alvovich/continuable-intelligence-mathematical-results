import PositiveRealizationOrder.Construction
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # The reduced denominator of a quarter-turn sequence -/

namespace PositiveRealizationOrder

open Polynomial

/-- The reciprocal of the monic transfer denominator `(z-1)(z²+r²)`. -/
noncomputable def quarterTurnDenominator (r : ℝ) : ℝ[X] :=
  (1 - X) * (1 + C (r ^ 2) * X ^ 2)

/-- In the reciprocal variable, the strictly proper transfer is `t * (PowerSeries.mk h)`.
A numerator of degree at most two for `PowerSeries.mk h` and coprimality with the
normalized reciprocal denominator express the reduced fraction without cancellation. -/
def HasReducedQuarterTurnDenominator (r : ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ N : ℝ[X], N.natDegree ≤ 2 ∧ IsCoprime N (quarterTurnDenominator r) ∧
    (quarterTurnDenominator r : PowerSeries ℝ) * PowerSeries.mk h = (N : PowerSeries ℝ)

private theorem denominator_mul_series (r : ℝ) (h : ℕ → ℝ) :
    (quarterTurnDenominator r : PowerSeries ℝ) * PowerSeries.mk h =
      PowerSeries.mk h - PowerSeries.mk h * PowerSeries.X +
      PowerSeries.C (r ^ 2) * (PowerSeries.mk h * PowerSeries.X ^ 2) -
      PowerSeries.C (r ^ 2) * (PowerSeries.mk h * PowerSeries.X ^ 3) := by
  simp only [quarterTurnDenominator, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_C,
    Polynomial.coe_pow]
  ring

private theorem coeff_series_denominator (r : ℝ) (h : ℕ → ℝ) (k : ℕ) :
    PowerSeries.coeff k ((quarterTurnDenominator r : PowerSeries ℝ) * PowerSeries.mk h) =
      h k - (if 1 ≤ k then h (k-1) else 0) +
      r ^ 2 * (if 2 ≤ k then h (k-2) else 0) -
      r ^ 2 * (if 3 ≤ k then h (k-3) else 0) := by
  have hx := PowerSeries.coeff_mul_X_pow' (PowerSeries.mk h) 1 k
  rw [pow_one, PowerSeries.coeff_mk] at hx
  rw [denominator_mul_series]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hx, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk]

theorem rec3_of_reducedQuarterTurnDenominator {r : ℝ} {h : ℕ → ℝ}
    (hh : HasReducedQuarterTurnDenominator r h) : Rec3 r h := by
  obtain ⟨N, hN, _, hEq⟩ := hh
  intro j
  have hl := congrArg (PowerSeries.coeff (R := ℝ) (j+3)) hEq
  have hz : N.coeff (j+3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_series_denominator, Polynomial.coeff_coe, hz,
    if_pos (by omega), if_pos (by omega), if_pos (by omega),
    show j + 3 - 1 = j+2 by omega, show j + 3 - 2 = j+1 by omega,
    show j + 3 - 3 = j by omega] at hl
  linarith

theorem rec3_exists_signal {r : ℝ} {h : ℕ → ℝ} (hr : r ≠ 0) (hh : Rec3 r h) :
    ∃ w u v : ℝ, h = signal r w u v := by
  let w := (h 2 + r ^ 2 * h 0) / (1 + r ^ 2)
  let u := h 0 - w
  let v := (h 1 - w) / r
  have hp : 1 + r ^ 2 ≠ 0 := by positivity
  have h0 : h 0 = signal r w u v 0 := by rw [(signal_initial r w u v).1]; dsimp [u]; ring
  have h1 : h 1 = signal r w u v 1 := by
    rw [(signal_initial r w u v).2.1]
    dsimp [v]
    field_simp
    ring
  have h2 : h 2 = signal r w u v 2 := by
    rw [(signal_initial r w u v).2.2.1]
    dsimp [u, w]
    field_simp
    ring
  exact ⟨w,u,v,funext (rec3_unique hh (signal_rec3 r w u v) h0 h1 h2)⟩

private theorem reduced_numerator_eq {r w u v : ℝ} {N : ℝ[X]}
    (hN : N.natDegree ≤ 2)
    (h : (quarterTurnDenominator r : PowerSeries ℝ) * PowerSeries.mk (signal r w u v) =
      (N : PowerSeries ℝ)) :
    N = C w * (1 + C (r ^ 2) * X ^ 2) + (C u + C (v * r) * X) * (1 - X) := by
  obtain ⟨h0, h1, h2, _, _⟩ := signal_initial r w u v
  have hcoeff (n : ℕ) := (congrArg (PowerSeries.coeff (R := ℝ) n) h).symm
  simp only [Polynomial.coeff_coe, coeff_series_denominator] at hcoeff
  have e0 := hcoeff 0
  have e1 := hcoeff 1
  have e2 := hcoeff 2
  norm_num [h0, h1, h2] at e0 e1 e2
  have hn : N.natDegree < 3 := by omega
  conv_lhs => rw [N.as_sum_range_C_mul_X_pow' hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, e0, e1, e2]
  simp only [map_sub, map_add, map_mul]
  ring

private theorem nonunit_of_coeff {P : ℝ[X]} {k : ℕ} (hk : 0 < k)
    (hp : P.coeff k ≠ 0) : ¬ IsUnit P := by
  intro hu
  apply hp
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_eq_zero_of_isUnit hu).symm ▸ hk)

theorem reducedQuarterTurnDenominator_nonsingular {r : ℝ} {h : ℕ → ℝ} (hr : r ≠ 0)
    (hd : HasReducedQuarterTurnDenominator r h) : (hankel h 3 3).det ≠ 0 := by
  obtain ⟨w, u, v, rfl⟩ := rec3_exists_signal hr (rec3_of_reducedQuarterTurnDenominator hd)
  obtain ⟨N, hN, hp, hn⟩ := hd
  have hnum := reduced_numerator_eq hN hn
  have hw : w ≠ 0 := by
    intro hw
    have hdvd : (1 - X : ℝ[X]) ∣ N := by
      refine ⟨C u + C (v * r) * X, ?_⟩
      rw [hnum, hw]
      simp [mul_comm]
    have hu := hp.isUnit_of_dvd' hdvd ⟨1 + C (r ^ 2) * X ^ 2, rfl⟩
    apply nonunit_of_coeff (k := 1) (by decide) _ hu
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_one]
  have huv : u ^ 2 + v ^ 2 ≠ 0 := by
    intro huv
    have hu : u = 0 := by nlinarith [sq_nonneg v, sq_nonneg u]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hdvd : (1 + C (r ^ 2) * X ^ 2 : ℝ[X]) ∣ N := by
      refine ⟨C w, ?_⟩
      rw [hnum, hu, hv]
      simp [mul_comm]
    have hQ : (1 + C (r ^ 2) * X ^ 2 : ℝ[X]) ∣ quarterTurnDenominator r :=
      ⟨1 - X, mul_comm _ _⟩
    apply nonunit_of_coeff (k := 2) (by decide) _ (hp.isUnit_of_dvd' hdvd hQ)
    rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by decide), zero_add,
      Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    exact pow_ne_zero 2 hr
  rw [hankel_signal_det]
  have hbase : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw) huv)
    (pow_ne_zero 2 hr)) (pow_ne_zero 2 hbase)

/-- The boundary criterion takes only the original reduced denominator and the boundary radius. -/
theorem boundary_order_three_iff_of_reduced_denominator {r : ℝ} {h : ℕ → ℝ}
    (hr : r ^ 2 = 1 / 3) (hd : HasReducedQuarterTurnDenominator r h) :
    HasPositiveOrder h 3 ↔ ∀ i, 0 ≤ boundaryMoments h i := by
  have hr0 : r ≠ 0 := by
    intro hz
    norm_num [hz] at hr
  exact boundary_order_three_iff hr (rec3_of_reducedQuarterTurnDenominator hd)
    (reducedQuarterTurnDenominator_nonsingular hr0 hd)

theorem reducedQuarterTurnDenominator_boundary_example :
    ∃ (r : ℝ) (h : ℕ → ℝ), r ^ 2 = 1 / 3 ∧ HasReducedQuarterTurnDenominator r h := by
  let r : ℝ := Real.sqrt (1 / 3)
  have hr : r ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  let h := signal r 1 (-1) 0
  let N : ℝ[X] := X + C (1 / 3) * X ^ 2
  refine ⟨r, h, hr, N, ?_, ?_, ?_⟩
  · dsimp [N]
    exact natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_X_pow_le _ _)
  · have h3 : (3 : ℝ[X]) * C (1 / 3) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (C (R := ℝ)) (show 3 * (1 / 3 : ℝ) = 1 by norm_num)
    have h16 : (16 : ℝ[X]) * C (1 / 16) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (C (R := ℝ)) (show 16 * (1 / 16 : ℝ) = 1 by norm_num)
    have hnum : 3 * N = X * (3 + X) := by
      dsimp [N]
      linear_combination X ^ 2 * h3
    have hden : 3 * quarterTurnDenominator r = (1 - X) * (3 + X ^ 2) := by
      rw [quarterTurnDenominator, hr]
      linear_combination (1 - X) * X ^ 2 * h3
    refine ⟨C (1 / 16) * (11 - 4 * X + 5 * X ^ 2), C (1 / 16) * (16 + 5 * X), ?_⟩
    apply mul_left_cancel₀ (show (3 : ℝ[X]) ≠ 0 by norm_num)
    calc
      _ = C (1 / 16) * ((11 - 4 * X + 5 * X ^ 2) * (3 * N) +
          (16 + 5 * X) * (3 * quarterTurnDenominator r)) := by ring
      _ = C (1 / 16) * 48 := by rw [hnum, hden]; ring
      _ = 3 * 1 := by linear_combination 3 * h16
  · ext k
    simp only [Polynomial.coeff_coe, coeff_series_denominator]
    obtain ⟨h0, h1, h2, _, _⟩ := signal_initial r 1 (-1) 0
    have hh : Rec3 r h := signal_rec3 r 1 (-1) 0
    obtain _ | _ | _ | k := k
    · norm_num [h,N,h0,coeff_add,coeff_C_mul_X_pow]
    · norm_num [h,N,h0,h1,coeff_add,coeff_C_mul_X_pow,Polynomial.coeff_X]
    · norm_num [h,N,h0,h1,h2,hr,coeff_add,coeff_C_mul_X_pow,Polynomial.coeff_X]
    · change _ = N.coeff (k+3)
      have hN : N.natDegree ≤ 2 := by
        exact natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_X_pow_le _ _)
      rw [coeff_eq_zero_of_natDegree_lt (show N.natDegree < k+3 by omega),
        if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show k + 3 - 1 = k+2 by omega, show k + 3 - 2 = k+1 by omega,
        show k + 3 - 3 = k by omega]
      linarith [hh k]


end PositiveRealizationOrder
