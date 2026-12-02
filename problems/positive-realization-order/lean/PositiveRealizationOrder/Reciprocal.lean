import PositiveRealizationOrder.ReducedDenominator
import Mathlib.Algebra.Polynomial.Reverse

/-! # Original Laurent denominators and reciprocal moment series -/

namespace PositiveRealizationOrder

open Polynomial

/-- The original monic denominator in the transfer variable (z). -/
noncomputable def quarterTurnLaurentDenominator (r : ℝ) : ℝ[X] :=
  (X - 1) * (X ^ 2 + C (r ^ 2))

/-- A strictly proper transfer with original reduced denominator (p_r).
For (t=1/z), the transfer is (t) times the moment series. Reflecting the numerator
with width two and the denominator with width three gives the normalized series identity. -/
def HasReducedQuarterTurnLaurentDenominator (r : ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ N : ℝ[X], N.natDegree ≤ 2 ∧ IsCoprime N (quarterTurnLaurentDenominator r) ∧
    ((quarterTurnLaurentDenominator r).reflect 3 : PowerSeries ℝ) * PowerSeries.mk h =
      (N.reflect 2 : PowerSeries ℝ)

private theorem coprime_X_of_coeff_zero_ne {K : Type*} [Field K] {Q : K[X]}
    (hQ : Q.coeff 0 ≠ 0) : IsCoprime X Q := by
  let c := Q.coeff 0
  have hdiv : X ∣ Q - C c := Polynomial.X_dvd_iff.mpr (by simp [c])
  obtain ⟨T, hT⟩ := hdiv
  have hQ' : Q = X * T + C c := sub_eq_iff_eq_add.mp hT
  have hC : C c⁻¹ * C c = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hQ, map_one]
  refine ⟨-(C c⁻¹ * T), C c⁻¹, ?_⟩
  rw [hQ']
  linear_combination hC

/-- Reflecting at fixed degree bounds preserves coprimality if the reflected denominator
has a nonzero constant coefficient. Reflecting a Bézout identity may introduce a power of
(X), which is coprime to that denominator. -/
theorem isCoprime_reflect_of_coeff_zero_ne {K : Type*} [Field K] {N Q : K[X]} {n d : ℕ}
    (hN : N.natDegree ≤ n) (hQ : Q.natDegree ≤ d) (h₀ : (Q.reflect d).coeff 0 ≠ 0)
    (h : IsCoprime N Q) : IsCoprime (N.reflect n) (Q.reflect d) := by
  obtain ⟨U, V, hUV⟩ := h
  let k := max (U.natDegree + n) (V.natDegree + d)
  have hk₁ : U.natDegree + n ≤ k := le_max_left _ _
  have hk₂ : V.natDegree + d ≤ k := le_max_right _ _
  have hU : U.natDegree ≤ k - n := by omega
  have hV : V.natDegree ≤ k - d := by omega
  have hu : k - n + n = k := by omega
  have hv : k - d + d = k := by omega
  have hbez :
      U.reflect (k - n) * N.reflect n + V.reflect (k - d) * Q.reflect d = X ^ k := by
    rw [← Polynomial.reflect_mul U N hU hN, ← Polynomial.reflect_mul V Q hV hQ,
      hu, hv, ← Polynomial.reflect_add, hUV, Polynomial.reflect_one]
  have hc : IsCoprime (X : K[X]) (Q.reflect d) := coprime_X_of_coeff_zero_ne h₀
  have hp (j : ℕ) : IsCoprime ((X : K[X]) ^ j) (Q.reflect d) := by
    induction j with
    | zero => simpa only [pow_zero] using isCoprime_one_left
    | succ j ih => rw [pow_succ]; exact ih.mul_left hc
  have hcop :
      IsCoprime (U.reflect (k - n) * N.reflect n) (Q.reflect d) := by
    apply IsCoprime.of_add_mul_right_left (z := V.reflect (k-d))
    rw [hbez]
    exact hp k
  exact hcop.of_mul_left_right

private theorem natDegree_X_sub_one_le : ((X : ℝ[X]) - 1).natDegree ≤ 1 := by
  rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]

private theorem natDegree_quarterTurnQuadratic_le (r : ℝ) :
    ((X : ℝ[X]) ^ 2 + C (r ^ 2)).natDegree ≤ 2 :=
  Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le 2) (by simp)

private theorem quarterTurnLaurentDenominator_natDegree_le (r : ℝ) :
    (quarterTurnLaurentDenominator r).natDegree ≤ 3 :=
  Polynomial.natDegree_mul_le_of_le natDegree_X_sub_one_le (natDegree_quarterTurnQuadratic_le r)

theorem reflect_quarterTurnLaurentDenominator (r : ℝ) :
    (quarterTurnLaurentDenominator r).reflect 3 = quarterTurnDenominator r := by
  rw [quarterTurnLaurentDenominator, show 3 = 1 + 2 by decide,
    Polynomial.reflect_mul _ _ natDegree_X_sub_one_le (natDegree_quarterTurnQuadratic_le r),
    quarterTurnDenominator]
  rw [reflect_sub, reflect_add, reflect_one, reflect_one_X, reflect_monomial, reflect_C]
  simp [show Polynomial.revAt 2 2 = 0 from Polynomial.revAt_le (le_rfl : 2 ≤ 2)]

private theorem quarterTurnDenominator_coeff_zero (r : ℝ) :
    (quarterTurnDenominator r).coeff 0 = 1 := by
  simp [quarterTurnDenominator, Polynomial.coeff_zero_eq_eval_zero]

private theorem quarterTurnLaurentDenominator_coeff_zero (r : ℝ) :
    (quarterTurnLaurentDenominator r).coeff 0 = -(r ^ 2) := by
  simp [quarterTurnLaurentDenominator, Polynomial.coeff_zero_eq_eval_zero]

theorem reducedLaurentDenominator_iff_reciprocal {r : ℝ} {h : ℕ → ℝ} (hr : r ≠ 0) :
    HasReducedQuarterTurnLaurentDenominator r h ↔ HasReducedQuarterTurnDenominator r h := by
  constructor
  · rintro ⟨N, hN, hc, heq⟩
    have hcop := isCoprime_reflect_of_coeff_zero_ne hN
      (quarterTurnLaurentDenominator_natDegree_le r)
      (by rw [reflect_quarterTurnLaurentDenominator, quarterTurnDenominator_coeff_zero]; norm_num)
      hc
    exact ⟨N.reflect 2, Polynomial.natDegree_reflect_le.trans (max_le le_rfl hN),
      reflect_quarterTurnLaurentDenominator r ▸ hcop,
      reflect_quarterTurnLaurentDenominator r ▸ heq⟩
  · rintro ⟨N, hN, hc, heq⟩
    have hd : (quarterTurnDenominator r).natDegree ≤ 3 := by
      rw [← reflect_quarterTurnLaurentDenominator]
      exact Polynomial.natDegree_reflect_le.trans
        (max_le le_rfl (quarterTurnLaurentDenominator_natDegree_le r))
    have hreflect : (quarterTurnDenominator r).reflect 3 = quarterTurnLaurentDenominator r := by
      rw [← reflect_quarterTurnLaurentDenominator, reflect_reflect]
    have hcop := isCoprime_reflect_of_coeff_zero_ne hN hd
      (by rw [hreflect, quarterTurnLaurentDenominator_coeff_zero]
          exact neg_ne_zero.mpr (pow_ne_zero 2 hr)) hc
    refine ⟨N.reflect 2, Polynomial.natDegree_reflect_le.trans (max_le le_rfl hN),
      hreflect ▸ hcop, ?_⟩
    rw [reflect_reflect, reflect_quarterTurnLaurentDenominator]
    exact heq

/-- The boundary criterion from the original reduced denominator in the transfer variable. -/
theorem boundary_order_three_iff_of_laurent_denominator {r : ℝ} {h : ℕ → ℝ}
    (hr : r ^ 2 = 1 / 3) (hd : HasReducedQuarterTurnLaurentDenominator r h) :
    HasPositiveOrder h 3 ↔ ∀ i, 0 ≤ boundaryMoments h i := by
  have h₀ : r ≠ 0 := by intro heq; norm_num [heq] at hr
  exact boundary_order_three_iff_of_reduced_denominator hr
    ((reducedLaurentDenominator_iff_reciprocal h₀).mp hd)

theorem reducedQuarterTurnLaurentDenominator_boundary_example :
    ∃ (r : ℝ) (h : ℕ → ℝ), r ^ 2 = 1 / 3 ∧ HasReducedQuarterTurnLaurentDenominator r h := by
  obtain ⟨r, h, hr, hd⟩ := reducedQuarterTurnDenominator_boundary_example
  have h₀ : r ≠ 0 := by intro heq; norm_num [heq] at hr
  exact ⟨r, h, hr, (reducedLaurentDenominator_iff_reciprocal h₀).mpr hd⟩

end PositiveRealizationOrder
