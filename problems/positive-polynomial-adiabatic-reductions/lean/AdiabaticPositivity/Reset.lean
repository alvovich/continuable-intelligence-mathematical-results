import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AdiabaticPositivity

open Matrix Polynomial
open scoped ComplexOrder

/-- The trace-one reset state with a single off-diagonal power and a diagonal correction. -/
noncomputable def resetState (p q : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(1 - 2 * t ^ q : ℝ), ↑(t ^ p : ℝ); ↑(t ^ p : ℝ), ↑(2 * t ^ q : ℝ)]

theorem reset_trace (p q : ℕ) (t : ℝ) : (resetState p q t).trace = 1 := by
  simp [resetState, trace_fin_two_of]

/-- An explicit rank-one decomposition of a real symmetric 2-by-2 matrix. -/
theorem two_by_two_psd {a b d : ℝ} (ha : 0 < a) (hdet : 0 ≤ a * d - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hss : s ^ 2 = a := Real.sq_sqrt ha.le
  have hdiv : (b / s) * s = b := div_mul_cancel₀ _ hs.ne'
  have hbb : (b / s) * (b / s) = b ^ 2 / a := by
    rw [← pow_two, div_pow, hss]
  have hrem : 0 ≤ d - b ^ 2 / a := by
    rw [sub_nonneg, div_le_iff₀ ha]
    linarith
  let v : Fin 2 → ℂ := ![(s : ℂ), (b / s : ℝ)]
  let w : Fin 2 → ℂ := ![0, (d - b ^ 2 / a : ℝ)]
  have hw : 0 ≤ w := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [w]
    · intro i
      rw [Subsingleton.elim i 0]
      change 0 ≤ ((d - b ^ 2 / a : ℝ) : ℂ)
      exact_mod_cast hrem
  have h := (posSemidef_vecMulVec_self_star v).add (PosSemidef.diagonal hw)
  have he : vecMulVec v (star v) + diagonal w =
      !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] := by
    rw [Matrix.eta_fin_two (vecMulVec v (star v) + diagonal w)]
    have h₀ : (↑s : ℂ) ^ 2 = ↑a := by exact_mod_cast hss
    have h₁ : (↑b : ℂ) / ↑s * ↑s = ↑b := by exact_mod_cast hdiv
    have h₂ : ((↑b : ℂ) / ↑s) ^ 2 = (↑b : ℂ) ^ 2 / ↑a := by
      exact_mod_cast (show (b / s) ^ 2 = b ^ 2 / a by rwa [pow_two])
    simp [v, w, Matrix.vecMulVec, ← pow_two, h₀, mul_comm (↑s : ℂ), h₁, h₂]
  rwa [he] at h

/-- Both the exact reset and the degree-(p+1) representative are positive. -/
theorem reset_psd {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ 2 * p)
    {t : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1 / 2) : (resetState p q t).PosSemidef := by
  have ht₁ : t ≤ 1 := by linarith
  have htq : t ^ q ≤ 1 / 4 := by
    have ht₂ := pow_le_pow_left₀ ht hhalf 2
    have hh := pow_le_pow_of_le_one ht ht₁ hq
    linarith
  have htp : t ^ (2 * p) ≤ t ^ q := pow_le_pow_of_le_one ht ht₁ hqp
  have hsq : (t ^ p) ^ 2 = t ^ (2 * p) := by rw [← pow_mul, Nat.mul_comm]
  apply two_by_two_psd
  · linarith
  · rw [hsq]
    have hm := mul_nonneg (sub_nonneg.mpr (show 4 * t ^ q ≤ 1 by linarith))
      (pow_nonneg ht q)
    nlinarith only [hm, htp]

theorem exact_reset_psd {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1 / 2) :
    (resetState p (2 * p) t).PosSemidef :=
  reset_psd (by omega) le_rfl ht hhalf

theorem degree_succ_reset_psd {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t)
    (hhalf : t ≤ 1 / 2) : (resetState p (p + 1) t).PosSemidef :=
  reset_psd (by omega) (by omega) ht hhalf

/-- The uniquely forced degree-p truncation has a negative determinant for every t > 0. -/
theorem truncation_not_psd (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ¬ (!![1, (↑(t ^ p : ℝ) : ℂ); ↑(t ^ p : ℝ), 0] :
      Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  intro h
  have hdet := h.det_nonneg
  rw [Matrix.det_fin_two_of] at hdet
  have hneg : 0 ≤ -(t ^ p * t ^ p) := by
    have hc : 0 ≤ ((-(t ^ p * t ^ p) : ℝ) : ℂ) := by simpa using hdet
    exact_mod_cast hc
  exact (not_le_of_gt (neg_neg_of_pos (mul_pos (pow_pos ht p) (pow_pos ht p)))) hneg

/-- If a correction begins above p, its diagonal coefficients are invisible through p. -/
theorem reset_diagonal_coeff_eq {p q : ℕ} (hpq : p < q) {k : ℕ} (hk : k ≤ p) :
    ((1 : ℝ[X]) - 2 * X ^ q).coeff k = (1 : ℝ[X]).coeff k ∧
      ((2 : ℝ[X]) * X ^ q).coeff k = 0 := by
  have hz : ((2 : ℝ[X]) * X ^ q).coeff k = 0 := by
    rw [show (2 : ℝ[X]) = C 2 by exact (map_ofNat C 2).symm, coeff_C_mul_X_pow, if_neg (by omega)]
  simp [hz]

theorem polynomial_eq_of_jet {p : ℕ} {F G : ℂ[X]}
    (hF : F.natDegree ≤ p) (hG : G.natDegree ≤ p)
    (h : ∀ k ≤ p, F.coeff k = G.coeff k) : F = G := by
  ext k
  by_cases hk : k ≤ p
  · exact h k hk
  · have hkp : p < k := Nat.lt_of_not_ge hk
    rw [coeff_eq_zero_of_natDegree_lt (hF.trans_lt hkp),
      coeff_eq_zero_of_natDegree_lt (hG.trans_lt hkp)]

/-- Any degree-p injection state with the forced reset jet is the nonpositive truncation. -/
theorem forced_reset_truncation (p : ℕ) (F : Matrix (Fin 2) (Fin 2) ℂ[X])
    (hF : ∀ i j, (F i j).natDegree ≤ p)
    (h : ∀ i j k, k ≤ p → (F i j).coeff k =
      ((!![1, Polynomial.X ^ p; Polynomial.X ^ p, 0] :
        Matrix (Fin 2) (Fin 2) ℂ[X]) i j).coeff k) {t : ℝ} (ht : 0 < t) :
    ¬ (F.map (Polynomial.eval (t : ℂ))).PosSemidef := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ[X] := !![1, Polynomial.X ^ p; Polynomial.X ^ p, 0]
  have hQ (i j : Fin 2) : (Q i j).natDegree ≤ p := by
    have hrow (v : Fin 2 → ℂ[X]) (ha : (v 0).natDegree ≤ p) (hb : (v 1).natDegree ≤ p)
        (i : Fin 2) : (v i).natDegree ≤ p := by
      refine Fin.cases ha (fun j => ?_) i
      rw [Subsingleton.elim j 0]
      exact hb
    exact hrow (fun i => Q i j) (hrow _ (by simp [Q]) (by simp [Q]) j)
      (hrow _ (by simp [Q]) (by simp [Q]) j) i
  have he : F = Q := Matrix.ext fun i j => polynomial_eq_of_jet (hF i j) (hQ i j) (h i j)
  rw [he]
  rw [Matrix.eta_fin_two (Q.map (Polynomial.eval (t : ℂ)))]
  simpa [Q, Matrix.map_apply] using truncation_not_psd p ht

/-- A trace-preserving injection into a reset has residual equal to state minus injection. -/
theorem reset_residual (T X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.trace = 1) :
    X.trace • T - X = T - X := by rw [hX, one_smul]

end AdiabaticPositivity
