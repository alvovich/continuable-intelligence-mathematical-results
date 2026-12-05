import HarmonicCubicFour.Invariance3

set_option autoImplicit false

/-!
# Cubic forms in four variables: coefficients, the Laplacian and the mean of the square
-/

namespace HarmonicCubicFour

open MvPolynomial MeasureTheory

/-- The general quaternary cubic. -/
noncomputable def quart (a : Fin 20 → ℝ) : MvPolynomial (Fin 4) ℝ :=
  C (a 0) * X 0 ^ 3 + C (a 1) * (X 0 ^ 2 * X 1) + C (a 2) * (X 0 ^ 2 * X 2) +
    C (a 3) * (X 0 ^ 2 * X 3) + C (a 4) * (X 0 * X 1 ^ 2) + C (a 5) * (X 0 * X 1 * X 2) +
    C (a 6) * (X 0 * X 1 * X 3) + C (a 7) * (X 0 * X 2 ^ 2) + C (a 8) * (X 0 * X 2 * X 3) +
    C (a 9) * (X 0 * X 3 ^ 2) + C (a 10) * X 1 ^ 3 + C (a 11) * (X 1 ^ 2 * X 2) +
    C (a 12) * (X 1 ^ 2 * X 3) + C (a 13) * (X 1 * X 2 ^ 2) + C (a 14) * (X 1 * X 2 * X 3) +
    C (a 15) * (X 1 * X 3 ^ 2) + C (a 16) * X 2 ^ 3 + C (a 17) * (X 2 ^ 2 * X 3) +
    C (a 18) * (X 2 * X 3 ^ 2) + C (a 19) * X 3 ^ 3

/-- The values of the general quaternary cubic. -/
def qv (a : Fin 20 → ℝ) (x y z u : ℝ) : ℝ :=
  a 0 * x ^ 3 + a 1 * (x ^ 2 * y) + a 2 * (x ^ 2 * z) + a 3 * (x ^ 2 * u) + a 4 * (x * y ^ 2) +
    a 5 * (x * y * z) + a 6 * (x * y * u) + a 7 * (x * z ^ 2) + a 8 * (x * z * u) +
    a 9 * (x * u ^ 2) + a 10 * y ^ 3 + a 11 * (y ^ 2 * z) + a 12 * (y ^ 2 * u) +
    a 13 * (y * z ^ 2) + a 14 * (y * z * u) + a 15 * (y * u ^ 2) + a 16 * z ^ 3 +
    a 17 * (z ^ 2 * u) + a 18 * (z * u ^ 2) + a 19 * u ^ 3

theorem val_quart (a : Fin 20 → ℝ) (x : Space 4) :
    val (quart a) x = qv a (x 0) (x 1) (x 2) (x 3) := by
  simp [val, quart, qv]

theorem quart_add (a b : Fin 20 → ℝ) : quart (a + b) = quart a + quart b := by
  simp only [quart, Pi.add_apply, C_add]
  ring

theorem quart_single (i : Fin 20) (c : ℝ) : quart (Pi.single i c) =
    C c * ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 ^ 2 * X 2, X 0 ^ 2 * X 3, X 0 * X 1 ^ 2, X 0 * X 1 * X 2,
      X 0 * X 1 * X 3, X 0 * X 2 ^ 2, X 0 * X 2 * X 3, X 0 * X 3 ^ 2, X 1 ^ 3, X 1 ^ 2 * X 2,
      X 1 ^ 2 * X 3, X 1 * X 2 ^ 2, X 1 * X 2 * X 3, X 1 * X 3 ^ 2, X 2 ^ 3, X 2 ^ 2 * X 3,
      X 2 * X 3 ^ 2, X 3 ^ 3] i := by
  fin_cases i <;> simp [quart]

theorem monomial_four (d : Fin 4 →₀ ℕ) (c : ℝ) :
    monomial d c = C c * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]

/-- Every homogeneous quaternary cubic has the general form. -/
theorem exists_quart {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 3) :
    ∃ a, p = quart a := by
  have key : ∀ d ∈ p.support, ∃ a, monomial d (coeff d p) = quart a := by
    intro d hd
    have hdeg : d 0 + d 1 + d 2 + d 3 = 3 := by
      have h := hp (mem_support_iff.1 hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at h
      simpa using h
    rw [monomial_four]
    generalize coeff d p = c
    generalize d 0 = i at *
    generalize d 1 = j at *
    generalize d 2 = k at *
    have hd3 : d 3 = 3 - i - j - k := by omega
    rw [hd3]
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 - i := by omega
    have hk : k ≤ 3 - i - j := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k
    · exact ⟨Pi.single 19 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 18 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 17 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 16 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 15 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 14 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 13 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 12 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 11 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 10 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 9 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 8 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 7 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 6 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 5 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 4 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 3 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 2 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 1 c, by rw [quart_single]; simp⟩
    · exact ⟨Pi.single 0 c, by rw [quart_single]; simp⟩
  rw [as_sum p]
  refine Finset.sum_induction _ (fun q => ∃ a, q = quart a) ?_ ?_ key
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (quart_add a b).symm⟩
  · exact ⟨0, by simp [quart]⟩

/-- The Laplacian of a quaternary cubic. -/
theorem laplacian_quart (a : Fin 20 → ℝ) : laplacian (quart a) =
    C (6 * a 0 + 2 * a 4 + 2 * a 7 + 2 * a 9) * X 0 +
      C (2 * a 1 + 6 * a 10 + 2 * a 13 + 2 * a 15) * X 1 +
      C (2 * a 2 + 2 * a 11 + 6 * a 16 + 2 * a 18) * X 2 +
      C (2 * a 3 + 2 * a 12 + 2 * a 17 + 6 * a 19) * X 3 := by
  have h : ∀ i j : Fin 4, pderiv i (X j : MvPolynomial (Fin 4) ℝ) = if i = j then 1 else 0 :=
    fun i j => by rw [pderiv_X, Pi.single_apply]; simp only [eq_comm]
  have d1 : ∀ i : Fin 4, pderiv i (1 : MvPolynomial (Fin 4) ℝ) = 0 := fun i =>
    (pderiv i).map_one_eq_zero
  have d2 : ∀ i : Fin 4, pderiv i (2 : MvPolynomial (Fin 4) ℝ) = 0 := fun i => by
    have := (pderiv (R := ℝ) i).map_natCast 2
    simpa using this
  have d3 : ∀ i : Fin 4, pderiv i (3 : MvPolynomial (Fin 4) ℝ) = 0 := fun i => by
    have := (pderiv (R := ℝ) i).map_natCast 3
    simpa using this
  have c2 : (C 2 : MvPolynomial (Fin 4) ℝ) = 2 := map_ofNat C 2
  have c6 : (C 6 : MvPolynomial (Fin 4) ℝ) = 6 := map_ofNat C 6
  simp only [laplacian, quart, Fin.sum_univ_four, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, h, pderiv_C, smul_eq_mul, nsmul_eq_mul, C_mul, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, map_zero, Nat.cast_ofNat, d1, d2, d3, c2, c6,
    Nat.add_one_sub_one, pow_one, Fin.reduceEq, if_true, if_false]
  ring

/-- The linear relations between the coefficients of a harmonic form. -/
theorem relations {a : Fin 20 → ℝ} (h : laplacian (quart a) = 0) :
    6 * a 0 + 2 * a 4 + 2 * a 7 + 2 * a 9 = 0 ∧ 2 * a 1 + 6 * a 10 + 2 * a 13 + 2 * a 15 = 0 ∧
      2 * a 2 + 2 * a 11 + 6 * a 16 + 2 * a 18 = 0 ∧
      2 * a 3 + 2 * a 12 + 2 * a 17 + 6 * a 19 = 0 := by
  rw [laplacian_quart] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congrArg (eval ![1, 0, 0, 0]) h
  · simpa using congrArg (eval ![0, 1, 0, 0]) h
  · simpa using congrArg (eval ![0, 0, 1, 0]) h
  · simpa using congrArg (eval ![0, 0, 0, 1]) h

end HarmonicCubicFour
