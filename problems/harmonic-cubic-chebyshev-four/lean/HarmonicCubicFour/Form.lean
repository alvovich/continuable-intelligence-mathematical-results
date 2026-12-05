import HarmonicCubicFour.Statement

set_option autoImplicit false

/-!
# Orthogonal changes of variables and the explicit form of a harmonic cubic
-/

namespace HarmonicCubicFour

open MvPolynomial

section Change

variable {n : ℕ}

/-- The matrix of a linear isometry. -/
noncomputable def ent (A : Space n ≃ₗᵢ[ℝ] Space n) (i j : Fin n) : ℝ :=
  A (EuclideanSpace.single j 1) i

theorem apply_eq_sum (A : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) (i : Fin n) :
    A x i = ∑ j, ent A i j * x j := by
  have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp [ent, mul_comm]

theorem ent_orthogonal (A : Space n ≃ₗᵢ[ℝ] Space n) (i k : Fin n) :
    ∑ j, ent A i j * ent A k j = if i = k then 1 else 0 := by
  have h1 : ∀ i j, ent A i j = A.symm (EuclideanSpace.single i 1) j := fun i j => by
    have h := A.inner_map_map (A.symm (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa [ent, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  have h2 := A.symm.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k 1)
  simp only [h1]
  rw [PiLp.inner_apply] at h2
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply] at h2
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The change of variables. -/
noncomputable def change (A : Space n ≃ₗᵢ[ℝ] Space n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ := aeval (fun i => ∑ j, C (ent A i j) * X j) p

theorem val_change (A : Space n ≃ₗᵢ[ℝ] Space n) (p : MvPolynomial (Fin n) ℝ) (x : Space n) :
    val (change A p) x = val p (A x) := by
  rw [val, change, val, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  ext i
  simp [apply_eq_sum A x i]

theorem isHomogeneous_change (A : Space n ≃ₗᵢ[ℝ] Space n) {p : MvPolynomial (Fin n) ℝ} {m : ℕ}
    (hp : p.IsHomogeneous m) : (change A p).IsHomogeneous m := by
  have h := hp.aeval (fun i => ∑ j, C (ent A i j) * X j) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_C (Fin n) (ent A i j)).mul (isHomogeneous_X ℝ j)
  rwa [one_mul] at h

theorem pderiv_change (A : Space n ≃ₗᵢ[ℝ] Space n) (j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv j (change A p) = ∑ i, C (ent A i j) * change A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [change]
  | add p q hp hq =>
    simp only [change, map_add] at hp hq ⊢
    rw [hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  | mul_X p k hp =>
    have hX : pderiv j (∑ l, C (ent A k l) * X l : MvPolynomial (Fin n) ℝ) = C (ent A k j) := by
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [pderiv_X_of_ne hl]
      · simp
    simp only [change, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add] at hp ⊢
    rw [hp, hX]
    have hk : ∀ i, (aeval fun i => ∑ j, C (ent A i j) * X j)
        (pderiv i (X k : MvPolynomial (Fin n) ℝ)) =
          if i = k then (1 : MvPolynomial (Fin n) ℝ) else 0 := fun i => by
      rw [pderiv_X, Pi.single_apply]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    simp only [hk]
    rw [Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem laplacian_change (A : Space n ≃ₗᵢ[ℝ] Space n) (p : MvPolynomial (Fin n) ℝ) :
    laplacian (change A p) = change A (laplacian p) := by
  have h1 : ∀ j, pderiv j (pderiv j (change A p)) =
      ∑ i, ∑ k, C (ent A i j * ent A k j) * change A (pderiv k (pderiv i p)) := fun j => by
    rw [pderiv_change, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_C_mul, pderiv_change, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [C_mul]; ring
  rw [laplacian]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ j, ∑ k, C (ent A i j * ent A k j) * change A (pderiv k (pderiv i p)) =
      change A (pderiv i (pderiv i p)) := fun i => by
    rw [Finset.sum_comm]
    have h3 : ∀ k, ∑ j, C (ent A i j * ent A k j) * change A (pderiv k (pderiv i p)) =
        (if i = k then 1 else 0) * change A (pderiv k (pderiv i p)) := fun k => by
      rw [← Finset.sum_mul, ← map_sum, ent_orthogonal]
      split_ifs <;> simp
    simp only [h3]
    simp
  simp only [h2]
  rw [laplacian, change, map_sum]
  rfl

theorem isHarmonicCubic_change (A : Space n ≃ₗᵢ[ℝ] Space n) {p : MvPolynomial (Fin n) ℝ}
    (hp : IsHarmonicCubic p) : IsHarmonicCubic (change A p) :=
  ⟨isHomogeneous_change A hp.1, by rw [laplacian_change, hp.2]; simp [change]⟩

/-- A polynomial that vanishes as a function is zero. -/
theorem eq_zero_of_val {p : MvPolynomial (Fin n) ℝ} (h : ∀ x : Space n, val p x = 0) : p = 0 := by
  refine MvPolynomial.funext fun x => ?_
  have := h (WithLp.toLp 2 x)
  simpa [val] using this

theorem val_smul {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 3) (r : ℝ) (x : Space n) :
    val p (r • x) = r ^ 3 * val p x := by
  rw [val, val, eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = 3 := by
    have h := hp (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  have : ∏ i, (r • x) i ^ d i = r ^ 3 * ∏ i, x i ^ d i := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [this]
  ring

theorem continuous_val (p : MvPolynomial (Fin n) ℝ) : Continuous (val p) := by
  have := MvPolynomial.continuous_eval p
  exact this.comp (by fun_prop)

end Change

section Three

/-- The general ternary cubic. -/
noncomputable def cubic (a : Fin 10 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (a 0) * X 0 ^ 3 + C (a 1) * (X 0 ^ 2 * X 1) + C (a 2) * (X 0 ^ 2 * X 2) +
    C (a 3) * (X 0 * X 1 ^ 2) + C (a 4) * (X 0 * X 1 * X 2) + C (a 5) * (X 0 * X 2 ^ 2) +
    C (a 6) * X 1 ^ 3 + C (a 7) * (X 1 ^ 2 * X 2) + C (a 8) * (X 1 * X 2 ^ 2) + C (a 9) * X 2 ^ 3

theorem cubic_add (a b : Fin 10 → ℝ) : cubic (a + b) = cubic a + cubic b := by
  simp only [cubic, Pi.add_apply, C_add]
  ring

theorem cubic_single (i : Fin 10) (c : ℝ) : cubic (Pi.single i c) =
    C c * ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 ^ 2 * X 2, X 0 * X 1 ^ 2, X 0 * X 1 * X 2, X 0 * X 2 ^ 2,
      X 1 ^ 3, X 1 ^ 2 * X 2, X 1 * X 2 ^ 2, X 2 ^ 3] i := by
  fin_cases i <;> simp [cubic]

theorem monomial_three (d : Fin 3 →₀ ℕ) (c : ℝ) :
    monomial d c = C c * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]

/-- Every homogeneous ternary cubic has the general form. -/
theorem exists_cubic {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 3) :
    ∃ a, p = cubic a := by
  have key : ∀ d ∈ p.support, ∃ a, monomial d (coeff d p) = cubic a := by
    intro d hd
    have hdeg : d 0 + d 1 + d 2 = 3 := by
      have h := hp (mem_support_iff.1 hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
      simpa using h
    rw [monomial_three]
    generalize coeff d p = c
    generalize d 0 = i at *
    generalize d 1 = j at *
    have hd2 : d 2 = 3 - i - j := by omega
    rw [hd2]
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 - i := by omega
    interval_cases i <;> interval_cases j
    · exact ⟨Pi.single 9 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 8 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 7 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 6 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 5 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 4 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 3 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 2 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 1 c, by rw [cubic_single]; simp⟩
    · exact ⟨Pi.single 0 c, by rw [cubic_single]; simp⟩
  rw [as_sum p]
  refine Finset.sum_induction _ (fun q => ∃ a, q = cubic a) ?_ ?_ key
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (cubic_add a b).symm⟩
  · exact ⟨0, by simp [cubic]⟩

theorem val_cubic (a : Fin 10 → ℝ) (x : Space 3) :
    val (cubic a) x = a 0 * x 0 ^ 3 + a 1 * (x 0 ^ 2 * x 1) + a 2 * (x 0 ^ 2 * x 2) +
      a 3 * (x 0 * x 1 ^ 2) + a 4 * (x 0 * x 1 * x 2) + a 5 * (x 0 * x 2 ^ 2) +
      a 6 * x 1 ^ 3 + a 7 * (x 1 ^ 2 * x 2) + a 8 * (x 1 * x 2 ^ 2) + a 9 * x 2 ^ 3 := by
  simp [val, cubic]

/-- The Laplacian of a ternary cubic. -/
theorem laplacian_cubic (a : Fin 10 → ℝ) : laplacian (cubic a) =
    C (6 * a 0 + 2 * a 3 + 2 * a 5) * X 0 + C (2 * a 1 + 6 * a 6 + 2 * a 8) * X 1 +
      C (2 * a 2 + 2 * a 7 + 6 * a 9) * X 2 := by
  have h01 : pderiv (0 : Fin 3) (X 1 : MvPolynomial (Fin 3) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have h02 : pderiv (0 : Fin 3) (X 2 : MvPolynomial (Fin 3) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have h10 : pderiv (1 : Fin 3) (X 0 : MvPolynomial (Fin 3) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have h12 : pderiv (1 : Fin 3) (X 2 : MvPolynomial (Fin 3) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have h20 : pderiv (2 : Fin 3) (X 0 : MvPolynomial (Fin 3) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have h21 : pderiv (2 : Fin 3) (X 1 : MvPolynomial (Fin 3) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have d1 : ∀ i : Fin 3, pderiv i (1 : MvPolynomial (Fin 3) ℝ) = 0 := fun i =>
    (pderiv i).map_one_eq_zero
  have d2 : ∀ i : Fin 3, pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun i => by
    have := (pderiv (R := ℝ) i).map_natCast 2
    simpa using this
  have d3 : ∀ i : Fin 3, pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := fun i => by
    have := (pderiv (R := ℝ) i).map_natCast 3
    simpa using this
  have c2 : (C 2 : MvPolynomial (Fin 3) ℝ) = 2 := map_ofNat C 2
  have c6 : (C 6 : MvPolynomial (Fin 3) ℝ) = 6 := map_ofNat C 6
  simp only [laplacian, cubic, Fin.sum_univ_three, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X_self, h01, h02, h10, h12, h20, h21, pderiv_C, smul_eq_mul,
    nsmul_eq_mul, C_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    map_zero, Nat.cast_ofNat, d1, d2, d3, c2, c6, Nat.add_one_sub_one, pow_one]
  ring

end Three

end HarmonicCubicFour
