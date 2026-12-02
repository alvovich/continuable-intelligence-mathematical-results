import SparseMomentExtension.MonomialRay

/-!
# Binomial relations of the actual projective monomial lift
-/

open MvPolynomial Set

namespace SparseMomentExtension

section

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ]

/-- A homogeneous product of the retained coordinate variables. -/
noncomputable def coordinateMonomial (K : Type*) [CommSemiring K] (u : ι → ℕ) :
    MvPolynomial (ι ⊕ τ) K :=
  ∏ i, (X (.inl i)) ^ u i

omit [Fintype ι] in
private theorem coordinateMonomial_homogeneous_finset (K : Type*) [CommSemiring K]
    (u : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, (X (R := K) (Sum.inl (β := τ) i)) ^ u i).IsHomogeneous
      (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomogeneous_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (by simpa using (isHomogeneous_X K (Sum.inl i)).pow (u i) :
      ((X (R := K) (Sum.inl i : ι ⊕ τ)) ^ u i).IsHomogeneous (u i)).mul ih

theorem coordinateMonomial_homogeneous (K : Type*) [CommSemiring K] (u : ι → ℕ) :
    (coordinateMonomial (τ := τ) K u).IsHomogeneous (∑ i, u i) :=
  coordinateMonomial_homogeneous_finset K u Finset.univ

theorem coordinateMonomial_eval {K : Type*} [CommSemiring K]
    (u : ι → ℕ) (p : (ι ⊕ τ) → K) :
    eval p (coordinateMonomial K u) = ∏ i, p (.inl i) ^ u i := by
  simp [coordinateMonomial]

/-- Compute both the projective scalar exponent and input exponents under evaluation. -/
theorem coordinateMonomial_eval_generator {K : Type*} [Field K] (a : ι → κ → ℕ)
    (u : ι → ℕ) (p : (ι ⊕ τ) → K) (x : κ → K) (c : K)
    (hp : ∀ i : ι, p (.inl i) = c * evalPowers a x i) :
    eval p (coordinateMonomial K u) = c ^ (∑ i, u i) *
      (∏ j, x j ^ (∑ i, a i j * u i)) := by
  rw [coordinateMonomial_eval]
  simp_rw [hp, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  unfold evalPowers
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

/-- Every relation between equal-degree exponent sums persists on real representatives
of the complex projective prefix variety. -/
theorem binomial_relation_on_realProjectiveCone
    (a : ι → κ → ℕ) {p : (ι ⊕ τ) → ℝ}
    (hp : p ∈ realProjectiveCone (projectiveGenerators a))
    (u v : ι → ℕ) (hdegree : (∑ i, u i) = ∑ i, v i)
    (hrelation : ∀ j, (∑ i, a i j * u i) = ∑ i, a i j * v i) :
    (∏ i, p (.inl i) ^ u i) = ∏ i, p (.inl i) ^ v i := by
  have heval := eval_eq_of_homogeneous_equality hp (coordinateMonomial_homogeneous ℂ u)
    (hdegree ▸ coordinateMonomial_homogeneous ℂ v) (fun q hq => by
      obtain ⟨x, c, _, hq⟩ := hq
      rw [coordinateMonomial_eval_generator a u q x c hq,
        coordinateMonomial_eval_generator a v q x c hq, hdegree]
      simp_rw [hrelation])
  rw [coordinateMonomial_eval, coordinateMonomial_eval] at heval
  exact Complex.ofReal_injective
    (by simpa only [Complex.ofReal_prod, Complex.ofReal_pow] using heval)

/-- The support of a real projective point is closed under both sides of every homogeneous
binomial relation. This is the support test used in the exposed-face argument. -/
theorem support_closed_under_binomial
    (a : ι → κ → ℕ) {p : (ι ⊕ τ) → ℝ}
    (hp : p ∈ realProjectiveCone (projectiveGenerators a))
    (u v : ι → ℕ) (hdegree : (∑ i, u i) = ∑ i, v i)
    (hrelation : ∀ j, (∑ i, a i j * u i) = ∑ i, a i j * v i)
    (hsupport : ∀ i, u i ≠ 0 → p (.inl i) ≠ 0) :
    ∀ i, v i ≠ 0 → p (.inl i) ≠ 0 := by
  classical
  have hn : (∏ i, p (.inl i) ^ u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => by
      by_cases hu : u i = 0
      · simp [hu]
      · exact pow_ne_zero _ (hsupport i hu))
  rw [binomial_relation_on_realProjectiveCone a hp u v hdegree hrelation] at hn
  intro i hi hzero
  exact (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)) (by rw [hzero, zero_pow hi])

end

end SparseMomentExtension
