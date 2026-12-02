import SparseMomentExtension.SparseMeasure

/-!
# Moment matrices of the literal projective Gram dual
-/

open MvPolynomial Matrix
open scoped BigOperators

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- Read off the full homogeneous coefficients from a polynomial. -/
noncomputable def formCoefficients (a : κ → ℕ) :
    MvPolynomial κ ℝ →ₗ[ℝ] FormCoords κ (doubledDegree a) where
  toFun f i := coeff i.val f
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

variable (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]

omit [LinearOrder κ] in
theorem fullPolynomial_formCoefficients (f : MvPolynomial κ ℝ)
    (hf : f.IsHomogeneous (doubledDegree a)) :
    fullPolynomial a (formCoefficients a f) = f := by
  have hr : f ∈ (fullPolynomial a).range := by
    rw [fullPolynomial, formCoords_range]
    exact hf
  obtain ⟨c, hc⟩ := hr
  have he : formCoefficients a f = c := by
    ext i
    change coeff i.val f = c i
    rw [← hc]
    exact polynomialOf_coeff (fun j : FormExponent κ (doubledDegree a) ↦ j.val)
      Subtype.val_injective c i
  rw [he, hc]

variable [Fintype (LexMonomialIndex a)]

/-- The exact product moment matrix of a full functional. -/
noncomputable def projectiveMomentMatrix
    (L : FormCoords κ (doubledDegree a) →L[ℝ] ℝ) :
    Matrix (LexMonomialIndex a) (LexMonomialIndex a) ℝ :=
  fun i j ↦ L (formCoefficients a (lexMonomial a i * lexMonomial a j))

omit [Fintype (FormExponent κ (doubledDegree a))] in
private theorem quadratic_monomial_rank_one (x p : LexMonomialIndex a → ℝ) :
    quadraticForm (fun i j ↦ x i * x j) p = (∑ i, x i * p i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  unfold quadraticForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ by ring)

/-- Testing the actual projective Gram dual on each rank-one Gram form gives a
positive semidefinite full moment matrix. -/
theorem projectiveMomentMatrix_posSemidef
    (L : FormCoords κ (doubledDegree a) →L[ℝ] ℝ)
    (hL : ∀ f ∈ fullProjectiveGram a, 0 ≤ L f) :
    (projectiveMomentMatrix a L).PosSemidef := by
  let M := projectiveMomentMatrix a L
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (L (formCoefficients a (lexMonomial a j * lexMonomial a i))) =
      L (formCoefficients a (lexMonomial a i * lexMonomial a j))
    rw [star_trivial, mul_comm]
  · intro x
    let B i j := x i * x j
    let f := gramLinear (lexMonomial a) B
    have hf : f.IsHomogeneous (doubledDegree a) := by
      change f ∈ homogeneousSubmodule κ ℝ (doubledDegree a)
      apply Submodule.sum_mem
      intro i _
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _
        ((lexMonomial_homogeneous a i).mul (lexMonomial_homogeneous a j))
    have hgram : formCoefficients a f ∈ fullProjectiveGram a := by
      refine ⟨B, fun i j ↦ mul_comm (x i) (x j),
        (fullPolynomial_formCoefficients a f hf).symm, fun p _ ↦ ?_⟩
      change 0 ≤ quadraticForm (fun i j ↦ x i * x j) p
      rw [quadratic_monomial_rank_one]
      positivity
    have hp := hL _ hgram
    have hsum : L (formCoefficients a f) =
        ∑ i, ∑ j, (x i * x j) * M i j := by
      simp [f, gramLinear, B, M, projectiveMomentMatrix]
    rw [hsum] at hp
    change 0 ≤ star x ⬝ᵥ (M *ᵥ x)
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
    have he : (∑ i, ∑ j, x i * (M i j * x j)) =
        ∑ i, ∑ j, (x i * x j) * M i j :=
      Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
    rwa [he]

omit [Fintype (LexMonomialIndex a)] in
/-- A full dual's tested value at the retained product of two retained column
coordinates is precisely the corresponding coordinate of its restriction. -/
theorem projectiveMomentMatrix_retained
    [Fintype (ProductExponent a)] (L : FormCoords κ (doubledDegree a) →L[ℝ] ℝ)
    (u v : PrefixExponent a) (d : ProductExponent a)
    (hd : d.val.val = retainedFinsupp a u + retainedFinsupp a v) :
    projectiveMomentMatrix a L (.inl u) (.inl v) =
      restrictProductFunctional a L (sparseBasis a d) := by
  have hp : lexMonomial a (.inl u) * lexMonomial a (.inl v) =
      MvPolynomial.monomial d.val.val 1 := by
    rw [hd]
    change MvPolynomial.monomial (retainedFinsupp a u) (1 : ℝ) *
      MvPolynomial.monomial (retainedFinsupp a v) 1 = _
    rw [monomial_mul, one_mul]
  have hi : formCoefficients a (lexMonomial a (.inl u) * lexMonomial a (.inl v)) =
      includeProductCoords a (sparseBasis a d) := by
    apply polynomialOf_injective
      (exp := fun j : FormExponent κ (doubledDegree a) ↦ j.val) Subtype.val_injective
    change fullPolynomial a _ = fullPolynomial a _
    have hhom := (lexMonomial_homogeneous a (.inl u)).mul
      (lexMonomial_homogeneous a (.inl v))
    rw [fullPolynomial_formCoefficients a _ hhom, fullPolynomial_insert_sparseBasis a d, hp]
  change L (formCoefficients a (lexMonomial a (.inl u) * lexMonomial a (.inl v))) =
    L (includeProductCoords a (sparseBasis a d))
  rw [hi]

end SparseMomentExtension
