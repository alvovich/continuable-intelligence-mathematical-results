import SparseMomentExtension.SphereDual
import SparseMomentExtension.FiniteAtomic

/-!
# The exact positive-measure interpretation of sparse homogeneous moments
-/

open MvPolynomial Set MeasureTheory
open scoped BigOperators ENNReal

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

variable (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)]

/-- Evaluation restricted to the actual retained polynomial products. -/
noncomputable def sparseEvaluation (x : κ → ℝ) : ProductCoords a →L[ℝ] ℝ :=
  restrictProductFunctional a (formEvaluation a x)

theorem sparseEvaluation_apply_formula (x : κ → ℝ) (y : ProductCoords a) :
    sparseEvaluation a x y = ∑ i, y i * exponentEval i.val.val x := by
  change eval x (polynomialOf (fun i : FormExponent κ (doubledDegree a) ↦ i.val)
    (insertProductCoords a y)) = _
  rw [polynomial_insertProductCoords]
  change eval x (∑ i, MvPolynomial.monomial i.val.val (y i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

theorem sparseEvaluation_formula (x : κ → ℝ) :
    sparseEvaluation a x = ∑ i : ProductExponent a,
      exponentEval i.val.val x • (ContinuousLinearMap.proj i : _ →L[ℝ] ℝ) := by
  ext y
  rw [sparseEvaluation_apply_formula]
  simp [mul_comm]

theorem integrable_sparseEvaluation (μ : Measure (κ → ℝ))
    (hμ : ∀ i : ProductExponent a, Integrable (exponentEval i.val.val) μ) :
    Integrable (sparseEvaluation a) μ := by
  rw [show sparseEvaluation a = fun x ↦ ∑ i : ProductExponent a,
    exponentEval i.val.val x • (ContinuousLinearMap.proj i : _ →L[ℝ] ℝ) from
    funext (sparseEvaluation_formula a)]
  exact integrable_finsetSum Finset.univ (f := fun i : ProductExponent a ↦
    fun x ↦ exponentEval i.val.val x •
      (ContinuousLinearMap.proj i : ProductCoords a →L[ℝ] ℝ))
    (fun i _ ↦ (hμ i).smul_const _)

/-- The coefficient vector of one retained product monomial. -/
noncomputable def sparseBasis (i : ProductExponent a) : ProductCoords a := by
  classical
  exact Pi.single i 1

theorem fullPolynomial_insert_sparseBasis (i : ProductExponent a) :
    fullPolynomial a (includeProductCoords a (sparseBasis a i)) =
      MvPolynomial.monomial i.val.val 1 := by
  rw [show fullPolynomial a (includeProductCoords a (sparseBasis a i)) =
    polynomialOf (fun j : ProductExponent a ↦ j.val.val) (sparseBasis a i) from
      polynomial_insertProductCoords a (sparseBasis a i)]
  classical
  exact polynomialOf_single _ i

theorem sparseEvaluation_on_basis (x : κ → ℝ) (i : ProductExponent a) :
    sparseEvaluation a x (sparseBasis a i) = exponentEval i.val.val x := by
  classical
  rw [sparseBasis, sparseEvaluation_apply_formula, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Sparse data represented by a positive measure. Only the retained monomials must
have finite integrals; no total mass or unretained integral is required. -/
def sparsePositiveMeasures : Set (ProductCoords a →L[ℝ] ℝ) :=
  {l | ∃ μ : Measure (κ → ℝ),
    (∀ i : ProductExponent a, Integrable (exponentEval i.val.val) μ) ∧
    ∀ i : ProductExponent a, l (sparseBasis a i) = ∫ x, exponentEval i.val.val x ∂μ}

private theorem sparse_integral_apply (μ : Measure (κ → ℝ))
    (hμ : ∀ i : ProductExponent a, Integrable (exponentEval i.val.val) μ)
    (y : ProductCoords a) :
    (∫ x, sparseEvaluation a x ∂μ) y = ∫ x, sparseEvaluation a x y ∂μ := by
  let ev := (topDualPairing ℝ (ProductCoords a)).flip.toContPerfPair y
  exact (ev.integral_comp_comm (integrable_sparseEvaluation a μ hμ)).symm

omit [Fintype (FormExponent κ (doubledDegree a))] in
omit [Fintype (ProductExponent a)] in
theorem basis_values_determine_sparse_functional
    (l m : ProductCoords a →L[ℝ] ℝ)
    (h : ∀ i : ProductExponent a, l (sparseBasis a i) = m (sparseBasis a i)) : l = m := by
  classical
  let := Fintype.ofFinite (ProductExponent a)
  ext y
  have hy : (∑ i : ProductExponent a, y i • sparseBasis a i) = y := by
    simp only [sparseBasis, ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hy]
  conv_rhs => rw [← hy]
  simp [h]

/-- Every integral with finite retained moments is a restriction of an element of
the full positive dual, even when missing higher moments are not integrable. -/
theorem sparse_positiveMeasures_subset_momentImage :
    sparsePositiveMeasures a ⊆ sparseMomentImage a := by
  rintro l ⟨μ, hμ, hl⟩
  have hi := integral_mem_finite_positive_conic_hull (sparseEvaluation a) μ
    (integrable_sparseEvaluation a μ hμ)
  let X := FormCoords κ (doubledDegree a) →L[ℝ] ℝ
  let Y := ProductCoords a →L[ℝ] ℝ
  let D : PointedCone ℝ X := (ProperCone.dual (topDualPairing ℝ _).flip
    (fullNonnegative a : Set (FormCoords κ (doubledDegree a)))).toPointedCone
  let R := (restrictProductFunctional a).toLinearMap
  have hrange : Set.range (sparseEvaluation a) ⊆ (D.map R : Set Y) := by
    rintro _ ⟨x, rfl⟩
    have hpos : formEvaluation a x ∈ D := by
      intro f hf
      exact ((mem_fullNonnegative a f).mp hf).1 x
    exact ⟨formEvaluation a x, hpos, rfl⟩
  have hcone : PointedCone.hull ℝ (Set.range (sparseEvaluation a)) ≤ D.map R :=
    Submodule.span_le.mpr hrange
  have he : l = ∫ x, sparseEvaluation a x ∂μ := by
    apply basis_values_determine_sparse_functional
    intro i
    rw [hl, sparse_integral_apply a μ hμ]
    simp only [sparseEvaluation_on_basis]
  change l ∈ (D.map R : Set Y)
  rw [he]
  exact hcone hi

/-- Each member of the full positive dual restriction has a positive finite
atomic representing measure with its atoms on the unit sphere. -/
theorem sparse_momentImage_subset_positiveMeasures [Nonempty κ]
    (hdegree : 0 < ∑ j, a j) :
    sparseMomentImage a ⊆ sparsePositiveMeasures a := by
  rintro l ⟨L, hL, rfl⟩
  have hh : L ∈ PointedCone.hull ℝ (sphereEvaluationSet a) := by
    change L ∈ (PointedCone.hull ℝ (sphereEvaluationSet a) : Set _)
    rw [← full_positive_dual_eq_sphere_cone a hdegree]
    exact hL
  obtain ⟨c, hcs, hcn, hc⟩ := PointedCone.mem_hull_set.mp hh
  have hx (i : c.support) : ∃ x ∈ formSphere κ, formEvaluation a x = i.val :=
    hcs i.property
  choose x hxUnit hxEval using hx
  let atom (i : c.support) : Measure (κ → ℝ) :=
    ENNReal.ofReal (c i.val) • Measure.dirac (x i)
  let μ : Measure (κ → ℝ) := ∑ i, atom i
  have hintegrable (i : c.support) (j : ProductExponent a) :
      Integrable (exponentEval j.val.val) (atom i) :=
    (integrable_dirac (by finiteness)).smul_measure (by simp)
  refine ⟨μ, fun j ↦ integrable_finsetSum_measure.mpr (fun i _ ↦ hintegrable i j), ?_⟩
  intro j
  have hLsum : (∑ i : c.support, c i.val • formEvaluation a (x i)) = L := by
    simp_rw [hxEval]
    change (∑ i ∈ c.support.attach, c i.val • i.val) = L
    rw [Finset.sum_attach (f := fun v ↦ c v • v)]
    exact hc
  have hmsum :
      (∑ i : c.support, c i.val * exponentEval j.val.val (x i)) =
        restrictProductFunctional a L (sparseBasis a j) := by
    calc
      _ = ∑ i : c.support, c i.val * sparseEvaluation a (x i) (sparseBasis a j) := by
        simp_rw [sparseEvaluation_on_basis]
      _ = _ := by
        rw [← hLsum, map_sum]
        simp only [sparseEvaluation, map_smul, sum_apply, smul_apply,
          smul_eq_mul]
  rw [← hmsum]
  change _ = ∫ p, exponentEval j.val.val p ∂∑ i, atom i
  rw [integral_finsetSum_measure (fun i _ ↦ hintegrable i j)]
  simp only [atom, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hcn _),
    smul_eq_mul]

/-- Full equivalence between the sparse moment cone and finite retained
monomial integrals of an arbitrary positive measure. -/
theorem sparse_momentImage_eq_positiveMeasures [Nonempty κ]
    (hdegree : 0 < ∑ j, a j) :
    sparseMomentImage a = sparsePositiveMeasures a :=
  subset_antisymm (sparse_momentImage_subset_positiveMeasures a hdegree)
    (sparse_positiveMeasures_subset_momentImage a)

end SparseMomentExtension
