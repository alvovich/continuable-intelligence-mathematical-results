import SparseMomentExtension.CoeffForms
import SparseMomentExtension.PolarSandwich

/-!
# Restrictions of the literal homogeneous and projective Gram duals
-/

open MvPolynomial Set

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The full polynomial corresponding to its coefficient vector. -/
noncomputable def fullPolynomial (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))] :
    FormCoords κ (doubledDegree a) →ₗ[ℝ] MvPolynomial κ ℝ :=
  polynomialOf (fun i ↦ i.val)

/-- Evaluation at the real parameter `x`, as a full degree functional. -/
noncomputable def formEvaluation (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]
    (x : κ → ℝ) : FormCoords κ (doubledDegree a) →L[ℝ] ℝ :=
  ((aeval x).toLinearMap.comp (fullPolynomial a)).toContinuousLinearMap

/-- The nonnegative homogeneous forms, in the full coefficient coordinates. -/
noncomputable def fullNonnegative (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))] :
    ProperCone ℝ (FormCoords κ (doubledDegree a)) :=
  ProperCone.dual (topDualPairing ℝ _) (Set.range (formEvaluation a))

omit [LinearOrder κ] in
theorem mem_fullNonnegative (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]
    (f : FormCoords κ (doubledDegree a)) :
    f ∈ fullNonnegative a ↔ fullPolynomial a f ∈
      nonnegativeHomogeneousForm κ (doubledDegree a) := by
  have hhom : (fullPolynomial a f).IsHomogeneous (doubledDegree a) := by
    have hr : fullPolynomial a f ∈ (fullPolynomial a).range := ⟨f, rfl⟩
    rw [fullPolynomial, formCoords_range] at hr
    exact hr
  change (∀ x ∈ Set.range (formEvaluation a), 0 ≤ x f) ↔
    (∀ x : κ → ℝ, 0 ≤ eval x (fullPolynomial a f)) ∧ (fullPolynomial a f).IsHomogeneous _
  constructor
  · intro h
    exact ⟨fun x ↦ h (formEvaluation a x) ⟨x, rfl⟩, hhom⟩
  · rintro ⟨hn, _⟩ _ ⟨x, rfl⟩
    exact hn x

/-- The original projective Gram-image set in the same coefficient coordinates. -/
def fullProjectiveGram (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]
    [Fintype (LexMonomialIndex a)] :
    Set (FormCoords κ (doubledDegree a)) :=
  fullPolynomial a ⁻¹' gramCone (lexMonomial a)
     (realProjectiveCone (projectiveGenerators (lexExponents a)))

/-- The continuous form-space inclusion of the retained product coordinates. -/
noncomputable def includeProductCoords (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)] :
    ProductCoords a →L[ℝ] FormCoords κ (doubledDegree a) :=
  (insertProductCoords a).toContinuousLinearMap

/-- The exact restriction of real linear functionals to the retained product span. -/
noncomputable def restrictProductFunctional (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)] :
    (FormCoords κ (doubledDegree a) →L[ℝ] ℝ) →L[ℝ] ProductCoords a →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (ProductCoords a) (FormCoords κ (doubledDegree a)) ℝ).flip
    (includeProductCoords a)

/-- The image of the entire dual of the nonnegative homogeneous cone. -/
def sparseMomentImage (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]
    [Fintype (ProductExponent a)] : Set (ProductCoords a →L[ℝ] ℝ) :=
  restrictProductFunctional a ''
    (ProperCone.dual (topDualPairing ℝ (FormCoords κ (doubledDegree a))).flip
      (fullNonnegative a : Set (FormCoords κ (doubledDegree a))))

/-- The image of the entire dual of the projective Gram-image cone. -/
def sparseProjectiveImage (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]
    [Fintype (ProductExponent a)] [Fintype (LexMonomialIndex a)] :
    Set (ProductCoords a →L[ℝ] ℝ) :=
  restrictProductFunctional a ''
    (ProperCone.dual (topDualPairing ℝ (FormCoords κ (doubledDegree a))).flip
      (fullProjectiveGram a))

theorem fullProjectiveGram_subset_fullNonnegative (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (LexMonomialIndex a)]
    (hdegree : 0 < ∑ j, a j) :
    fullProjectiveGram a ⊆ fullNonnegative a := by
  intro f hf
  obtain ⟨A, _, he, hnonneg⟩ := hf
  apply (mem_fullNonnegative a f).mpr
  have hhom : (fullPolynomial a f).IsHomogeneous (doubledDegree a) := by
    have hr : fullPolynomial a f ∈ (fullPolynomial a).range := ⟨f, rfl⟩
    rw [fullPolynomial, formCoords_range] at hr
    exact hr
  refine ⟨?_, hhom⟩
  intro x
  rw [← he, gram_eval]
  apply hnonneg
  rw [lex_realProjectiveCone_eq_closure a hdegree]
  apply subset_closure
  refine ⟨x, 1, one_ne_zero, fun j ↦ ?_⟩
  simp only [lexMonomial_eval, one_mul]
  rfl

set_option maxHeartbeats 800000 in
-- Elaboration expands the coefficient maps and their dual pairings.
/-- The exact inclusion and equality of closures in the sparse moment extension theorem,
for every lexicographic cutoff in every positive degree. -/
theorem lex_sparse_restriction_closures (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)]
    [Fintype (LexMonomialIndex a)] (hdegree : 0 < ∑ j, a j) :
    sparseMomentImage a ⊆ sparseProjectiveImage a ∧
      closure (sparseMomentImage a) = closure (sparseProjectiveImage a) := by
  have hsection (y : ProductCoords a) (hy : includeProductCoords a y ∈ fullNonnegative a) :
      includeProductCoords a y ∈ fullProjectiveGram a := by
    let f := fullPolynomial a (includeProductCoords a y)
    have hpoly : f = polynomialOf (fun i : ProductExponent a ↦ i.val.val) y :=
      polynomial_insertProductCoords a y
    have hsp : f ∈ retainedSpan (lexMonomial a) (lexRetained a) := by
      rw [hpoly, ← productCoords_range]
      exact ⟨y, rfl⟩
    have ht := (mem_fullNonnegative a _).mp hy
    have hP : f ∈ nonnegativeHomogeneousForm κ (doubledDegree a) ∩
        (retainedSpan (lexMonomial a) (lexRetained a) : Set (MvPolynomial κ ℝ)) := ⟨ht, hsp⟩
    have hg := (Set.ext_iff.mp (lex_exact_projective_section a hdegree) f).mpr hP
    exact hg.1
  let E := FormCoords κ (doubledDegree a)
  let F := ProductCoords a
  let p := (topDualPairing ℝ E).flip
  let q := (topDualPairing ℝ F).flip
  have hadj (x : E →L[ℝ] ℝ) (y : F) :
      q y (restrictProductFunctional a x) = p (includeProductCoords a y) x := rfl
  exact restriction_duals_of_exact_section p q
    (fullProjectiveGram a) (fullNonnegative a) (includeProductCoords a)
    (restrictProductFunctional a) hadj
    (fullProjectiveGram_subset_fullNonnegative a hdegree) hsection

end SparseMomentExtension
