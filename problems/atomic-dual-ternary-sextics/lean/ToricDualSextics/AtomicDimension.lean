import SparseMomentExtension.CoeffForms
import ToricDualSextics.AtomicCone
import ToricDualSextics.ProductCoordinates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The exact forty-six-dimensional span of lifted atoms -/

open Set MvPolynomial
open scoped BigOperators Matrix.Norms.Elementwise

namespace ToricDualSextics

open SparseMomentExtension

set_option maxRecDepth 4096 in
theorem rawProductValues_span_top : Submodule.span ℝ (range rawProductValues) = ⊤ := by
  apply (span_flip_eq_top_iff_linearIndependent (f := fun i x ↦ rawProductValues x i)).mpr
  rw [Fintype.linearIndependent_iff]
  intro weights h i
  let exp (j : ProductSignature) : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm j.val
  let P := polynomialOf exp weights
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro x
    change eval x (∑ j, monomial (exp j) (weights j)) = _
    rw [map_sum, map_zero]
    have hs := congrFun h x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hs
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have he : (exp j : Fin 6 → ℕ) = j.val := Finsupp.equivFunOnFinite.apply_symm_apply _
    rw [he]
    rfl
  have hcoeff := polynomialOf_coeff exp
    (Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective) weights i
  change coeff (exp i) P = _ at hcoeff
  rw [hP, coeff_zero] at hcoeff
  exact hcoeff.symm

/-- Distinct monomials of the independent parameters yield every
matrix in the linear space of product-consistent coordinates. -/
theorem raw_liftedAtoms_span :
    Submodule.span ℝ (liftedAtom '' (RawPrefix : Set (Coords ℝ))) = expandProducts.range := by
  have hm := congrArg (Submodule.map expandProducts) rawProductValues_span_top
  rw [Submodule.map_span, Submodule.map_top] at hm
  rw [← hm]
  congr 1
  ext A
  constructor
  · rintro ⟨p, ⟨x, y, z, s, t, u, rfl⟩, rfl⟩
    refine ⟨rawProductValues ![x, y, z, s, t, u], ⟨_, rfl⟩, ?_⟩
    rw [rawProductValues_expand]
    rfl
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨rawParameterOf v, ⟨v 0, v 1, v 2, v 3, v 4, v 5, rfl⟩, ?_⟩
    exact (rawProductValues_expand v).symm

private theorem liftedAtom_smul (r : ℝ) (p : Coords ℝ) :
    liftedAtom (r • p) = r ^ 2 • liftedAtom p := by
  ext i j
  simp only [liftedAtom, Pi.smul_apply, smul_eq_mul]
  ring

theorem unit_liftedAtoms_span :
    Submodule.span ℝ (liftedAtom '' unitLocus) = expandProducts.range := by
  let S := Submodule.span ℝ (liftedAtom '' unitLocus)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    have hcont : Continuous liftedAtom := by
      change Continuous (fun (p : Coords ℝ) i j => p i * p j)
      fun_prop
    have hC : IsClosed (liftedAtom ⁻¹' (expandProducts.range : Set Mat)) :=
      expandProducts.range.closed_of_finiteDimensional.preimage hcont
    have hraw : (RawPrefix : Set (Coords ℝ)) ⊆
        liftedAtom ⁻¹' (expandProducts.range : Set Mat) := by
      intro q hq
      rw [← raw_liftedAtoms_span]
      exact Submodule.subset_span ⟨q, hq, rfl⟩
    exact closure_minimal hraw hC ((real_locus p).2 hp.1)
  · rw [← raw_liftedAtoms_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    by_cases hp0 : p = 0
    · subst p
      have : liftedAtom (0 : Coords ℝ) = 0 := by ext i j; simp [liftedAtom]
      rw [this]
      exact S.zero_mem
    · obtain ⟨r, _, q, hq, rfl⟩ := exists_positive_unit_scale (raw_equations hp) hp0
      rw [liftedAtom_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨q, hq, rfl⟩)

/-- The dimension refers to the span of the actual normalized projective atoms. -/
theorem dimension_lifted_atom_span :
    Module.finrank ℝ (Submodule.span ℝ (liftedAtom '' unitLocus)) = 46 := by
  rw [unit_liftedAtoms_span, dimension_product_consistent_matrices]

end ToricDualSextics
