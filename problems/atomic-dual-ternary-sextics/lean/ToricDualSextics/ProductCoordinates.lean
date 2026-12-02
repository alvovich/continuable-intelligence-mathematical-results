import ToricDualSextics.Gram
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation

/-! # Distinct products in the ternary sextic projective prefix -/

open Set MvPolynomial
open scoped BigOperators

namespace ToricDualSextics

/-- Exponents in the six independent coordinates x, y, z, s, t, u. -/
def parameterExponent (i : Fin 10) : Fin 6 → ℕ :=
  ![![3, 0, 0, 0, 0, 0], ![2, 1, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0], ![1, 2, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0], ![1, 0, 2, 0, 0, 0], ![0, 3, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] i

/-- A matrix product is indexed by the sum of its two raw exponent vectors. -/
def productSignature (p : Fin 10 × Fin 10) : Fin 6 → ℕ := fun k =>
  parameterExponent p.1 k + parameterExponent p.2 k

def productSignatureSet : Finset (Fin 6 → ℕ) :=
  Finset.univ.image productSignature

abbrev ProductSignature := ↥productSignatureSet

set_option maxRecDepth 10000 in
-- Reduction enumerates exactly 100 matrix coordinate pairs and removes duplicate signatures.
theorem card_productSignatureSet : productSignatureSet.card = 46 := by decide

theorem productSignature_card : Fintype.card ProductSignature = 46 := by
  rw [Fintype.card_coe, card_productSignatureSet]

def productIndex (p : Fin 10 × Fin 10) : ProductSignature :=
  ⟨productSignature p, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩

theorem productIndex_surjective : Function.Surjective productIndex := by
  intro p
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp p.property
  exact ⟨i, Subtype.ext hi⟩

/-- A family of distinct raw monomial coefficients is expanded to all matrix coordinates. -/
def expandProducts : (ProductSignature → ℝ) →ₗ[ℝ] (Fin 10 → Fin 10 → ℝ) where
  toFun c := fun i j => c (productIndex (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem expandProducts_injective : Function.Injective expandProducts := by
  intro x y h
  funext p
  obtain ⟨⟨i, j⟩,rfl⟩ := productIndex_surjective p
  exact congrFun (congrFun h i) j

theorem dimension_product_consistent_matrices : Module.finrank ℝ expandProducts.range = 46 := by
  rw [LinearMap.finrank_range_of_inj expandProducts_injective]
  simpa only [Module.finrank_fintype_fun_eq_card] using productSignature_card

def rawParameterOf {K : Type*} [CommRing K] (x : Fin 6 → K) : Coords K :=
  prefixVector (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem rawParameterOf_monomial (x : Fin 6 → ℝ) (i : Fin 10) :
    rawParameterOf x i = ∏ k, x k ^ parameterExponent i k := by
  fin_cases i <;> simp [rawParameterOf, parameterExponent, prefixVector, Fin.prod_univ_succ,
    Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.isValue, pow_zero, pow_one, mul_assoc]

def rawProductValues (x : Fin 6 → ℝ) (p : ProductSignature) : ℝ :=
  ∏ k, x k ^ p.val k

theorem rawProductValues_expand (x : Fin 6 → ℝ) :
    expandProducts (rawProductValues x) =
      (fun i j => rawParameterOf x i * rawParameterOf x j : Fin 10 → Fin 10 → ℝ) := by
  ext i j
  change (∏ k, x k ^ productSignature (i, j) k) = _
  simp only [productSignature, pow_add, Finset.prod_mul_distrib, rawParameterOf_monomial]

end ToricDualSextics
