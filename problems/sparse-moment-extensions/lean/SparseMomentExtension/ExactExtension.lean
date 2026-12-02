import SparseMomentExtension.GeneralStatement
import SparseMomentExtension.OcticGap
import SparseMomentExtension.SexticGap

/-!
# the sparse moment extension theorem
-/

open Set

namespace SparseMomentExtension

/-- Sparse restrictions of homogeneous moment cones, for every positive degree
and decreasing lexicographic cutoff. The finite exponent enumerations are derived
internally from their fixed-degree bound. -/
theorem sparse_homogeneous_moment_extension_exact
    {κ : Type*} [Fintype κ] [LinearOrder κ] (a : κ → ℕ) (hdegree : 0 < ∑ j, a j) :
    let _ : Fintype (FormExponent κ (doubledDegree a)) := Fintype.ofFinite _
    let _ : Fintype (ProductExponent a) := Fintype.ofFinite _
    let _ : Fintype (LexMonomialIndex a) := Fintype.ofFinite _
    sparseMomentImage a = sparsePositiveMeasures a ∧
      sparseMomentImage a ⊆ sparseProjectiveImage a ∧
      closure (sparseMomentImage a) = closure (sparseProjectiveImage a) ∧
      ((∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
        ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) →
        sparseMomentImage a = sparseProjectiveImage a) := by
  let _ : Fintype (FormExponent κ (doubledDegree a)) := Fintype.ofFinite _
  let _ : Fintype (ProductExponent a) := Fintype.ofFinite _
  let _ : Fintype (LexMonomialIndex a) := Fintype.ofFinite _
  exact sparse_homogeneous_moment_extension a hdegree

/-- The strict inclusion at level seven for ternary octics, with rational data. -/
theorem ternary_octic_level_seven_exact :
    let _ : Fintype (FormExponent (Fin 3) (doubledDegree octicCutoff)) := Fintype.ofFinite _
    let _ : Fintype (ProductExponent octicCutoff) := Fintype.ofFinite _
    let _ : Fintype (LexMonomialIndex octicCutoff) := Fintype.ofFinite _
    ∃ l : ProductCoords octicCutoff →L[ℝ] ℝ,
      l ∈ sparseProjectiveImage octicCutoff ∧ l ∉ sparseMomentImage octicCutoff ∧
        ∀ i : ProductExponent octicCutoff, ∃ q : ℚ, l (sparseBasis octicCutoff i) = q := by
  let _ : Fintype (FormExponent (Fin 3) (doubledDegree octicCutoff)) := Fintype.ofFinite _
  let _ : Fintype (ProductExponent octicCutoff) := Fintype.ofFinite _
  let _ : Fintype (LexMonomialIndex octicCutoff) := Fintype.ofFinite _
  exact octic_rational_strict_inclusion

/-- Both restricted dual images are nonclosed at level four for ternary sextics. -/
theorem ternary_sextic_level_four_exact :
    let _ : Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff)) := Fintype.ofFinite _
    let _ : Fintype (ProductExponent sexticCutoff) := Fintype.ofFinite _
    let _ : Fintype (LexMonomialIndex sexticCutoff) := Fintype.ofFinite _
    ¬ IsClosed (sparseMomentImage sexticCutoff) ∧
      ¬ IsClosed (sparseProjectiveImage sexticCutoff) := by
  let _ : Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff)) := Fintype.ofFinite _
  let _ : Fintype (ProductExponent sexticCutoff) := Fintype.ofFinite _
  let _ : Fintype (LexMonomialIndex sexticCutoff) := Fintype.ofFinite _
  exact sextic_both_restrictions_nonclosed

end SparseMomentExtension
