import SparseMomentExtension.SparseMeasure
import SparseMomentExtension.LastPure

/-!
# The exact general assertions of the sparse moment extension theorem
-/

open Set

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- For any positive degree and decreasing lexicographic cutoff, the original restricted
homogeneous dual is exactly the positive-measure data with finite retained integrals,
is contained in the restricted projective Gram dual with the same closure, and equals
it when the retained column has no common unit-sphere zero. -/
theorem sparse_homogeneous_moment_extension (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)]
    [Fintype (LexMonomialIndex a)] (hdegree : 0 < ∑ j, a j) :
    sparseMomentImage a = sparsePositiveMeasures a ∧
      sparseMomentImage a ⊆ sparseProjectiveImage a ∧
      closure (sparseMomentImage a) = closure (sparseProjectiveImage a) ∧
      ((∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
        ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) →
        sparseMomentImage a = sparseProjectiveImage a) := by
  let _ : Nonempty κ := by
    rcases isEmpty_or_nonempty κ with h | h
    · let _ : IsEmpty κ := h
      simp at hdegree
    · exact h
  obtain ⟨hsub, hcl⟩ := lex_sparse_restriction_closures a hdegree
  exact ⟨sparse_momentImage_eq_positiveMeasures a hdegree, hsub, hcl,
    lex_sparse_restriction_eq_of_no_common_zero a hdegree⟩

end SparseMomentExtension
