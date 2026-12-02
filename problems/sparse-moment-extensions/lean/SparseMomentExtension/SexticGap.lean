import SparseMomentExtension.SexticAtoms
import SparseMomentExtension.GramDualMatrix

/-!
# Failure of closedness in both actual sextic level-four restrictions
-/

open MvPolynomial Matrix Set
open scoped BigOperators

namespace SparseMomentExtension

private def xzVector (k : Fin 4) : Fin 3 → ℕ := ![3 - k.val, 0, k.val]

private theorem xzVector_degree (k : Fin 4) : (∑ j, xzVector k j) = 3 := by
  rw [ternary_total]
  change 3 - k.val + 0 + k.val = 3
  have hk := k.isLt
  omega

private def xzPrefix (k : Fin 4) (hk : k.val < 3) : PrefixExponent sexticCutoff :=
  ⟨xzVector k, (sexticPrefix_iff _ (xzVector_degree k)).mpr (Or.inl (by
    change 0 < 3 - k.val
    omega))⟩

private theorem xz_not_prefix (k : Fin 4) (hk : ¬k.val < 3) :
    ¬IsLexPrefix sexticCutoff (xzVector k) := by
  intro h
  rcases (sexticPrefix_iff _ (xzVector_degree k)).mp h with hn | he
  · change 0 < 3 - k.val at hn
    omega
  · have hh := congrFun he 1
    change 0 = 3 at hh
    omega

private noncomputable def xzColumn (k : Fin 4) : LexMonomialIndex sexticCutoff :=
  if h : k.val < 3 then .inl (xzPrefix k h) else
    .inr ⟨xzVector k, (xzVector_degree k).trans sexticCutoff_degree.symm, xz_not_prefix k h⟩

private theorem xzColumn_retained (k : Fin 4) (hk : k.val < 3) :
    xzColumn k = .inl (xzPrefix k hk) := by simp [xzColumn, hk]

private theorem xzColumn_exponent (k : Fin 4) :
    lexColumnExponent sexticCutoff (xzColumn k) = xzVector k := by
  unfold xzColumn
  split <;> rfl

private theorem xzColumn_monomial (k : Fin 4) :
    lexMonomial sexticCutoff (xzColumn k) = basisMonomial (3 - k.val, 0, k.val) := by
  unfold lexMonomial
  rw [xzColumn_exponent, ternary_powers_of_tuple]
  rfl

private theorem xzColumn_product (i j : Fin 4) :
    lexMonomial sexticCutoff (xzColumn i) * lexMonomial sexticCutoff (xzColumn j) =
      basisMonomial ((3 - i.val) + (3 - j.val), 0, i.val + j.val) := by
  rw [xzColumn_monomial, xzColumn_monomial]
  unfold basisMonomial
  rw [monomial_mul, one_mul, ← powers_add]
  rfl

section

variable [Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff))]
    [Fintype (LexMonomialIndex sexticCutoff)] [Fintype (ProductExponent sexticCutoff)]

omit [Fintype (LexMonomialIndex sexticCutoff)] in
private theorem realizes_boundary_xz_entry
    (L : FormCoords (Fin 3) (doubledDegree sexticCutoff) →L[ℝ] ℝ)
    (hL : restrictProductFunctional sexticCutoff L = sexticBoundaryDatum)
    (i j : Fin 4) (hi : i.val < 3) (hj : j.val < 3) :
    projectiveMomentMatrix sexticCutoff L (xzColumn i) (xzColumn j) =
      if (3 - i.val) + (3 - j.val) = 2 then 1 else 0 := by
  let u := xzPrefix i hi
  let v := xzPrefix j hj
  let e : FormExponent (Fin 3) (doubledDegree sexticCutoff) := ⟨
    retainedFinsupp sexticCutoff u + retainedFinsupp sexticCutoff v, by
      simp [doubledDegree, retainedFinsupp_degree]⟩
  let d : ProductExponent sexticCutoff := ⟨e, u, v, rfl⟩
  rw [xzColumn_retained i hi, xzColumn_retained j hj,
    projectiveMomentMatrix_retained _ L u v d rfl, hL]
  rw [sexticBoundaryDatum, sparseFunctional_of_values_basis, sexticBoundaryValue]
  have hd (k : Fin 3) : d.val.val k = xzVector i k + xzVector j k := by
    change retainedFinsupp sexticCutoff u k + retainedFinsupp sexticCutoff v k = _
    exact congrArg₂ Nat.add
      (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply u.val) k)
      (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v.val) k)
  rw [hd 0, hd 1]
  simp [xzVector, Fin.isValue]

/-- The limiting actual sparse functional has no extension to the projective Gram dual. -/
theorem sexticBoundaryDatum_not_mem_projectiveImage :
    sexticBoundaryDatum ∉ sparseProjectiveImage sexticCutoff := by
  rintro ⟨L, hL, hcoeff⟩
  let M := projectiveMomentMatrix sexticCutoff L
  have hM : M.PosSemidef := projectiveMomentMatrix_posSemidef _ L hL
  have h00 : M (xzColumn 0) (xzColumn 0) = 0 := by
    have h := realizes_boundary_xz_entry L hcoeff 0 0 (by decide) (by decide)
    exact h
  have h22 : M (xzColumn 2) (xzColumn 2) = 1 := by
    have h := realizes_boundary_xz_entry L hcoeff 2 2 (by decide) (by decide)
    exact h
  have h02 : M (xzColumn 0) (xzColumn 2) = 0 :=
    psd_zero_row hM (xzColumn 0) (xzColumn 2) h00
  have hA : lexMonomial sexticCutoff (xzColumn 1) * lexMonomial sexticCutoff (xzColumn 1) =
      lexMonomial sexticCutoff (xzColumn 0) * lexMonomial sexticCutoff (xzColumn 2) := by
    rw [xzColumn_product, xzColumn_product]
    rfl
  have h11 : M (xzColumn 1) (xzColumn 1) = 0 := by
    change L (formCoefficients sexticCutoff
      (lexMonomial sexticCutoff (xzColumn 1) * lexMonomial sexticCutoff (xzColumn 1))) = 0
    rw [hA]
    exact h02
  have h13 : M (xzColumn 1) (xzColumn 3) = 0 :=
    psd_zero_row hM (xzColumn 1) (xzColumn 3) h11
  have hB : lexMonomial sexticCutoff (xzColumn 1) * lexMonomial sexticCutoff (xzColumn 3) =
      lexMonomial sexticCutoff (xzColumn 2) * lexMonomial sexticCutoff (xzColumn 2) := by
    rw [xzColumn_product, xzColumn_product]
    rfl
  have h22zero : M (xzColumn 2) (xzColumn 2) = 0 := by
    change L (formCoefficients sexticCutoff
      (lexMonomial sexticCutoff (xzColumn 2) * lexMonomial sexticCutoff (xzColumn 2))) = 0
    rw [← hB]
    exact h13
  exact one_ne_zero (h22.symm.trans h22zero)

/-- Neither of the actual restricted dual images is closed at the ternary sextic cutoff y³. -/
theorem sextic_both_restrictions_nonclosed :
    ¬ IsClosed (sparseMomentImage sexticCutoff) ∧
      ¬ IsClosed (sparseProjectiveImage sexticCutoff) := by
  have hdegree : 0 < ∑ i, sexticCutoff i := by rw [sexticCutoff_degree]; decide
  obtain ⟨hsub, hclosure⟩ := lex_sparse_restriction_closures sexticCutoff hdegree
  have hlimit := sexticBoundaryDatum_mem_closure_momentImage
  have hgap := sexticBoundaryDatum_not_mem_projectiveImage
  constructor
  · intro hc
    exact hgap (hsub (hc.closure_eq ▸ hlimit))
  · intro hc
    exact hgap ((hclosure.trans hc.closure_eq) ▸ hlimit)

end

end SparseMomentExtension
