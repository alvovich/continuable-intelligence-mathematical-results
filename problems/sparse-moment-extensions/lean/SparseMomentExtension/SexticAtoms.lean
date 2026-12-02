import SparseMomentExtension.TernaryCutoffs
import SparseMomentExtension.SparseMeasure

/-!
# The actual scaled atom and retained boundary data for ternary sextics
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension

section

variable [Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff))]
    [Fintype (ProductExponent sexticCutoff)]

/-- Functional with the given retained monomial values. -/
noncomputable def sparseFunctional_of_values (d : ProductExponent sexticCutoff → ℝ) :
    ProductCoords sexticCutoff →L[ℝ] ℝ :=
  ∑ i, d i • (ContinuousLinearMap.proj i : ProductCoords sexticCutoff →L[ℝ] ℝ)

omit [Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff))] in
theorem sparseFunctional_of_values_basis (d : ProductExponent sexticCutoff → ℝ)
    (i : ProductExponent sexticCutoff) :
    sparseFunctional_of_values d (sparseBasis sexticCutoff i) = d i := by
  classical
  simp only [sparseFunctional_of_values, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    sparseBasis, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff))]
    [Fintype (ProductExponent sexticCutoff)] in
theorem sextic_product_coordinate (i : ProductExponent sexticCutoff) :
    i.val.val 1 = 0 → 2 ≤ i.val.val 0 := by
  intro hy
  obtain ⟨u, v, huv⟩ := i.property
  have hsum (j : Fin 3) : i.val.val j = u.val j + v.val j := by
    rw [huv]
    change (retainedFinsupp sexticCutoff u j) + (retainedFinsupp sexticCutoff v j) = _
    exact congrArg₂ Nat.add
      (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply u.val) j)
      (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v.val) j)
  have hu1 : u.val 1 = 0 := by have h := hsum 1; omega
  have hv1 : v.val 1 = 0 := by have h := hsum 1; omega
  have positive (w : PrefixExponent sexticCutoff) (hw : w.val 1 = 0) : 0 < w.val 0 := by
    rcases (sexticPrefix_iff w.val ((prefix_degree w.property).trans sexticCutoff_degree)).mp
      w.property with h | he
    · exact h
    · rw [he] at hw
      simp [sexticCutoff] at hw
  have h0 := hsum 0
  have hu := positive u hu1
  have hv := positive v hv1
  omega

/-- The coefficient data of the sextic boundary functional. -/
noncomputable def sexticBoundaryValue (i : ProductExponent sexticCutoff) : ℝ :=
  if i.val.val 1 = 0 ∧ i.val.val 0 = 2 then 1 else 0

/-- In the limit, the sole surviving monomial is x²z⁴. -/
noncomputable def sexticBoundaryDatum : ProductCoords sexticCutoff →L[ℝ] ℝ :=
  sparseFunctional_of_values sexticBoundaryValue

/-- The continuous extension of t⁻² times the evaluation at (t,0,1). -/
noncomputable def sexticApproximant (t : ℝ) : ProductCoords sexticCutoff →L[ℝ] ℝ :=
  sparseFunctional_of_values (fun i ↦ if i.val.val 1 = 0 then t ^ (i.val.val 0 - 2) else 0)

omit [Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff))] in
theorem continuous_sexticApproximant : Continuous sexticApproximant := by
  unfold sexticApproximant sparseFunctional_of_values
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (fun t : ℝ ↦ if i.val.val 1 = 0 then t ^ (i.val.val 0 - 2) else 0) := by
    by_cases h : i.val.val 1 = 0
    · simp only [if_pos h]
      fun_prop
    · simp only [if_neg h]
      exact continuous_const
  exact hc.smul (continuous_const :
    Continuous fun _ : ℝ ↦ (ContinuousLinearMap.proj i : ProductCoords sexticCutoff →L[ℝ] ℝ))

omit [Fintype (FormExponent (Fin 3) (doubledDegree sexticCutoff))] in
theorem sexticApproximant_zero : sexticApproximant 0 = sexticBoundaryDatum := by
  apply congrArg sparseFunctional_of_values
  funext i
  unfold sexticBoundaryValue
  by_cases hy : i.val.val 1 = 0
  · have hx := sextic_product_coordinate i hy
    by_cases hx2 : i.val.val 0 = 2
    · simp [hy, hx2]
    · have hn : i.val.val 0 - 2 ≠ 0 := by omega
      simp [hy, hx2, hn]
  · simp [hy]

theorem sexticApproximant_eq_scaled (t : ℝ) (ht : 0 < t) :
    sexticApproximant t = (t ^ 2)⁻¹ • sparseEvaluation sexticCutoff ![t, 0, 1] := by
  apply basis_values_determine_sparse_functional
  intro i
  rw [sexticApproximant, sparseFunctional_of_values_basis, smul_apply, smul_eq_mul,
    sparseEvaluation_on_basis]
  have hform :
      exponentEval i.val.val ![t, 0, 1] = t ^ i.val.val 0 * 0 ^ i.val.val 1 := by
    unfold exponentEval
    simp [Fin.prod_univ_succ]
  rw [hform]
  by_cases hy : i.val.val 1 = 0
  · have hx := sextic_product_coordinate i hy
    have hD : i.val.val 0 = 2 + (i.val.val 0 - 2) := by omega
    simp only [hy, if_pos, pow_zero, mul_one]
    calc
      _ = (t ^ 2)⁻¹ * (t ^ 2 * t ^ (i.val.val 0 - 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'), one_mul]
      _ = _ := by rw [← pow_add, ← hD]
  · simp [hy]

theorem sexticApproximant_mem_momentImage {t : ℝ} (ht : 0 < t) :
    sexticApproximant t ∈ sparseMomentImage sexticCutoff := by
  rw [sexticApproximant_eq_scaled t ht]
  let x : Fin 3 → ℝ := ![t, 0, 1]
  refine ⟨(t ^ 2)⁻¹ • formEvaluation sexticCutoff x, ?_, ?_⟩
  · intro f hf
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (((mem_fullNonnegative sexticCutoff f).mp hf).1 x)
  · rw [map_smul]
    rfl

theorem sexticBoundaryDatum_mem_closure_momentImage :
    sexticBoundaryDatum ∈ closure (sparseMomentImage sexticCutoff) := by
  have hmaps : MapsTo sexticApproximant (Ioi (0 : ℝ)) (sparseMomentImage sexticCutoff) :=
    fun _ ht ↦ sexticApproximant_mem_momentImage ht
  rw [← sexticApproximant_zero]
  exact hmaps.closure continuous_sexticApproximant (by simp [closure_Ioi])

end

end SparseMomentExtension
