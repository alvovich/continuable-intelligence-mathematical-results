import SparseMomentExtension.QuarticIndex
import SparseMomentExtension.SparseMeasure

/-!
# The rational strict inclusion in the actual retained octic moment cone
-/

open MvPolynomial Set MeasureTheory
open scoped BigOperators

namespace SparseMomentExtension

private theorem gramCone_reindex {ι σ τ : Type*} [Fintype ι] [Fintype τ]
    (e : ι ≃ τ) (m : ι → MvPolynomial σ ℝ) (n : τ → MvPolynomial σ ℝ)
    (hmon : ∀ i, m i = n (e i)) (V : Set (ι → ℝ)) (W : Set (τ → ℝ))
    (hlift : MapsTo (fun p : ι → ℝ ↦ p ∘ e.symm) V W) :
    gramCone n W ⊆ gramCone m V := by
  rintro f ⟨A, hsym, hgram, hpos⟩
  let B i j := A (e i) (e j)
  refine ⟨B, fun i j ↦ hsym (e i) (e j), ?_, ?_⟩
  · rw [← hgram]
    change (∑ i, ∑ j, A (e i) (e j) • (m i * m j)) =
      ∑ i, ∑ j, A i j • (n i * n j)
    simp_rw [hmon]
    calc
      _ = ∑ i, ∑ j : τ, A (e i) j • (n (e i) * n j) :=
        Finset.sum_congr rfl fun i _ ↦ e.sum_comp (fun j ↦ A (e i) j • (n (e i) * n j))
      _ = _ := e.sum_comp (fun i ↦ ∑ j : τ, A i j • (n i * n j))
  · intro p hp
    have hw := hpos (p ∘ e.symm) (hlift hp)
    have hq : quadraticForm B p = quadraticForm A (p ∘ e.symm) := by
      let q := p ∘ e.symm
      change (∑ i, ∑ j, A (e i) (e j) * (p i * p j)) =
        ∑ i, ∑ j, A i j * (q i * q j)
      have hqe (i : ι) : q (e i) = p i := by simp [q]
      simp_rw [← hqe]
      calc
        _ = ∑ i, ∑ j : τ, A (e i) j * (q (e i) * q j) :=
          Finset.sum_congr rfl fun i _ ↦ e.sum_comp (fun j ↦ A (e i) j * (q (e i) * q j))
        _ = _ := e.sum_comp (fun i ↦ ∑ j : τ, A i j * (q i * q j))
    rwa [hq]

section

variable [Fintype (LexMonomialIndex octicCutoff)]
    [Fintype (FormExponent (Fin 3) (doubledDegree octicCutoff))]
    [Fintype (ProductExponent octicCutoff)]

omit [Fintype (FormExponent (Fin 3) (doubledDegree octicCutoff))]
    [Fintype (ProductExponent octicCutoff)] [Fintype (LexMonomialIndex octicCutoff)] in
private theorem old_octic_locus_maps :
    MapsTo (fun p : Index → ℝ ↦ p ∘ octicColumnEquiv.symm)
      (realProjectiveCone (LevelSeven.generators ℂ))
      (realProjectiveCone (projectiveGenerators (lexExponents octicCutoff))) := by
  let := Fintype.ofFinite (LexMonomialIndex octicCutoff)
  rw [LevelSeven.realProjectiveCone_eq_closure,
    lex_realProjectiveCone_eq_closure _ (by rw [octicCutoff_degree]; decide),
    ← LevelSeven.projectiveRawLift_eq_rawPrefix, lex_projectiveRawLift_eq]
  apply Set.MapsTo.closure
  · rintro p ⟨x, c, hc, hp⟩
    refine ⟨x, c, hc, fun j hj ↦ ?_⟩
    let i := octicColumnEquiv.symm j
    have hej : octicColumnEquiv i = j := Equiv.apply_symm_apply _ _
    have hi : i ∈ LevelSeven.retained :=
      (octicColumnEquiv_retained i).mp (hej.symm ▸ hj)
    have hm := octicColumnEquiv_monomial i
    rw [hej] at hm
    exact hm ▸ hp i hi
  · fun_prop

private noncomputable def octicFullDatum :
    FormCoords (Fin 3) (doubledDegree octicCutoff) →L[ℝ] ℝ :=
  (functional.comp (fullPolynomial octicCutoff)).toContinuousLinearMap

/-- The sparse part of the explicit rational octic extension. -/
noncomputable def octicSparseDatum : ProductCoords octicCutoff →L[ℝ] ℝ :=
  restrictProductFunctional octicCutoff octicFullDatum

omit [Fintype (LexMonomialIndex octicCutoff)] in
private theorem octicSparseDatum_basis (i : ProductExponent octicCutoff) :
    octicSparseDatum (sparseBasis octicCutoff i) =
      functional (MvPolynomial.monomial i.val.val 1) := by
  change functional (fullPolynomial octicCutoff
    (includeProductCoords octicCutoff (sparseBasis octicCutoff i))) = _
  rw [fullPolynomial_insert_sparseBasis]

private theorem octicSparseDatum_mem_projective :
    octicSparseDatum ∈ sparseProjectiveImage octicCutoff := by
  refine ⟨octicFullDatum, ?_, rfl⟩
  intro f hf
  change 0 ≤ functional (fullPolynomial octicCutoff f)
  apply LevelSeven.certificate_on_projectiveGramCone
  exact gramCone_reindex octicColumnEquiv LevelSeven.quarticMonomial (lexMonomial octicCutoff)
    (fun i ↦ (octicColumnEquiv_monomial i).symm) _ _ old_octic_locus_maps hf

omit [Fintype (LexMonomialIndex octicCutoff)] in
private theorem octicSparseDatum_not_mem_moment :
    octicSparseDatum ∉ sparseMomentImage octicCutoff := by
  intro h
  rw [sparse_momentImage_eq_positiveMeasures _ (by rw [octicCutoff_degree]; decide)] at h
  obtain ⟨μ, hμ, he⟩ := h
  apply no_sparse_measure μ
  intro p q r hd
  obtain ⟨i, hi⟩ := octic_isRetainedProduct p q r hd
  have hform : exponentEval i.val.val = monomial (p + 2) q r := by
    rw [hi]
    funext x
    exact ternary_exponent_eval _ _ _ x
  refine ⟨hform ▸ hμ i, ?_⟩
  rw [← hform, ← he i, octicSparseDatum_basis, hi]
  exact functional_sparse p q r

private def rationalZeros : Fin 10 → Fin 3 → ℚ :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1],
    ![0, 1, 1], ![0, 1, -1]]

omit [Fintype (LexMonomialIndex octicCutoff)]
    [Fintype (FormExponent (Fin 3) (doubledDegree octicCutoff))]
    [Fintype (ProductExponent octicCutoff)] in
private theorem cast_rationalZeros (i : Fin 10) (j : Fin 3) :
    (rationalZeros i j : ℝ) = zeros i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rationalZeros, zeros]

omit [Fintype (LexMonomialIndex octicCutoff)]
    [Fintype (FormExponent (Fin 3) (doubledDegree octicCutoff))]
    [Fintype (ProductExponent octicCutoff)] in
private theorem datum_rational (p q r : ℕ) :
    ∃ v : ℚ, datum p q r = v := by
  refine ⟨∑ i : Fin 10, rationalZeros i 0 ^ p * rationalZeros i 1 ^ q *
    rationalZeros i 2 ^ r, ?_⟩
  simp [datum, monomial, cast_rationalZeros]

omit [Fintype (LexMonomialIndex octicCutoff)] in
private theorem octicSparseDatum_rational (i : ProductExponent octicCutoff) :
    ∃ v : ℚ, octicSparseDatum (sparseBasis octicCutoff i) = v := by
  let α := i.val.val
  have hα : α = powers (α 0, α 1, α 2) :=
    (Finsupp.equivFunOnFinite.symm_apply_apply α).symm.trans (ternary_powers_of_tuple α)
  obtain ⟨u, v, hu⟩ := i.property
  have hu0 : 0 < u.val 0 :=
    (octicPrefix_iff _ ((prefix_degree u.property).trans octicCutoff_degree)).mp
    u.property
  have hv0 : 0 < v.val 0 :=
    (octicPrefix_iff _ ((prefix_degree v.property).trans octicCutoff_degree)).mp
    v.property
  have hf (x : PrefixExponent octicCutoff) :
      (retainedFinsupp octicCutoff x : Fin 3 → ℕ) = x.val :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  have hsum : α 0 = u.val 0 + v.val 0 := by
    change i.val.val 0 = _
    rw [hu]
    exact congrArg₂ Nat.add (congrFun (hf u) 0) (congrFun (hf v) 0)
  have ht : α 0 = (α 0 - 2) + 2 := by omega
  rw [octicSparseDatum_basis]
  change ∃ v : ℚ, functional (MvPolynomial.monomial α 1) = v
  have hmon : MvPolynomial.monomial α (1 : ℝ) =
      basisMonomial ((α 0 - 2) + 2, α 1, α 2) := by
    unfold basisMonomial
    exact congrArg (fun e ↦ MvPolynomial.monomial e (1 : ℝ))
      (hα.trans (congrArg (fun v ↦ powers (v, α 1, α 2)) ht))
  rw [hmon, functional_sparse]
  exact datum_rational _ _ _

/-- In actual octic level seven, rational sparse data belong to the projective
restriction but have no positive representing measure. -/
theorem octic_rational_strict_inclusion :
    ∃ l : ProductCoords octicCutoff →L[ℝ] ℝ,
      l ∈ sparseProjectiveImage octicCutoff ∧ l ∉ sparseMomentImage octicCutoff ∧
        ∀ i : ProductExponent octicCutoff, ∃ q : ℚ, l (sparseBasis octicCutoff i) = q :=
  ⟨octicSparseDatum, octicSparseDatum_mem_projective,
    octicSparseDatum_not_mem_moment, octicSparseDatum_rational⟩

end

end SparseMomentExtension
