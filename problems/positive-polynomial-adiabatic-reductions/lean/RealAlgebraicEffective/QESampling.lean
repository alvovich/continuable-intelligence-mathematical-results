import RealAlgebraicEffective.QESpecialization

/-! # The existing critical polynomial represented by computable term data -/

namespace RealAlgebraicEffective.ExecutableQE
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial
open ExecutableQuery ExecutableSupport

/-- Same polynomial as `samplePoly`, with a symbolic degree bound valid at every specialization. -/
noncomputable def sampleTerm (p : Term) : Term :=
  .mul p (.add (.mul (.add (termPower (.var 0) 2) (.const 1)) (derivativeTerm p))
    (.neg (.mul (.const (termDegree p + 1)) (.mul (.var 0) p))))

theorem sampleTerm_specializes (p : Term) (env : Env) :
    specialize env (termPoly (sampleTerm p)) =
      samplePoly (specialize env (termPoly p)) (termPoly p).natDegree := by
  simp only [sampleTerm, termPoly, termPower_correct, derivativeTerm_correct, termDegree_eq,
    samplePoly, criticalPoly, specialize, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_neg, Polynomial.map_pow, map_X, map_C, derivative_map]
  simp [coeffEval, sub_eq_add_neg]

theorem specialize_productTerm (ps : List Term) (env : Env) :
    specialize env (termPoly (productTerm ps)) =
      ∏ i : Fin ps.length, specialize env (termPoly ps[i]) := by
  rw [productTerm_correct]
  change (Polynomial.mapRingHom (coeffEval env)) ((ps.map termPoly).prod) = _
  rw [map_list_prod, List.map_map]
  change (ps.map (fun p => specialize env (termPoly p))).prod = _
  rw [← List.ofFn_getElem_eq_map ps (fun p => specialize env (termPoly p))]
  exact List.prod_ofFn

/-- Direct instance of the existing same-sign root theorem, including an empty family. -/
theorem sampleTerm_covers (ps : List Term) (env : Env)
    (hp : ∀ p ∈ ps, specialize env (termPoly p) ≠ 0) (x : ℝ) :
    ∃ y ∈ (specialize env (termPoly (sampleTerm (productTerm ps)))).roots.toFinset,
      ∀ p ∈ ps, SignType.sign ((specialize env (termPoly p)).eval y) =
        SignType.sign ((specialize env (termPoly p)).eval x) := by
  have hprod := specialize_productTerm ps env
  have hdeg : (∏ i : Fin ps.length, specialize env (termPoly ps[i])).natDegree ≤
      (termPoly (productTerm ps)).natDegree := by
    rw [← hprod]
    exact natDegree_map_le
  obtain ⟨y, hy, hs⟩ := exists_root_same_sign
    (fun i : Fin ps.length => specialize env (termPoly ps[i]))
    (fun i => hp _ (List.getElem_mem _)) (termPoly (productTerm ps)).natDegree hdeg x
  refine ⟨y, ?_, ?_⟩
  · simpa only [sampleTerm_specializes, hprod] using hy
  · intro p hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hi' : ps[i] = p := hi
    simpa only [hi'] using hs i

/-- Original signs are preserved after removing exactly the specialized zero polynomials. -/
theorem active_sample_meets (cs : Conditions) (env : Env) (x : ℝ)
    (hx : meets (conditionsMeaning cs) env x) :
    ∃ y ∈ (specialize env (termPoly
      (sampleTerm (productTerm ((activeFamily (cs.map Prod.fst)).meaning env))))).roots.toFinset,
      meets (conditionsMeaning cs) env y := by
  classical
  let ps := (activeFamily (cs.map Prod.fst)).meaning env
  have hps : ∀ p, p ∈ ps ↔ p ∈ cs.map Prod.fst ∧ specialize env (termPoly p) ≠ 0 := by
    intro p
    simp [ps, activeFamily_meaning]
  obtain ⟨y, hy, hs⟩ := sampleTerm_covers ps env (fun p hp => ((hps p).mp hp).2) x
  refine ⟨y, hy, ?_⟩
  intro c hc
  obtain ⟨⟨p, s⟩, hm, rfl⟩ := List.mem_map.mp hc
  have hsource : (termPoly p, s) ∈ conditionsMeaning cs :=
    List.mem_map.mpr ⟨(p, s), hm, rfl⟩
  have hsign := hx _ hsource
  by_cases hz : specialize env (termPoly p) = 0
  · simpa only [hz, eval_zero] using hsign
  · exact (hs p ((hps p).mpr ⟨List.mem_map.mpr ⟨(p, s), hm, rfl⟩, hz⟩)).trans hsign

end RealAlgebraicEffective.ExecutableQE
