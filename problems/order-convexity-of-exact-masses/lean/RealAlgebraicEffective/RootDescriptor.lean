import RealAlgebraicEffective.RootDescriptorSyntax
import RealAlgebraicEffective.RationalSpecialization
import RealAlgebraicEffective.Representation
import Mathlib.FieldTheory.AlgebraicClosure

/-! # A computed singleton descriptor for a rational sign conjunction

A one-variable conjunction of sign conditions with rational coefficients is feasible exactly when
the computation returns a descriptor of a single real-algebraic point satisfying it.
The returned data is a formula; no real root is computed by classical choice. Existing critical
sampling and represented QE supply the proof and decision. The coefficient table is unchanged.
-/

namespace RealAlgebraicEffective.RootEncoding
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledQueries Submission.Helpers Polynomial

/-- The finite original rational table, with the existing zero default outside its support. -/
def coefficientEnv (C : List ℚ) : ℕ → ℚ := tableEnvironment C (Fin.elim0 : Fin 0 → ℚ)

noncomputable def realEnv (C : List ℚ) : ℕ → ℝ := Rat.castHom ℝ ∘ coefficientEnv C

/-- The actual guarded computation, with an unreachable totalization branch. -/
def activeTerms (C : List ℚ) (cs : Conditions) : List TermData :=
  ((CompiledProjection.activeFamily (cs.map Prod.fst)).evalExact (coefficientEnv C)).getD []

theorem activeTerms_exact (C : List ℚ) (cs : Conditions) :
    (CompiledProjection.activeFamily (cs.map Prod.fst)).evalExact (coefficientEnv C) =
      some (activeTerms C cs) := by
  have h := GuardCode.evalExact_correct (Rat.castHom ℝ) (Rat.cast_strictMono (K := ℝ))
    (coefficientEnv C) (CompiledProjection.activeFamily_represents (cs.map Prod.fst))
  rw [activeTerms, h]
  rfl

theorem activeTerms_raw (C : List ℚ) (cs : Conditions) :
    CompiledProjection.rawTerms (activeTerms C cs) =
      (ExecutableQE.activeFamily ((rawConditions cs).map Prod.fst)).meaning (realEnv C) := by
  have h := GuardCode.evalExact_correct (Rat.castHom ℝ) (Rat.cast_strictMono (K := ℝ))
    (coefficientEnv C) (CompiledProjection.activeFamily_represents (cs.map Prod.fst))
  have he : activeTerms C cs =
      (CompiledProjection.familyModel (cs.map Prod.fst)).meaning (realEnv C) := by
    rw [activeTerms_exact] at h
    exact Option.some.inj h
  rw [he, ← Guarded.meaning_map CompiledProjection.rawTerms
    (CompiledProjection.familyModel (cs.map Prod.fst)) (realEnv C),
    CompiledProjection.familyModel_raw]
  congr 2
  simp only [CompiledProjection.rawTerms, rawConditions, List.map_map, Function.comp_def]

/-- The computed critical polynomial syntax used by the accepted projection. -/
def criticalTerm (C : List ℚ) (cs : Conditions) : TermData :=
  CompiledProjection.sampleTerm (CompiledProjection.productTerm (activeTerms C cs))

theorem criticalTerm_raw (C : List ℚ) (cs : Conditions) :
    (criticalTerm C cs).raw = ExecutableQE.sampleTerm (ExecutableQE.productTerm
      ((ExecutableQE.activeFamily ((rawConditions cs).map Prod.fst)).meaning (realEnv C))) := by
  rw [criticalTerm, CompiledProjection.sampleTerm_raw, CompiledProjection.productTerm_raw,
    activeTerms_raw]

noncomputable def criticalPolynomial (C : List ℚ) (cs : Conditions) : ℝ[X] :=
  specialize (realEnv C) (termPoly (criticalTerm C cs).raw)

theorem criticalPolynomial_ne_zero (C : List ℚ) (cs : Conditions) :
    criticalPolynomial C cs ≠ 0 := by
  classical
  let ps := (ExecutableQE.activeFamily ((rawConditions cs).map Prod.fst)).meaning (realEnv C)
  have hp : ∀ p ∈ ps, specialize (realEnv C) (termPoly p) ≠ 0 := by
    intro p h
    have hh := h
    simp only [ps, ExecutableQE.activeFamily_meaning, List.mem_filter,
      decide_eq_true_eq] at hh
    exact hh.2
  rw [criticalPolynomial, criticalTerm_raw, ExecutableQE.sampleTerm_specializes]
  apply samplePoly_ne_zero
  · rw [ExecutableQE.specialize_productTerm]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp _ (List.getElem_mem _))
  · exact natDegree_map_le

theorem critical_covers (C : List ℚ) (cs : Conditions)
    (h : ∃ x, Meets cs (realEnv C) x) :
    ∃ x ∈ (criticalPolynomial C cs).roots.toFinset, Meets cs (realEnv C) x := by
  obtain ⟨x, hx⟩ := h
  have hs := ExecutableQE.active_sample_meets (rawConditions cs) (realEnv C) x hx
  simpa only [criticalPolynomial, criticalTerm_raw, Meets] using hs

/-- The finite admissible critical-root set has a least point, even for an open original set. -/
theorem leastFormula_unique (C : List ℚ) (cs : Conditions)
    (h : ∃ x, Meets cs (realEnv C) x) :
    ∃! x, (leastFormula cs (criticalTerm C cs)).raw.Holds (cons x (realEnv C)) := by
  classical
  let S := (criticalPolynomial C cs).roots.toFinset.filter (Meets cs (realEnv C))
  have memS (x : ℝ) : x ∈ S ↔
      Meets cs (realEnv C) x ∧ (criticalTerm C cs).raw.eval (cons x (realEnv C)) = 0 := by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots (criticalPolynomial_ne_zero C cs)]
    change (criticalPolynomial C cs).eval x = 0 ∧ _ ↔ _
    rw [criticalPolynomial, eval_termPoly]
    exact and_comm
  have hn : S.Nonempty := by
    obtain ⟨x, hx, hm⟩ := critical_covers C cs h
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hm⟩⟩
  refine ⟨S.min' hn, (leastFormula_holds _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (memS _).mp (Finset.min'_mem S hn)
  · intro y hy
    exact Finset.min'_le S y ((memS y).mpr hy)
  · intro y hy
    have hh := (leastFormula_holds _ _ _ _).mp hy
    exact le_antisymm (hh.2 _ ((memS _).mp (Finset.min'_mem S hn)))
      (Finset.min'_le S y ((memS y).mpr hh.1))

/-- Rational polynomial interpretation is used only inside the algebraicity proof. -/
noncomputable def rationalPolynomial (C : List ℚ) (t : Term) : ℚ[X] :=
  evalTerm (fun i => match i with | 0 => X | n + 1 => Polynomial.C (coefficientEnv C n)) t

theorem rationalPolynomial_map (C : List ℚ) (t : Term) :
    (rationalPolynomial C t).map (Rat.castHom ℝ) = specialize (realEnv C) (termPoly t) := by
  induction t with
  | var i =>
    cases i <;> simp [rationalPolynomial, evalTerm, termPoly, specialize, coeffEval, realEnv]
  | const z => simp [rationalPolynomial, evalTerm, termPoly, specialize, coeffEval]
  | add a b ha hb =>
    simpa only [rationalPolynomial, evalTerm, Polynomial.map_add, termPoly, specialize] using
      congrArg₂ (· + ·) ha hb
  | mul a b ha hb =>
    simpa only [rationalPolynomial, evalTerm, Polynomial.map_mul, termPoly, specialize] using
      congrArg₂ (· * ·) ha hb
  | neg a ha =>
    simpa only [rationalPolynomial, evalTerm, Polynomial.map_neg, termPoly, specialize] using
      congrArg Neg.neg ha

theorem critical_algebraic (C : List ℚ) (cs : Conditions) (x : ℝ)
    (hx : (criticalTerm C cs).raw.eval (cons x (realEnv C)) = 0) : IsAlgebraic ℚ x := by
  refine ⟨rationalPolynomial C (criticalTerm C cs).raw, ?_, ?_⟩
  · intro h
    have he := rationalPolynomial_map C (criticalTerm C cs).raw
    rw [h, Polynomial.map_zero] at he
    exact criticalPolynomial_ne_zero C cs he.symm
  · rw [← Polynomial.eval_map_algebraMap]
    have he : algebraMap ℚ ℝ = Rat.castHom ℝ := Subsingleton.elim _ _
    rw [he, rationalPolynomial_map, eval_termPoly]
    exact hx

/-- Specialize actual coefficients before the accepted deferred root query. The original H
is scaled by a positive constant, preserving its complete root multiset. -/
def rootExists (C : List ℚ) (H : TermData) (cs : Conditions) : Bool :=
  let v := coefficientEnv C
  let p := (RationalSpecialization.specializeTerm v H).numerator
  let conditions := RationalSpecialization.specializeConditions v cs
  (((constrainedTree p conditions (.const 1)).evalExact v).map
    (fun q => decide (0 < q))).getD false

theorem rootExists_correct (C : List ℚ) (H : TermData) (cs : Conditions) :
    rootExists C H cs = true ↔
      ∃ x ∈ (specialize (realEnv C) (termPoly H.raw)).roots.toFinset,
        Meets cs (realEnv C) x := by
  let p := (RationalSpecialization.specializeTerm (coefficientEnv C) H).numerator
  let conditions := RationalSpecialization.specializeConditions (coefficientEnv C) cs
  have he := GuardCode.evalExact_correct (Rat.castHom ℝ) (Rat.cast_strictMono (K := ℝ))
    (coefficientEnv C) (constrainedTree_represents p conditions (.const 1))
  have hs := ExecutableQuery.rootMeetsFormula_holds p.raw (rawConditions conditions) (realEnv C)
  rw [ExecutableQuery.rootMeetsFormula, Guarded.fiber_holds, Guarded.meaning_map,
    decide_eq_true_eq] at hs
  have roots := RationalSpecialization.specializeTerm_roots (coefficientEnv C) H (realEnv C)
  change (specialize (realEnv C) (termPoly p.raw)).roots =
    (specialize (realEnv C) (termPoly H.raw)).roots at roots
  rw [roots] at hs
  have conditions_eq (x : ℝ) :
      meets (ExecutableQuery.conditionsMeaning (rawConditions conditions)) (realEnv C) x ↔
        Meets cs (realEnv C) x :=
    RationalSpecialization.specializeConditions_meets (coefficientEnv C) cs x (realEnv C)
  simp only [conditions_eq] at hs
  change (((constrainedTree p conditions (.const 1)).evalExact (coefficientEnv C)).map
    (fun q => decide (0 < q))).getD false = true ↔ _
  rw [he]
  simpa only [Option.map_some, Option.getD_some, realEnv, TermData.const,
    decide_eq_true_eq] using hs

/-- Feasibility samples the original computed H, retaining all original sign conditions. -/
def feasible (C : List ℚ) (cs : Conditions) : Bool := rootExists C (criticalTerm C cs) cs

theorem feasible_correct (C : List ℚ) (cs : Conditions) :
    feasible C cs = true ↔ ∃ x, Meets cs (realEnv C) x := by
  rw [feasible, rootExists_correct]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, critical_covers C cs⟩

/-- Finite code with semantic certificates, without a real-valued data field. -/
structure RootDescriptor (C : List ℚ) (cs : Conditions) where
  formula : FormulaData
  origin : formula = leastFormula cs (criticalTerm C cs)
  unique : ∃! x, formula.raw.Holds (cons x (realEnv C))
  algebraic : ∀ x, formula.raw.Holds (cons x (realEnv C)) → IsAlgebraic ℚ x
  original : ∀ x, formula.raw.Holds (cons x (realEnv C)) → Meets cs (realEnv C) x

/-- Return a singleton descriptor exactly when the original conjunction is feasible. -/
def sampleConjunction (C : List ℚ) (cs : Conditions) : Option (RootDescriptor C cs) :=
  if h : feasible C cs = true then
    some {
      formula := leastFormula cs (criticalTerm C cs)
      origin := rfl
      unique := leastFormula_unique C cs ((feasible_correct C cs).mp h)
      algebraic := fun x hx => critical_algebraic C cs x
        ((leastFormula_holds _ _ _ _).mp hx).1.2
      original := fun _ hx => ((leastFormula_holds _ _ _ _).mp hx).1.1 }
  else none

theorem sampleConjunction_none_iff (C : List ℚ) (cs : Conditions) :
    sampleConjunction C cs = none ↔ ¬ ∃ x, Meets cs (realEnv C) x := by
  by_cases h : feasible C cs = true
  · have he := (feasible_correct C cs).mp h
    simp [sampleConjunction, h, he]
  · have hn : ¬ ∃ x, Meets cs (realEnv C) x := mt (feasible_correct C cs).mpr h
    simp [sampleConjunction, h, hn]

/-- A rational threshold uses integer syntax and its own positive denominator. -/
def belowRatTerm (r : ℚ) : TermData :=
  .add (.mul (.const (r.den : ℤ)) (.var 0)) (.neg (.const r.num))

theorem belowRatTerm_negative (r : ℚ) (env : ℕ → ℝ) (x : ℝ) :
    SignType.sign ((belowRatTerm r).raw.eval (cons x env)) = .neg ↔ x < (r : ℝ) := by
  change SignType.sign _ = (-1 : SignType) ↔ _
  rw [sign_eq_neg_one_iff]
  change ((r.den : ℤ) : ℝ) * x + -(r.num : ℝ) < 0 ↔ x < (r : ℝ)
  rw [← sub_eq_add_neg, sub_neg, Int.cast_natCast, Rat.cast_def,
    lt_div_iff₀ (Nat.cast_pos.mpr r.den_pos), mul_comm]

theorem meets_belowRat (cs : Conditions) (r : ℚ) (env : ℕ → ℝ) (x : ℝ) :
    Meets ((belowRatTerm r, .neg) :: cs) env x ↔ x < (r : ℝ) ∧ Meets cs env x := by
  simp only [meets_iff, List.mem_cons, forall_eq_or_imp]
  rw [belowRatTerm_negative]

/-- Test the original critical H with an extra threshold atom; H is never resampled. -/
def compareRat {C : List ℚ} {cs : Conditions} (_d : RootDescriptor C cs) (r : ℚ) : Bool :=
  rootExists C (criticalTerm C cs) ((belowRatTerm r, .neg) :: cs)

theorem compareRat_correct {C : List ℚ} {cs : Conditions} (d : RootDescriptor C cs) (r : ℚ) :
    compareRat d r = true ↔
      ∃ x, d.formula.raw.Holds (cons x (realEnv C)) ∧ x < (r : ℝ) := by
  rw [compareRat, rootExists_correct]
  have hd (x : ℝ) : d.formula.raw.Holds (cons x (realEnv C)) ↔
      (Meets cs (realEnv C) x ∧ (criticalTerm C cs).raw.eval (cons x (realEnv C)) = 0) ∧
      ∀ y, (Meets cs (realEnv C) y ∧
        (criticalTerm C cs).raw.eval (cons y (realEnv C)) = 0) → x ≤ y := by
    rw [d.origin]
    exact leastFormula_holds _ _ _ _
  have hr (x : ℝ) :
      x ∈ (specialize (realEnv C) (termPoly (criticalTerm C cs).raw)).roots.toFinset ↔
        (criticalTerm C cs).raw.eval (cons x (realEnv C)) = 0 := by
    rw [Multiset.mem_toFinset]
    change x ∈ (criticalPolynomial C cs).roots ↔ _
    rw [Polynomial.mem_roots (criticalPolynomial_ne_zero C cs)]
    change (specialize (realEnv C) (termPoly (criticalTerm C cs).raw)).eval x = 0 ↔ _
    rw [eval_termPoly]
  constructor
  · rintro ⟨y, hy, hm⟩
    obtain ⟨hyr, hym⟩ := (meets_belowRat cs r (realEnv C) y).mp hm
    obtain ⟨x, hx, _⟩ := d.unique
    exact ⟨x, hx, lt_of_le_of_lt (((hd x).mp hx).2 y ⟨hym, (hr y).mp hy⟩) hyr⟩
  · rintro ⟨x, hx, hxr⟩
    have hh := (hd x).mp hx
    exact ⟨x, (hr x).mpr hh.1.2, (meets_belowRat cs r (realEnv C) x).mpr ⟨hxr, hh.1.1⟩⟩

/-- Comparison is about that same unique point, not an independently supplied witness. -/
theorem compareRat_point {C : List ℚ} {cs : Conditions} (d : RootDescriptor C cs)
    (x : ℝ) (hx : d.formula.raw.Holds (cons x (realEnv C))) (r : ℚ) :
    compareRat d r = true ↔ x < (r : ℝ) := by
  rw [compareRat_correct]
  obtain ⟨z, _, hz⟩ := d.unique
  constructor
  · rintro ⟨y, hy, hr⟩
    have he : y = x := (hz y hy).trans (hz x hx).symm
    simpa only [he] using hr
  · exact fun hr => ⟨x, hx, hr⟩

end RealAlgebraicEffective.RootEncoding
