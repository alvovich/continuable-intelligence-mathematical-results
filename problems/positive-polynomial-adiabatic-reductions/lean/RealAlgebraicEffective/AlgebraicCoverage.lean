import RealAlgebraicEffective.AlgebraicField
import RealAlgebraicEffective.AlgebraicWitness
import RealAlgebraicEffective.RootDescriptor
import RealAlgebraicEffective.RationalSpecialization

/-! # Exact algebraic domain of the coefficient representation

Algebraicity reuses decoded QE and the accepted algebraic witness theorem. Completeness is
representability of every real-algebraic number, not an algorithm from a semantic real input.
-/

namespace RealAlgebraicEffective.AlgebraicCoverage
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicQE
open CompiledSyntax CompiledQueries CompiledInput AlgebraicCode

private theorem empty_environment (x : Fin 1 → ℝ) :
    parameterEnvironment (∅ : Finset ℚ) x = cons (x 0) (fun _ => 0) := by
  funext j
  cases j <;> simp [parameterEnvironment, coefficientAt, cons]

theorem value_algebraic (a : Code) : IsAlgebraic ℚ (value a) := by
  let p : PolynomialFormula ℚ 1 := PolynomialFormula.decode ∅
    (CompiledElimination.eliminate a.formula).raw
  have hp (x : Fin 1 → ℝ) : p.Holds x ↔ Denotes a.formula (x 0) := by
    rw [PolynomialFormula.holds_decode ∅ _ (CompiledElimination.eliminate_isQF _),
      empty_environment, CompiledElimination.eliminate_holds]
    rfl
  obtain ⟨x, hxalg, hx⟩ := exists_algebraic_vector p
    ⟨fun _ => value a, (hp _).mpr (value_spec a)⟩
  have he := (denotes_iff a (x 0)).mp ((hp x).mp hx)
  exact he ▸ hxalg 0

theorem real_algebraic (a : AlgebraicField.Carrier) : IsAlgebraic ℚ (AlgebraicField.real a) := by
  induction a using Quotient.inductionOn
  exact value_algebraic _

theorem realEnv_nil : RootEncoding.realEnv [] = fun _ => 0 := by
  funext i
  simp [RootEncoding.realEnv, RootEncoding.coefficientEnv, tableEnvironment]

/-- Direct use of the already computed integer-coefficient root descriptor. -/
def ofDescriptor {cs : Conditions} (d : RootEncoding.RootDescriptor [] cs) : Code where
  formula := d.formula
  unique := by simpa only [realEnv_nil, Denotes] using d.unique

def sampleCode (cs : Conditions) : Option Code :=
  (RootEncoding.sampleConjunction [] cs).map ofDescriptor

theorem sampleCode_none_iff (cs : Conditions) :
    sampleCode cs = none ↔ ¬ ∃ x, RootEncoding.Meets cs (fun _ => 0) x := by
  rw [sampleCode, Option.map_eq_none_iff, RootEncoding.sampleConjunction_none_iff, realEnv_nil]

theorem sampleCode_original {cs : Conditions} {a : Code} (h : sampleCode cs = some a) :
    RootEncoding.Meets cs (fun _ => 0) (value a) := by
  cases hs : RootEncoding.sampleConjunction [] cs with
  | none => simp [sampleCode, hs] at h
  | some d =>
    have ha : ofDescriptor d = a := by
      simpa only [sampleCode, hs, Option.map_some, Option.some.injEq] using h
    subst a
    have hv := d.original (value (ofDescriptor d)) (by
      simpa only [realEnv_nil, Denotes, ofDescriptor] using value_spec (ofDescriptor d))
    simpa only [realEnv_nil] using hv

theorem code_of_singleton_conditions (cs : Conditions) (x : ℝ)
    (hx : RootEncoding.Meets cs (fun _ => 0) x)
    (hu : ∀ y, RootEncoding.Meets cs (fun _ => 0) y → y = x) :
    ∃ a : Code, sampleCode cs = some a ∧ value a = x := by
  cases h : sampleCode cs with
  | none => exact ((sampleCode_none_iff cs).mp h ⟨x, hx⟩).elim
  | some a => exact ⟨a, rfl, hu _ (sampleCode_original h)⟩

private theorem polynomial_input (p : Polynomial ℚ) :
    ∃ c : PolynomialInput ℚ 1, ∀ y : ℝ,
      c.raw.polynomial.eval₂ (algebraMap ℚ ℝ) (fun _ => y) = Polynomial.aeval y p := by
  induction p using Polynomial.induction_on with
  | C q =>
    exact ⟨PolynomialInput.coeff q, fun y => by
      simp [PolynomialInput.coeff, PolynomialCode.polynomial]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a.add b, fun y => by
      simp only [PolynomialInput.add, PolynomialCode.polynomial, MvPolynomial.eval₂_add,
        ha, hb, map_add]⟩
  | monomial n q hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a.mul (PolynomialInput.var 0), fun y => by
      simp [PolynomialInput.mul, PolynomialInput.var, PolynomialCode.polynomial, ha,
        pow_succ, mul_assoc]⟩

private theorem table_one (C : List ℚ) (y : ℝ) :
    tableEnvironment (C.map (algebraMap ℚ ℝ)) (fun _ : Fin 1 => y) =
      cons y (RootEncoding.realEnv C) := by
  funext i
  cases i with
  | zero => simp [tableEnvironment, cons]
  | succ i =>
    simp only [tableEnvironment, cons, Nat.succ_lt_succ_iff, Nat.not_lt_zero, ↓reduceDIte,
      Nat.add_sub_cancel, RootEncoding.realEnv, RootEncoding.coefficientEnv, Function.comp_apply,
      Nat.sub_zero, List.getElem?_map]
    cases C[i]? <;> simp

/-- Every rational polynomial has an integer represented numerator with a positive scale. -/
theorem integer_polynomial (p : Polynomial ℚ) :
    ∃ t : TermData, ∃ D : ℕ, 0 < D ∧ ∀ y : ℝ,
      t.raw.eval (cons y (fun _ => 0)) = (D : ℝ) * Polynomial.aeval y p := by
  obtain ⟨c, hc⟩ := polynomial_input p
  let t := c.term c.coefficients
  let s := RationalSpecialization.specializeTerm (RootEncoding.coefficientEnv c.coefficients) t
  refine ⟨s.numerator, s.denominator, s.positive, fun y => ?_⟩
  have hr := c.raw.term_correct c.coefficients (by
    rw [c.coefficients_correct]; exact fun _ h => h) (fun _ : Fin 1 => y)
  rw [← c.term_correct, table_one, hc] at hr
  change t.raw.eval (cons y (RootEncoding.realEnv c.coefficients)) = Polynomial.aeval y p at hr
  exact (RationalSpecialization.specializeTerm_eval _ _ y (fun _ => 0)).trans
    (congrArg ((s.denominator : ℝ) * ·) hr)

/-- A finite real root set admits rational separation of one member. This is only a
representability proof, never an interval-enumeration algorithm or runtime input oracle. -/
theorem finite_rational_isolation (s : Finset ℝ) (x : ℝ) :
    ∃ l u : ℚ, (l : ℝ) < x ∧ x < (u : ℝ) ∧
      ∀ y ∈ s, (l : ℝ) < y → y < (u : ℝ) → y = x := by
  classical
  let lo := insert (x - 1) (s.filter (· < x))
  let hi := insert (x + 1) (s.filter (x < ·))
  have hlo : lo.Nonempty := Finset.insert_nonempty _ _
  have hhi : hi.Nonempty := Finset.insert_nonempty _ _
  have hl : lo.max' hlo < x := (Finset.max'_lt_iff _ _).mpr (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · linarith
    · exact (Finset.mem_filter.mp hy).2)
  have hu : x < hi.min' hhi := (Finset.lt_min'_iff _ _).mpr (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · linarith
    · exact (Finset.mem_filter.mp hy).2)
  obtain ⟨l, hll, hlx⟩ := exists_rat_btwn hl
  obtain ⟨u, hxu, huu⟩ := exists_rat_btwn hu
  refine ⟨l, u, hlx, hxu, fun y hy hly hyu => ?_⟩
  rcases lt_trichotomy y x with hyx | he | hxy
  · have hm := lo.le_max' y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hyx⟩))
    linarith
  · exact he
  · have hm := hi.min'_le y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hxy⟩))
    linarith

private theorem below_positive (r : ℚ) (x : ℝ) :
    SignType.sign ((RootEncoding.belowRatTerm r).raw.eval (cons x (fun _ => 0))) = .pos ↔
      (r : ℝ) < x := by
  change SignType.sign _ = (1 : SignType) ↔ _
  rw [sign_eq_one_iff]
  change 0 < ((r.den : ℤ) : ℝ) * x + -(r.num : ℝ) ↔ _
  rw [← sub_eq_add_neg, sub_pos, Int.cast_natCast, Rat.cast_def,
    div_lt_iff₀ (Nat.cast_pos.mpr r.den_pos), mul_comm]

/-- Every real-algebraic value has a finite executable code in this same carrier. The
isolating rationals occur only in this existential coverage proof, not in an algorithm that
enumerates intervals or accepts a real-valued root oracle. -/
theorem code_complete (x : ℝ) (hx : IsAlgebraic ℚ x) : ∃ a : Code, value a = x := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  let P := p.map (algebraMap ℚ ℝ)
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hp
  have root_iff (y : ℝ) : P.IsRoot y ↔ Polynomial.aeval y p = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    rfl
  obtain ⟨t, D, hD, ht⟩ := integer_polynomial p
  let s := P.roots.toFinset
  obtain ⟨l, u, hl, hu, hiso⟩ := finite_rational_isolation s x
  let cs : Conditions := [(t, .zero), (RootEncoding.belowRatTerm l, .pos),
    (RootEncoding.belowRatTerm u, .neg)]
  have hcs (y : ℝ) : RootEncoding.Meets cs (fun _ => 0) y ↔
      Polynomial.aeval y p = 0 ∧ (l : ℝ) < y ∧ y < (u : ℝ) := by
    rw [RootEncoding.meets_iff]
    simp only [cs, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, forall_false,
      below_positive, RootEncoding.belowRatTerm_negative]
    change (SignType.sign (t.raw.eval (cons y (fun _ => 0))) = (0 : SignType) ∧ _) ↔ _
    rw [sign_eq_zero_iff, ht]
    simp only [mul_eq_zero, Nat.cast_eq_zero, hD.ne', false_or]
    tauto
  obtain ⟨a, _, ha⟩ := code_of_singleton_conditions cs x ((hcs x).mpr ⟨hpx, hl, hu⟩) (by
    intro y hy
    obtain ⟨hpy, hly, hyu⟩ := (hcs y).mp hy
    have hmem : y ∈ s := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP).mpr ((root_iff y).mpr hpy))
    exact hiso y hmem hly hyu)
  exact ⟨a, ha⟩

/-- The embedding has exactly the real-algebraic range, not only a rational subfield. -/
theorem real_range : Set.range AlgebraicField.real = {x : ℝ | IsAlgebraic ℚ x} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩; exact real_algebraic a
  · intro hx
    obtain ⟨a, ha⟩ := code_complete x hx
    exact ⟨AlgebraicField.ofCode a, ha⟩

noncomputable def rationalEmbedding : AlgebraicField.Carrier →ₐ[ℚ] ℝ where
  __ := AlgebraicField.embedding
  commutes' q := map_ratCast AlgebraicField.embedding q

instance : Algebra.IsAlgebraic ℚ AlgebraicField.Carrier :=
  ⟨fun a => (isAlgebraic_algHom_iff rationalEmbedding AlgebraicField.real_injective).mp
    (real_algebraic a)⟩

end RealAlgebraicEffective.AlgebraicCoverage
