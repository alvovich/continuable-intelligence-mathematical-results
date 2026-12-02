import RealAlgebraicEffective.CompiledProjection

/-! # Exact rational coefficient specialization before the existing root query

The accepted term fold clears positive denominators. The resulting represented integer term
is then read by the existing polynomial normalizer; no root or sign oracle is introduced.
-/

namespace RealAlgebraicEffective.RationalSpecialization
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledQueries Submission.Helpers Polynomial

/-- A represented integer numerator and its derived, strictly positive denominator. -/
structure ScaledTerm where
  numerator : TermData
  denominator : ℕ
  positive : 0 < denominator

namespace ScaledTerm

def coordinate : ScaledTerm := ⟨.var 0, 1, by decide⟩
def integer (z : ℤ) : ScaledTerm := ⟨.const z, 1, by decide⟩
def rational (q : ℚ) : ScaledTerm := ⟨.const q.num, q.den, q.den_pos⟩

def add (a b : ScaledTerm) : ScaledTerm :=
  ⟨.add (.mul (.const (b.denominator : ℤ)) a.numerator)
    (.mul (.const (a.denominator : ℤ)) b.numerator),
    a.denominator * b.denominator, Nat.mul_pos a.positive b.positive⟩

def mul (a b : ScaledTerm) : ScaledTerm :=
  ⟨.mul a.numerator b.numerator, a.denominator * b.denominator,
    Nat.mul_pos a.positive b.positive⟩

def neg (a : ScaledTerm) : ScaledTerm := ⟨.neg a.numerator, a.denominator, a.positive⟩

theorem add_eval (a b : ScaledTerm) (env : ℕ → ℝ) :
    (add a b).numerator.raw.eval env =
      (b.denominator : ℝ) * a.numerator.raw.eval env +
      (a.denominator : ℝ) * b.numerator.raw.eval env := by
  simp [add, TermData.add, TermData.mul, TermData.const, Term.eval]

theorem mul_eval (a b : ScaledTerm) (env : ℕ → ℝ) :
    (mul a b).numerator.raw.eval env = a.numerator.raw.eval env * b.numerator.raw.eval env := rfl

theorem neg_eval (a : ScaledTerm) (env : ℕ → ℝ) :
    (neg a).numerator.raw.eval env = -a.numerator.raw.eval env := rfl

end ScaledTerm

/-- Substitute the actual rational parameters, retaining only the distinguished variable. -/
def specializeTerm (v : ℕ → ℚ) (t : TermData) : ScaledTerm :=
  termFold (fun i => match i with
      | 0 => ScaledTerm.coordinate
      | n + 1 => ScaledTerm.rational (v n)) ScaledTerm.integer
    (fun _ _ => ScaledTerm.add) (fun _ _ => ScaledTerm.mul) (fun _ => ScaledTerm.neg) t

theorem specializeTerm_eval (v : ℕ → ℚ) (t : TermData) (x : ℝ) (env : ℕ → ℝ) :
    (specializeTerm v t).numerator.raw.eval (cons x env) =
      ((specializeTerm v t).denominator : ℝ) *
        t.raw.eval (cons x (Rat.castHom ℝ ∘ v)) := by
  rw [specializeTerm, termFold_eq_rec]
  generalize t.raw = r
  induction r with
  | var i =>
    cases i with
    | zero => simp [ScaledTerm.coordinate, TermData.var, Term.eval, cons]
    | succ n =>
      change (v n).num = ((v n).den : ℝ) * (v n : ℝ)
      rw [Rat.cast_def]
      field_simp
  | const z => simp [ScaledTerm.integer, TermData.const, Term.eval]
  | add a b ha hb =>
    rw [ScaledTerm.add_eval, ha, hb]
    simp only [ScaledTerm.add, Nat.cast_mul, Term.eval]
    ring
  | mul a b ha hb =>
    rw [ScaledTerm.mul_eval, ha, hb]
    simp only [ScaledTerm.mul, Nat.cast_mul, Term.eval]
    ring
  | neg a ha =>
    rw [ScaledTerm.neg_eval, ha]
    simp only [ScaledTerm.neg, Term.eval]
    ring

/-- Polynomial equality, not merely agreement at a supplied sample. -/
theorem specializeTerm_polynomial (v : ℕ → ℚ) (t : TermData) (env : ℕ → ℝ) :
    specialize env (termPoly (specializeTerm v t).numerator.raw) =
      Polynomial.C ((specializeTerm v t).denominator : ℝ) *
        specialize (Rat.castHom ℝ ∘ v) (termPoly t.raw) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_termPoly, eval_termPoly]
  exact specializeTerm_eval v t x env

/-- Nonzero scalar multiplication preserves the entire root multiset, also for zero input. -/
theorem specializeTerm_roots (v : ℕ → ℚ) (t : TermData) (env : ℕ → ℝ) :
    (specialize env (termPoly (specializeTerm v t).numerator.raw)).roots =
      (specialize (Rat.castHom ℝ ∘ v) (termPoly t.raw)).roots := by
  rw [specializeTerm_polynomial, Polynomial.roots_C_mul _
    (Nat.cast_ne_zero.mpr (specializeTerm v t).positive.ne')]

/-- Positive denominator clearing retains each of the three prescribed signs. -/
theorem specializeTerm_sign (v : ℕ → ℚ) (t : TermData) (x : ℝ) (env : ℕ → ℝ) :
    SignType.sign ((specializeTerm v t).numerator.raw.eval (cons x env)) =
      SignType.sign (t.raw.eval (cons x (Rat.castHom ℝ ∘ v))) := by
  rw [specializeTerm_eval, sign_mul,
    (sign_eq_one_iff.mpr (Nat.cast_pos.mpr (specializeTerm v t).positive)), one_mul]

/-- Keep list order, multiplicities and the original sign labels. -/
def specializeConditions (v : ℕ → ℚ) (cs : Conditions) : Conditions :=
  cs.map (fun c => ((specializeTerm v c.1).numerator, c.2))

theorem specializeConditions_meets (v : ℕ → ℚ) (cs : Conditions) (x : ℝ) (env : ℕ → ℝ) :
    meets (ExecutableQuery.conditionsMeaning (rawConditions (specializeConditions v cs))) env x ↔
      meets (ExecutableQuery.conditionsMeaning (rawConditions cs)) (Rat.castHom ℝ ∘ v) x := by
  simp only [meets, ExecutableQuery.conditionsMeaning, rawConditions, specializeConditions,
    List.map_map, Function.comp_def, List.forall_mem_map, eval_termPoly, specializeTerm_sign]

end RealAlgebraicEffective.RationalSpecialization
