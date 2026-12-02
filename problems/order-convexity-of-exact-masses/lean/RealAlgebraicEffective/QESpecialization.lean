import RealAlgebraicEffective.QELogic

/-! # Exact zero-specialization guards and the surviving polynomial family -/

namespace RealAlgebraicEffective.ExecutableQE
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial
open ExecutableQuery ExecutableSupport

noncomputable def coefficientValue (p : Term) (i : ℕ) : Term :=
  atZero (coefficientTerm i (SymbolicNormalForm.normalize p))

theorem coefficientValue_eval (p : Term) (i : ℕ) (env : Env) :
    (coefficientValue p i).eval env = coeffEval env ((termPoly p).coeff i) := by
  rw [coefficientValue, atZero_correct, ← eval_termPoly, coefficientTerm_correct,
    normalized_interpretation]
  simp only [specialize, map_C, eval_C]

noncomputable def specializesZero (p : Term) : Formula :=
  allFormulas ((List.range (termDegree p + 1)).map
    (fun i => .eq (coefficientValue p i) (.const 0)))

theorem specializesZero_isQF (p : Term) : (specializesZero p).IsQF := by
  apply allFormulas_isQF
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  trivial

theorem specializesZero_holds (p : Term) (env : Env) :
    (specializesZero p).Holds env ↔ specialize env (termPoly p) = 0 := by
  rw [specializesZero, allFormulas_holds]
  constructor
  · intro h
    ext i
    simp only [specialize, coeff_map, coeff_zero]
    by_cases hi : i < termDegree p + 1
    · have hh := h (.eq (coefficientValue p i) (.const 0))
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      change (coefficientValue p i).eval env = (0 : ℤ) at hh
      simpa only [coefficientValue_eval, Int.cast_zero] using hh
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [← termDegree_eq]; omega), map_zero]
  · intro hz f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    change (coefficientValue p i).eval env = (0 : ℤ)
    have hi := congrArg (fun q : ℝ[X] => q.coeff i) hz
    simpa only [coefficientValue_eval, specialize, coeff_map, coeff_zero,
      Int.cast_zero] using hi

/-- Deferred zero tests select exactly the nonzero specialized members, without powersets. -/
noncomputable def activeFamily : List Term → Guarded (List Term)
  | [] => .leaf []
  | p :: ps => .branch (specializesZero p) (specializesZero_isQF p)
      (fun _ => activeFamily ps) (fun _ => (activeFamily ps).map (p :: ·))

theorem activeFamily_meaning (ps : List Term) (env : Env) :
    (activeFamily ps).meaning env = ps.filter (fun p => specialize env (termPoly p) ≠ 0) := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (if (specializesZero p).Holds env then (activeFamily ps).meaning env
      else ((activeFamily ps).map (p :: ·)).meaning env) = _
    rw [Guarded.meaning_map, ih]
    by_cases hz : specialize env (termPoly p) = 0 <;>
      simp [specializesZero_holds, hz]

noncomputable def productTerm : List Term → Term
  | [] => .const 1
  | p :: ps => .mul p (productTerm ps)

theorem productTerm_correct (ps : List Term) :
    termPoly (productTerm ps) = (ps.map termPoly).prod := by
  induction ps with
  | nil => simp [productTerm, termPoly]
  | cons p ps ih => simp only [productTerm, termPoly, List.map_cons, List.prod_cons, ih]

end RealAlgebraicEffective.ExecutableQE
