import RealAlgebraicEffective.CompiledPolynomial

/-! # Existing term transformations on represented syntax

These operations retain the old syntax equations. Exact heights are computed by constructors;
no real parameter is evaluated when constructing a symbolic guard.
-/

namespace RealAlgebraicEffective.CompiledTermOperations
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledPolynomial

/-- The old zero substitution, including the original shift of free parameters. -/
def atZero (t : TermData) : TermData :=
  termFold (fun i => match i with | 0 => .const 0 | j + 1 => .var j)
    .const (fun _ _ => .add) (fun _ _ => .mul) (fun _ => .neg) t

theorem atZero_raw (t : TermData) : (atZero t).raw = ExecutableQuery.atZero t.raw := by
  rw [atZero, termFold_eq_rec]
  induction t.raw with
  | var i => cases i <;> rfl
  | const z => rfl
  | add a b ha hb => exact congrArg₂ Term.add ha hb
  | mul a b ha hb => exact congrArg₂ Term.mul ha hb
  | neg a ha => exact congrArg Term.neg ha

/-- Copy and derivative are obtained in one traversal, so product factors retain their metadata. -/
def derivativePair (t : TermData) : TermData × TermData :=
  termFold (fun i => (.var i, .const (if i = 0 then 1 else 0)))
    (fun z => (.const z, .const 0))
    (fun _ _ a b => (.add a.1 b.1, .add a.2 b.2))
    (fun _ _ a b => (.mul a.1 b.1, .add (.mul a.2 b.1) (.mul a.1 b.2)))
    (fun _ a => (.neg a.1, .neg a.2)) t

theorem derivativePair_raw (t : TermData) :
    (derivativePair t).1.raw = t.raw ∧
    (derivativePair t).2.raw = ExecutableQuery.derivativeTerm t.raw := by
  rw [derivativePair, termFold_eq_rec]
  induction t.raw with
  | var i => cases i <;> simp [ExecutableQuery.derivativeTerm, TermData.var, TermData.const]
  | const z => exact ⟨rfl, rfl⟩
  | add a b ha hb =>
    exact ⟨congrArg₂ Term.add ha.1 hb.1, congrArg₂ Term.add ha.2 hb.2⟩
  | mul a b ha hb =>
    exact ⟨congrArg₂ Term.mul ha.1 hb.1,
      congrArg₂ Term.add (congrArg₂ Term.mul ha.2 hb.1) (congrArg₂ Term.mul ha.1 hb.2)⟩
  | neg a ha => exact ⟨congrArg Term.neg ha.1, congrArg Term.neg ha.2⟩

def derivativeTerm (t : TermData) : TermData := (derivativePair t).2

theorem derivativeTerm_raw (t : TermData) :
    (derivativeTerm t).raw = ExecutableQuery.derivativeTerm t.raw :=
  (derivativePair_raw t).2

def leadingValue (p : TermData) : TermData := atZero (leadingTerm p)

theorem leadingValue_raw (p : TermData) :
    (leadingValue p).raw = ExecutableQuery.leadingValue p.raw := by
  rw [leadingValue, atZero_raw, leadingTerm_raw]; rfl

def zeroGuard (p : TermData) : FormulaData := .eq (leadingValue p) (.const 0)
def negativeGuard (p : TermData) : FormulaData := .lt (leadingValue p) (.const 0)

theorem zeroGuard_raw (p : TermData) : (zeroGuard p).raw = ExecutableQuery.zeroGuard p.raw := by
  change Formula.eq (leadingValue p).raw (.const 0) = _
  rw [leadingValue_raw]; rfl

theorem negativeGuard_raw (p : TermData) :
    (negativeGuard p).raw = ExecutableQuery.negativeGuard p.raw := by
  change Formula.lt (leadingValue p).raw (.const 0) = _
  rw [leadingValue_raw]; rfl

theorem zeroGuard_isQF (p : TermData) : (zeroGuard p).raw.IsQF := trivial
theorem negativeGuard_isQF (p : TermData) : (negativeGuard p).raw.IsQF := trivial

def eraseLeadingTerm (t : TermData) : TermData :=
  .add t (.neg (.mul (leadingTerm t) (powerData (.var 0) (termDegree t))))

theorem eraseLeadingTerm_raw (t : TermData) :
    (eraseLeadingTerm t).raw = ExecutableSupport.eraseLeadingTerm t.raw := by
  change Term.add t.raw (Term.neg (Term.mul (leadingTerm t).raw
    (powerData (.var 0) (termDegree t)).raw)) = _
  rw [leadingTerm_raw, powerData_raw, termDegree_eq]
  rfl

def cancellationMultiplier (p q : TermData) : TermData :=
  .mul (leadingTerm q) (powerData (.var 0) (termDegree q - termDegree p))

theorem cancellationMultiplier_raw (p q : TermData) :
    (cancellationMultiplier p q).raw = ExecutableSupport.cancellationMultiplier p.raw q.raw := by
  change Term.mul (leadingTerm q).raw (powerData (.var 0) _).raw = _
  rw [leadingTerm_raw, powerData_raw, termDegree_eq, termDegree_eq]
  rfl

def cancellationDividend (p q : TermData) : TermData :=
  .add (.mul (leadingTerm p) q) (.neg (.mul (cancellationMultiplier p q) p))

theorem cancellationDividend_raw (p q : TermData) :
    (cancellationDividend p q).raw = ExecutableSupport.cancellationDividend p.raw q.raw := by
  change Term.add (Term.mul (leadingTerm p).raw q.raw)
    (Term.neg (Term.mul (cancellationMultiplier p q).raw p.raw)) = _
  rw [leadingTerm_raw, cancellationMultiplier_raw]; rfl

/-- The same finite remainder data, with metadata on both returned terms. -/
structure EvenRemainder where
  exponent : ℕ
  quotient : TermData
  remainder : TermData

def EvenRemainder.raw (w : EvenRemainder) : ExecutableSupport.EvenRemainder :=
  ⟨w.exponent, w.quotient.raw, w.remainder.raw⟩

/-- The original degree recursion, expressed through the compiled natural recursor. -/
def evenAux (p : TermData) : ℕ → TermData → EvenRemainder :=
  Nat.rec (fun q => ⟨0, .const 0, q⟩) (fun _ rec q =>
    if termIsZero q = true then ⟨0, .const 0, .const 0⟩
    else if termDegree q < termDegree p then ⟨0, .const 0, q⟩
    else
      let a := cancellationMultiplier p q
      let w := rec (cancellationDividend p q)
      ⟨w.exponent + 1,
        .add (.mul (powerData (leadingTerm p) (2 * w.exponent + 1)) a)
          (.mul (leadingTerm p) w.quotient),
        .mul (leadingTerm p) w.remainder⟩)

theorem evenAux_raw (p q : TermData) (n : ℕ) :
    (evenAux p n q).raw = ExecutableSupport.evenAux p.raw n q.raw := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change EvenRemainder.raw (if termIsZero q = true then ⟨0, .const 0, .const 0⟩
      else if termDegree q < termDegree p then ⟨0, .const 0, q⟩ else
        let w := evenAux p n (cancellationDividend p q)
        ⟨w.exponent + 1,
          .add (.mul (powerData (leadingTerm p) (2 * w.exponent + 1))
            (cancellationMultiplier p q)) (.mul (leadingTerm p) w.quotient),
          .mul (leadingTerm p) w.remainder⟩) = _
    rw [ExecutableSupport.evenAux]
    simp only [termIsZero_eq, termDegree_eq]
    split_ifs with hz hd
    · rfl
    · rfl
    · have hw := ih (cancellationDividend p q)
      rw [cancellationDividend_raw] at hw
      have he := congrArg ExecutableSupport.EvenRemainder.exponent hw
      have hq := congrArg ExecutableSupport.EvenRemainder.quotient hw
      have hr := congrArg ExecutableSupport.EvenRemainder.remainder hw
      simp only [EvenRemainder.raw] at he hq hr
      change ExecutableSupport.EvenRemainder.mk _ _ _ =
        ExecutableSupport.EvenRemainder.mk _ _ _
      congr 1
      · exact congrArg (· + 1) he
      · change Term.add (Term.mul (powerData (leadingTerm p) _).raw
          (cancellationMultiplier p q).raw) (Term.mul (leadingTerm p).raw _) = _
        rw [powerData_raw, leadingTerm_raw, cancellationMultiplier_raw, hq, he]
      · change Term.mul (leadingTerm p).raw _ = _
        rw [leadingTerm_raw, hr]

def evenPseudoRemainder (p q : TermData) : Option EvenRemainder :=
  if 0 < termDegree p then some (evenAux p (termDegree q + 1) q) else none

theorem evenPseudoRemainder_raw (p q : TermData) :
    (evenPseudoRemainder p q).map EvenRemainder.raw =
      ExecutableSupport.evenPseudoRemainder p.raw q.raw := by
  simp only [evenPseudoRemainder, ExecutableSupport.evenPseudoRemainder, termDegree_eq]
  split_ifs <;> simp only [Option.map_some, Option.map_none, evenAux_raw]

end RealAlgebraicEffective.CompiledTermOperations
