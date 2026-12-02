import RealAlgebraicEffective.DeferredFormulaData
import Lean.Meta.Sym.Arith.Poly

/-! # Compiled reading of the existing Grind polynomial data

The input lengths are the toolchain's existing exact structural lengths. The normalizer and
finite-support semantics remain unchanged; only the recursion interface is transported.
-/

namespace RealAlgebraicEffective.CompiledPolynomial
open Lean.Grind.CommRing
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax

/-- One layer of the existing monomial structure. -/
def monLayer {A : Type*} (unit : A) (mult : Power → Mon → A → A)
    (rec : Mon → A) : Mon → A
  | .unit => unit
  | .mult p m => mult p m (rec m)

/-- Natural recursion over the structure-derived input length. -/
def monFuel {A : Type*} (unit : A) (mult : Power → Mon → A → A) : ℕ → Mon → A :=
  Nat.rec (fun _ => unit) (fun _ rec => monLayer unit mult rec)

def monFold {A : Type*} (unit : A) (mult : Power → Mon → A → A) (m : Mon) : A :=
  monFuel unit mult (m.length + 1) m

theorem monFuel_eq_rec {A : Type*} (unit : A) (mult : Power → Mon → A → A)
    (m : Mon) {n : ℕ} (h : m.length < n) :
    monFuel unit mult n m = Mon.rec unit mult m := by
  induction m generalizing n with
  | unit => cases n <;> simp_all [monFuel, monLayer, Mon.length]
  | mult p m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : m.length < n := by simp only [Mon.length] at h; omega
      simpa only [monFuel, monLayer] using congrArg (mult p m) (ih hn)

theorem monFold_eq_rec {A : Type*} (unit : A) (mult : Power → Mon → A → A) (m : Mon) :
    monFold unit mult m = Mon.rec unit mult m :=
  monFuel_eq_rec unit mult m (Nat.lt_succ_self _)

/-- One layer of the original normalized polynomial. -/
def polyLayer {A : Type*} (num : ℤ → A) (add : ℤ → Mon → Poly → A → A)
    (rec : Poly → A) : Poly → A
  | .num z => num z
  | .add z m p => add z m p (rec p)

def polyFuel {A : Type*} (num : ℤ → A) (add : ℤ → Mon → Poly → A → A) : ℕ → Poly → A :=
  Nat.rec (fun _ => num 0) (fun _ rec => polyLayer num add rec)

def polyFold {A : Type*} (num : ℤ → A) (add : ℤ → Mon → Poly → A → A) (p : Poly) : A :=
  polyFuel num add (p.length + 1) p

theorem polyFuel_eq_rec {A : Type*} (num : ℤ → A) (add : ℤ → Mon → Poly → A → A)
    (p : Poly) {n : ℕ} (h : p.length < n) :
    polyFuel num add n p = Poly.rec num add p := by
  induction p generalizing n with
  | num z => cases n <;> simp_all [polyFuel, polyLayer, Poly.length]
  | add z m p ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : p.length < n := by simp only [Poly.length] at h; omega
      simpa only [polyFuel, polyLayer] using congrArg (add z m p) (ih hn)

theorem polyFold_eq_rec {A : Type*} (num : ℤ → A) (add : ℤ → Mon → Poly → A → A)
    (p : Poly) : polyFold num add p = Poly.rec num add p :=
  polyFuel_eq_rec num add p (Nat.lt_succ_self _)

/-- The original ring-expression translation, using the represented term fold. -/
def ringExpr (t : TermData) : Lean.Grind.CommRing.Expr :=
  termFold .var .intCast (fun _ _ => .add) (fun _ _ => .mul) (fun _ => .neg) t

theorem ringExpr_eq (t : TermData) : ringExpr t = SymbolicNormalForm.ringExpr t.raw := by
  rw [ringExpr, termFold_eq_rec]
  induction t.raw <;> simp_all [SymbolicNormalForm.ringExpr]

/-- Reuse the actual Lean normalizer without adding a second normalization algorithm. -/
def normalize (t : TermData) : Poly := (ringExpr t).toPoly

theorem normalize_eq (t : TermData) : normalize t = SymbolicNormalForm.normalize t.raw := by
  rw [normalize, ringExpr_eq]; rfl

/-- Exact exponent support, including repeated variables in arbitrary monomial input. -/
def exponents (m : Mon) : Option ℕ →₀ ℕ :=
  monFold 0 (fun p _ r => ExecutableSupport.add
    (ExecutableSupport.single (ExecutableSupport.variableIndex p.x) p.k) r) m

theorem exponents_eq (m : Mon) : exponents m = ExecutableSupport.exponents m := by
  rw [exponents, monFold_eq_rec]
  induction m <;> simp_all [ExecutableSupport.exponents]

/-- Exact coefficients on the existing finite-support carrier. -/
def coefficients (p : Poly) : (Option ℕ →₀ ℕ) →₀ ℤ :=
  polyFold (fun z => ExecutableSupport.single 0 z)
    (fun z m _ r => ExecutableSupport.add (ExecutableSupport.single (exponents m) z) r) p

theorem coefficients_eq (p : Poly) : coefficients p = ExecutableSupport.coefficients p := by
  rw [coefficients, polyFold_eq_rec]
  induction p <;> simp_all [ExecutableSupport.coefficients, exponents_eq]

/-- Full cancellation-aware zero decision on the unchanged normalized data. -/
def termIsZero (t : TermData) : Bool := decide ((coefficients (normalize t)).support = ∅)

theorem termIsZero_eq (t : TermData) : termIsZero t = ExecutableSupport.termIsZero t.raw := by
  simp only [termIsZero, coefficients_eq, normalize_eq]
  rfl

/-- The exact distinguished-variable degree, including all parameter specializations. -/
def termDegree (t : TermData) : ℕ := (coefficients (normalize t)).support.sup (fun m => m none)

theorem termDegree_eq (t : TermData) : termDegree t = ExecutableSupport.termDegree t.raw := by
  simp only [termDegree, coefficients_eq, normalize_eq]
  rfl

/-- The old coefficient-term construction, now returning constructor metadata as well. -/
def parameterTerm (m : Mon) : TermData :=
  monFold (TermData.const 1) (fun p _ r =>
    if p.x = 0 then r else .mul (powerData (.var p.x) p.k) r) m

theorem parameterTerm_raw (m : Mon) :
    (parameterTerm m).raw = ExecutableSupport.parameterTerm m := by
  rw [parameterTerm, monFold_eq_rec]
  induction m with
  | unit => rfl
  | mult p m ih =>
    change TermData.raw (if p.x = 0 then _ else _) = _
    by_cases h : p.x = 0
    · simpa only [if_pos h, ExecutableSupport.parameterTerm] using ih
    · simp only [if_neg h, ExecutableSupport.parameterTerm]
      change Term.mul (powerData (.var p.x) p.k).raw _ = _
      rw [powerData_raw, ih]
      rfl

/-- Extract the original coefficient expression with executable output metadata. -/
def coefficientTerm (k : ℕ) (p : Poly) : TermData :=
  polyFold (fun z => if k = 0 then .const z else .const 0)
    (fun z m _ r => if (exponents m) none = k
      then .add (.mul (.const z) (parameterTerm m)) r else r) p

theorem coefficientTerm_raw (k : ℕ) (p : Poly) :
    (coefficientTerm k p).raw = ExecutableSupport.coefficientTerm k p := by
  rw [coefficientTerm, polyFold_eq_rec]
  induction p with
  | num z => simp only [ExecutableSupport.coefficientTerm]; split_ifs <;> rfl
  | add z m p ih =>
    change TermData.raw (if (exponents m) none = k then _ else _) = _
    by_cases h : (exponents m) none = k
    · have ho : (ExecutableSupport.exponents m) none = k := by simpa [exponents_eq] using h
      simp only [if_pos h, ExecutableSupport.coefficientTerm, if_pos ho]
      change Term.add (Term.mul (.const z) (parameterTerm m).raw) _ = _
      rw [parameterTerm_raw, ih]
    · have ho : (ExecutableSupport.exponents m) none ≠ k := by simpa [exponents_eq] using h
      simpa only [if_neg h, ExecutableSupport.coefficientTerm, if_neg ho] using ih

def leadingTerm (t : TermData) : TermData := coefficientTerm (termDegree t) (normalize t)

theorem leadingTerm_raw (t : TermData) :
    (leadingTerm t).raw = ExecutableSupport.leadingTerm t.raw := by
  simp only [leadingTerm, coefficientTerm_raw, termDegree_eq, normalize_eq]
  rfl

end RealAlgebraicEffective.CompiledPolynomial
