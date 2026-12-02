import RealAlgebraicQE.Syntax

/-! # Compiled structural folds for the existing exact syntax

The bound is the actual structural size of the input, not a search limit.
The only recursive executable owner is the standard compiled natural recursor.
-/

namespace RealAlgebraicEffective.CompiledSyntax
open LeanEval.ProgramVerification.RealClosedFieldQE

/-- A nonrecursive layer of the original term recursor. -/
def termLayer {A : Type*} (var : ℕ → A) (const : ℤ → A)
    (add mul : Term → Term → A → A → A) (neg : Term → A → A)
    (rec : Term → A) : Term → A
  | .var i => var i
  | .const z => const z
  | .add a b => add a b (rec a) (rec b)
  | .mul a b => mul a b (rec a) (rec b)
  | .neg a => neg a (rec a)

/-- A structural approximation using only the already compiled natural recursor. -/
def termFuel {A : Type*} (var : ℕ → A) (const : ℤ → A)
    (add mul : Term → Term → A → A → A) (neg : Term → A → A) : ℕ → Term → A :=
  Nat.rec (fun _ => const 0) (fun _ rec => termLayer var const add mul neg rec)

/-- Logical structural height; it is erased from executable data and never called by a producer. -/
noncomputable def termDepth : Term → ℕ :=
  Term.rec (fun _ => 1) (fun _ => 1) (fun _ _ a b => max a b + 1)
    (fun _ _ a b => max a b + 1) (fun _ a => a + 1)

/-- Existing term plus a construction-derived exact structural height. -/
structure TermData where
  raw : Term
  height : ℕ
  valid : termDepth raw = height

namespace TermData

/-- Variable construction computes the one-node height. -/
def var (i : ℕ) : TermData := ⟨.var i, 1, rfl⟩

/-- Integer constants are single syntax nodes, independently of numeric magnitude. -/
def const (z : ℤ) : TermData := ⟨.const z, 1, rfl⟩

/-- Addition keeps exactly the original term constructor. -/
def add (a b : TermData) : TermData :=
  ⟨.add a.raw b.raw, max a.height b.height + 1, congrArg (· + 1) (congrArg₂ max a.valid b.valid)⟩

/-- Multiplication keeps exactly the original term constructor. -/
def mul (a b : TermData) : TermData :=
  ⟨.mul a.raw b.raw, max a.height b.height + 1, congrArg (· + 1) (congrArg₂ max a.valid b.valid)⟩

/-- Negation increments the construction-derived height. -/
def neg (a : TermData) : TermData :=
  ⟨.neg a.raw, a.height + 1, congrArg (· + 1) a.valid⟩

/-- The representation contains every old term; no depth restriction is added. -/
theorem exists_raw (t : Term) : ∃ d : TermData, d.raw = t := by
  induction t with
  | var i => exact ⟨var i, rfl⟩
  | const z => exact ⟨const z, rfl⟩
  | add a b ha hb =>
    obtain ⟨da, rfl⟩ := ha
    obtain ⟨db, rfl⟩ := hb
    exact ⟨add da db, rfl⟩
  | mul a b ha hb =>
    obtain ⟨da, rfl⟩ := ha
    obtain ⟨db, rfl⟩ := hb
    exact ⟨mul da db, rfl⟩
  | neg a ha =>
    obtain ⟨da, rfl⟩ := ha
    exact ⟨neg da, rfl⟩

end TermData

/-- Execute the fold with the bound stored by the data constructors. -/
def termFold {A : Type*} (var : ℕ → A) (const : ℤ → A)
    (add mul : Term → Term → A → A → A) (neg : Term → A → A) (t : TermData) : A :=
  termFuel var const add mul neg t.height t.raw

theorem termFuel_eq_rec {A : Type*} (var : ℕ → A) (const : ℤ → A)
    (add mul : Term → Term → A → A → A) (neg : Term → A → A)
    (t : Term) {n : ℕ} (hn : termDepth t ≤ n) :
    termFuel var const add mul neg n t = Term.rec var const add mul neg t := by
  induction t generalizing n with
  | var i => cases n <;> simp_all [termFuel, termLayer, termDepth]
  | const z => cases n <;> simp_all [termFuel, termLayer, termDepth]
  | add a b ha hb =>
    cases n with
    | zero => simp [termDepth] at hn
    | succ n =>
      have hna : termDepth a ≤ n := by simp [termDepth] at hn ⊢; omega
      have hnb : termDepth b ≤ n := by simp [termDepth] at hn ⊢; omega
      simp only [termFuel, termLayer]
      exact congrArg₂ (add a b) (ha hna) (hb hnb)
  | mul a b ha hb =>
    cases n with
    | zero => simp [termDepth] at hn
    | succ n =>
      have hna : termDepth a ≤ n := by simp [termDepth] at hn ⊢; omega
      have hnb : termDepth b ≤ n := by simp [termDepth] at hn ⊢; omega
      simp only [termFuel, termLayer]
      exact congrArg₂ (mul a b) (ha hna) (hb hnb)
  | neg a ha =>
    cases n with
    | zero => simp [termDepth] at hn
    | succ n =>
      have hna : termDepth a ≤ n := by simp [termDepth] at hn ⊢; omega
      simp only [termFuel, termLayer]
      exact congrArg (neg a) (ha hna)

theorem termFold_eq_rec {A : Type*} (var : ℕ → A) (const : ℤ → A)
    (add mul : Term → Term → A → A → A) (neg : Term → A → A) (t : TermData) :
    termFold var const add mul neg t = Term.rec var const add mul neg t.raw :=
  termFuel_eq_rec var const add mul neg t.raw t.valid.le

/-- One nonrecursive layer of the existing formula recursor. -/
def formulaLayer {A : Type*} (lt eq : Term → Term → A) (fals : A)
    (imp : Formula → Formula → A → A → A) (all : Formula → A → A)
    (rec : Formula → A) : Formula → A
  | .lt a b => lt a b
  | .eq a b => eq a b
  | .fals => fals
  | .imp a b => imp a b (rec a) (rec b)
  | .all a => all a (rec a)

/-- Formula folding delegates all executable recursion to Nat.rec. -/
def formulaFuel {A : Type*} (lt eq : Term → Term → A) (fals : A)
    (imp : Formula → Formula → A → A → A) (all : Formula → A → A) : ℕ → Formula → A :=
  Nat.rec (fun _ => fals) (fun _ rec => formulaLayer lt eq fals imp all rec)

/-- Logical height also bounds the terms in atomic formulas. -/
noncomputable def formulaDepth : Formula → ℕ :=
  Formula.rec (fun a b => max (termDepth a) (termDepth b) + 1)
    (fun a b => max (termDepth a) (termDepth b) + 1) 1
    (fun _ _ a b => max a b + 1) (fun _ a => a + 1)

/-- Original formula with its construction-derived exact height. -/
structure FormulaData where
  raw : Formula
  height : ℕ
  valid : formulaDepth raw = height

namespace FormulaData

/-- Atomic comparison preserves both original term payloads. -/
def lt (a b : TermData) : FormulaData :=
  ⟨.lt a.raw b.raw, max a.height b.height + 1, congrArg (· + 1) (congrArg₂ max a.valid b.valid)⟩

/-- Atomic equality preserves both original term payloads. -/
def eq (a b : TermData) : FormulaData :=
  ⟨.eq a.raw b.raw, max a.height b.height + 1, congrArg (· + 1) (congrArg₂ max a.valid b.valid)⟩

/-- The original false formula with its computed height. -/
def fals : FormulaData := ⟨.fals, 1, rfl⟩

/-- Implication composes the two construction-derived heights. -/
def imp (a b : FormulaData) : FormulaData :=
  ⟨.imp a.raw b.raw, max a.height b.height + 1, congrArg (· + 1) (congrArg₂ max a.valid b.valid)⟩

/-- Quantification introduces no external depth restriction. -/
def all (a : FormulaData) : FormulaData :=
  ⟨.all a.raw, a.height + 1, congrArg (· + 1) a.valid⟩

/-- Every original formula has this executable representation. -/
theorem exists_raw (f : Formula) : ∃ d : FormulaData, d.raw = f := by
  induction f with
  | lt a b =>
    obtain ⟨da, rfl⟩ := TermData.exists_raw a
    obtain ⟨db, rfl⟩ := TermData.exists_raw b
    exact ⟨lt da db, rfl⟩
  | eq a b =>
    obtain ⟨da, rfl⟩ := TermData.exists_raw a
    obtain ⟨db, rfl⟩ := TermData.exists_raw b
    exact ⟨eq da db, rfl⟩
  | fals => exact ⟨fals, rfl⟩
  | imp a b ha hb =>
    obtain ⟨da, rfl⟩ := ha
    obtain ⟨db, rfl⟩ := hb
    exact ⟨imp da db, rfl⟩
  | all a ha =>
    obtain ⟨da, rfl⟩ := ha
    exact ⟨all da, rfl⟩

/-- Exact metadata is determined by the original syntax. -/
theorem raw_injective : Function.Injective raw := by
  rintro ⟨a, n, hn⟩ ⟨b, m, hm⟩ hab
  change a = b at hab
  subst b
  have hnm : n = m := hn.symm.trans hm
  cases hnm
  rfl

/-- Logical comparison owner only; executable constructors never invoke this choice. -/
noncomputable def ofRaw (f : Formula) : FormulaData := Classical.choose (exists_raw f)

@[simp] theorem ofRaw_raw (f : Formula) : (ofRaw f).raw = f :=
  Classical.choose_spec (exists_raw f)

@[simp] theorem ofRaw_rawData (f : FormulaData) : ofRaw f.raw = f :=
  raw_injective (ofRaw_raw f.raw)

end FormulaData

/-- Exact structural fold on certified formula data. -/
def formulaFold {A : Type*} (lt eq : Term → Term → A) (fals : A)
    (imp : Formula → Formula → A → A → A) (all : Formula → A → A) (f : FormulaData) : A :=
  formulaFuel lt eq fals imp all f.height f.raw

theorem formulaFuel_eq_rec {A : Type*} (lt eq : Term → Term → A) (fals : A)
    (imp : Formula → Formula → A → A → A) (all : Formula → A → A)
    (f : Formula) {n : ℕ} (hn : formulaDepth f ≤ n) :
    formulaFuel lt eq fals imp all n f = Formula.rec lt eq fals imp all f := by
  induction f generalizing n with
  | lt a b => cases n <;> simp_all [formulaFuel, formulaLayer, formulaDepth]
  | eq a b => cases n <;> simp_all [formulaFuel, formulaLayer, formulaDepth]
  | fals => cases n <;> simp_all [formulaFuel, formulaLayer, formulaDepth]
  | imp a b ha hb =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hnb : formulaDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      simp only [formulaFuel, formulaLayer]
      exact congrArg₂ (imp a b) (ha hna) (hb hnb)
  | all a ha =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      simp only [formulaFuel, formulaLayer]
      exact congrArg (all a) (ha hna)

theorem formulaFold_eq_rec {A : Type*} (lt eq : Term → Term → A) (fals : A)
    (imp : Formula → Formula → A → A → A) (all : Formula → A → A) (f : FormulaData) :
    formulaFold lt eq fals imp all f = Formula.rec lt eq fals imp all f.raw :=
  formulaFuel_eq_rec lt eq fals imp all f.raw f.valid.le

end RealAlgebraicEffective.CompiledSyntax
