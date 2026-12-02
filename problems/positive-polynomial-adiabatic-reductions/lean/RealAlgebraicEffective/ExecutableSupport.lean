import RealAlgebraicEffective.SymbolicNormalForm
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Executable finite support for the existing normalizer

The adapters below return the existing `Finsupp` carrier with supplied decidable equality.
They are proved equal to the corresponding mathlib operations; no second normalization
algorithm is introduced. In particular cancellation is accounted for by actual coefficients.
-/

namespace RealAlgebraicEffective.ExecutableSupport

/-- The existing finite-support constructor, using the declared coefficient equality. -/
def onSupport {I A : Type*} [Zero A] [DecidableEq A]
    (s : Finset I) (f : I → A) (h : ∀ i, f i ≠ 0 → i ∈ s) : I →₀ A where
  support := s.filter (fun i => f i ≠ 0)
  toFun := f
  mem_support_toFun := by
    intro i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨h i hi, hi⟩⟩

theorem onSupport_eq {I A : Type*} [Zero A] [DecidableEq A]
    (s : Finset I) (f : I → A) (h : ∀ i, f i ≠ 0 → i ∈ s) :
    onSupport s f h = Finsupp.onFinset s f h := by ext; rfl

/-- Executable injection into the same finite-support carrier. -/
def single {I A : Type*} [Zero A] [DecidableEq A] [DecidableEq I]
    (i : I) (a : A) : I →₀ A :=
  onSupport {i} (fun j => if j = i then a else 0) (by intro j h; by_contra hj; simp_all)

theorem single_eq {I A : Type*} [Zero A] [DecidableEq A] [DecidableEq I]
    (i : I) (a : A) : single i a = Finsupp.single i a := by
  ext j
  simp [single, onSupport, Finsupp.single_apply, eq_comm]

/-- Addition on exact coefficient data; zero coefficients are removed from the support. -/
def add {I A : Type*} [AddZeroClass A] [DecidableEq A] [DecidableEq I]
    (f g : I →₀ A) : I →₀ A :=
  onSupport (f.support ∪ g.support) (fun i => f i + g i) (by
    intro i hi
    by_contra h
    have hf : f i = 0 := Finsupp.notMem_support_iff.mp (fun hf => h (Finset.mem_union_left _ hf))
    have hg : g i = 0 := Finsupp.notMem_support_iff.mp (fun hg => h (Finset.mem_union_right _ hg))
    exact hi (by rw [hf, hg, zero_add]))

theorem add_eq {I A : Type*} [AddZeroClass A] [DecidableEq A] [DecidableEq I]
    (f g : I →₀ A) : add f g = f + g := by ext; rfl

/-- Variable zero remains distinguished; all other variables remain formal parameters. -/
def variableIndex : ℕ → Option ℕ
  | 0 => none
  | i + 1 => some i

open Lean.Grind.CommRing

/-- Exact monomial exponents, including repeated variable occurrences in arbitrary input data. -/
noncomputable def exponents : Mon → (Option ℕ →₀ ℕ)
  | .unit => 0
  | .mult p m => add (single (variableIndex p.x) p.k) (exponents m)

/-- Read the existing polynomial data into its actual finite coefficient support. -/
noncomputable def coefficients : Poly → ((Option ℕ →₀ ℕ) →₀ ℤ)
  | .num z => single 0 z
  | .add z m p => add (single (exponents m) z) (coefficients p)

/-- The data inhabit the genuine polynomial carrier. -/
noncomputable def polynomial (p : Poly) : MvPolynomial (Option ℕ) ℤ :=
  AddMonoidAlgebra.ofCoeff (coefficients p)

@[simp] theorem polynomial_num (z : ℤ) : polynomial (.num z) = MvPolynomial.C z := by
  apply AddMonoidAlgebra.coeff_injective
  exact single_eq _ _

@[simp] theorem polynomial_add (z : ℤ) (m : Mon) (p : Poly) :
    polynomial (.add z m p) = MvPolynomial.monomial (exponents m) z + polynomial p := by
  apply AddMonoidAlgebra.coeff_injective
  change add (single (exponents m) z) (coefficients p) =
    Finsupp.single (exponents m) z + coefficients p
  rw [add_eq, single_eq]

/-- Complete zero decision, including cancellation in noncanonical Grind data. -/
noncomputable def isZero (p : Poly) : Bool := decide ((coefficients p).support = ∅)

theorem isZero_iff (p : Poly) : isZero p = true ↔ polynomial p = 0 := by
  simp only [isZero, decide_eq_true_eq, Finsupp.support_eq_empty]
  constructor
  · intro h
    apply AddMonoidAlgebra.coeff_injective
    exact h
  · intro h
    exact congrArg AddMonoidAlgebra.coeff h

/-- Exact distinguished-variable degree, read from the finite support. -/
noncomputable def degree (p : Poly) : ℕ := (coefficients p).support.sup (fun m => m none)

/-- Interpret the exact coefficient data in the already accepted parametric polynomial ring. -/
noncomputable def interpretation (p : Poly) : Submission.Helpers.ParamPoly :=
  MvPolynomial.optionEquivLeft ℤ ℕ (polynomial p)

theorem degree_eq (p : Poly) : degree p = (interpretation p).natDegree := by
  have h := Polynomial.supDegree_eq_natDegree (interpretation p)
  change (interpretation p).support.sup id = _ at h
  rw [← h]
  unfold degree interpretation
  rw [MvPolynomial.support_optionEquivLeft, Finset.sup_image]
  rfl

theorem isZero_interpretation_iff (p : Poly) : isZero p = true ↔ interpretation p = 0 := by
  rw [isZero_iff]
  exact (MvPolynomial.optionEquivLeft ℤ ℕ).injective.eq_iff.symm

end RealAlgebraicEffective.ExecutableSupport
