import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite bosonic occupation spaces and their exact transition matrices -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The actual multi-indices of total degree at most the given cutoff. -/
def BosonOccupation (ι : Type*) [Fintype ι] (p : ℕ) :=
  {n : ι → ℕ // (∑ q, n q) ≤ p}

namespace BosonOccupation

variable {p : ℕ}

instance : CoeFun (BosonOccupation ι p) (fun _ => ι → ℕ) := ⟨Subtype.val⟩

@[ext] theorem ext {x y : BosonOccupation ι p} (h : ∀ q, x q = y q) : x = y :=
  Subtype.ext (funext h)

theorem sum_le_cutoff (x : BosonOccupation ι p) : (∑ q, x q) ≤ p := x.property

theorem apply_le_cutoff (x : BosonOccupation ι p) (q : ι) : x q ≤ p :=
  (Finset.single_le_sum (fun k _ => Nat.zero_le (x k)) (Finset.mem_univ q)).trans x.property

instance [DecidableEq ι] : Fintype (BosonOccupation ι p) := by
  classical
  let f (x : BosonOccupation ι p) (q : ι) : Fin (p + 1) :=
    ⟨x q, Nat.lt_succ_of_le (x.apply_le_cutoff q)⟩
  exact Fintype.ofInjective f (fun x y h => ext fun q => congrArg (fun z => (z q).val) h)

instance [DecidableEq ι] : DecidableEq (BosonOccupation ι p) :=
  inferInstanceAs (DecidableEq {n : ι → ℕ // (∑ q, n q) ≤ p})

/-- The empty occupation at every cutoff. -/
def vacuum (p : ℕ) : BosonOccupation ι p := ⟨0, by simp⟩

@[simp] theorem vacuum_apply (q : ι) : (vacuum p : BosonOccupation ι p) q = 0 := rfl

/-- The canonical inclusion between consecutive cutoffs. -/
def widen (x : BosonOccupation ι p) : BosonOccupation ι (p + 1) :=
  ⟨x.val, x.property.trans (Nat.le_succ _)⟩

@[simp] theorem widen_apply (x : BosonOccupation ι p) (q : ι) : x.widen q = x q := rfl

theorem widen_injective : Function.Injective (widen : BosonOccupation ι p → _) :=
  fun _ _ h => ext fun q => congrArg (fun z => z q) h

variable [DecidableEq ι]

/-- Increase exactly the given occupation by one. -/
def raise (q : ι) (x : BosonOccupation ι p) : BosonOccupation ι (p + 1) :=
  ⟨fun k => x k + if k = q then 1 else 0, by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', x.property]⟩

/-- Decrease exactly the given occupation by one, with a zero floor. -/
def lower (q : ι) (x : BosonOccupation ι p) : BosonOccupation ι (p + 1) :=
  ⟨fun k => x k - if k = q then 1 else 0,
    (Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)).trans (x.property.trans (Nat.le_succ _))⟩

@[simp] theorem raise_self (q : ι) (x : BosonOccupation ι p) : x.raise q q = x q + 1 := by
  simp [raise]

@[simp] theorem lower_self (q : ι) (x : BosonOccupation ι p) : x.lower q q = x q - 1 := by
  simp [lower]

theorem raise_other {q k : ι} (h : k ≠ q) (x : BosonOccupation ι p) : x.raise q k = x k := by
  simp [raise, h]

theorem lower_other {q k : ι} (h : k ≠ q) (x : BosonOccupation ι p) : x.lower q k = x k := by
  simp [lower, h]

theorem raise_injective (q : ι) : Function.Injective (raise q : BosonOccupation ι p → _) := by
  intro x y h
  apply ext
  intro k
  have he := congrArg (fun z => z k) h
  by_cases hk : k = q
  · subst k
    simpa using he
  · simpa only [raise_other hk] using he

end BosonOccupation

open BosonOccupation

variable [DecidableEq ι] {p : ℕ}

/-- The isometric coordinate inclusion into the next cutoff. -/
def bosonInclusion : Matrix (BosonOccupation ι (p + 1)) (BosonOccupation ι p) ℂ :=
  Matrix.of fun y x => if y = x.widen then 1 else 0

/-- The creator is the exact weighted upward occupation shift. -/
def bosonCreate (q : ι) : Matrix (BosonOccupation ι (p + 1)) (BosonOccupation ι p) ℂ :=
  Matrix.of fun y x => if y = x.raise q then (Real.sqrt (x q + 1) : ℂ) else 0

/-- The annihilator is the exact weighted downward occupation shift. -/
def bosonAnnihilate (q : ι) : Matrix (BosonOccupation ι (p + 1)) (BosonOccupation ι p) ℂ :=
  Matrix.of fun y x => if y = x.lower q then (Real.sqrt (x q) : ℂ) else 0

end

end WignerDilation.OperatorProofs
