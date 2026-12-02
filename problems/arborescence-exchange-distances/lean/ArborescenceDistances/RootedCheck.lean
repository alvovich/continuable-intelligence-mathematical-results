import ArborescenceDistances.RootedPacking
import Mathlib.Data.Finset.Powerset

/-! # A finite executable rooted-factor test and its number of inspected records -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [DecidableEq V] [Fintype V]

/-- Test records for every head and every subset avoiding the root. -/
def rootedProbes (root : V) : Finset (V ⊕ Finset V) :=
  (univ : Finset V).disjSum ((univ : Finset V).erase root).powerset

theorem rootedProbes_card (root : V) :
    (rootedProbes root).card = Fintype.card V + 2 ^ (Fintype.card V - 1) := by
  simp [rootedProbes]

/-- The actual predicate tested in a rooted head or cut record. -/
def rootedProbeOK (tail head : A → V) (S : Finset A) (root : V) (k : ℕ) :
    V ⊕ Finset V → Bool
  | .inl v => decide (headCard head S v = if v = root then 0 else k)
  | .inr X => decide (X = ∅ ∨ k ≤ (enteringArcs tail head S X).card)

/-- Decide feasibility on the supplied explicit arc set by finitely scanning its probes. -/
def rootedAccept (tail head : A → V) (S : Finset A) (root : V) (k : ℕ) : Bool :=
  decide (((rootedProbes root).filter fun p => rootedProbeOK tail head S root k p = false) = ∅)

theorem rootedAccept_correct (tail head : A → V) (S : Finset A) (root : V) (k : ℕ) :
    rootedAccept tail head S root k = true ↔ InputFeasible tail head k (some root) S := by
  rw [inputFeasible_fixed_iff_constraints, rootedAccept, decide_eq_true_eq]
  have hprobes (p : V ⊕ Finset V) :
      p ∈ rootedProbes root ↔
        (match p with | .inl _ => True | .inr X => root ∉ X) := by
    cases p with
    | inl v => simp [rootedProbes]
    | inr X =>
      simp only [rootedProbes, inr_mem_disjSum, mem_powerset]
      constructor
      · intro h hr
        exact notMem_erase root univ (h hr)
      · intro h x hx
        exact mem_erase.mpr ⟨fun he => h (he ▸ hx), mem_univ _⟩
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro good
    constructor
    · intro v
      simpa [hprobes, rootedProbeOK] using good (.inl v)
    · intro X hx hr
      simpa [hprobes, rootedProbeOK, hr, hx.ne_empty] using good (.inr X)
  · rintro ⟨degrees, cuts⟩ p
    simp only [mem_filter, hprobes]
    cases p with
    | inl v => simp [rootedProbeOK, degrees v]
    | inr X =>
      rintro ⟨hn, hbad⟩
      have hh : X = ∅ ∨ k ≤ (enteringArcs tail head S X).card := by
        by_cases he : X = ∅
        · exact Or.inl he
        · exact Or.inr (cuts X (nonempty_iff_ne_empty.mpr he) hn)
      simp [rootedProbeOK, hh] at hbad

end ArborescenceDistances
