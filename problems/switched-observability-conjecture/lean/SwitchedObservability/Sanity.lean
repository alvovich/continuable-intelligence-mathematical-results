import SwitchedObservability.Main

set_option autoImplicit false

/-!
# Sanity checks

A system is a realization of itself; the system without states is a minimal realization of itself
and all its tails are observable, so for it the conjecture holds.
-/

namespace SwitchedObservability

theorem isRealization_refl {p q : ℕ} (l : ℕ) (t : ℕ → ℝ) (S : System p q) : S.IsRealization l t S :=
  rfl

/-- The system without states. -/
noncomputable def sysZero (p q : ℕ) : System p q where
  n _ := 0
  A _ := 0
  B _ := 0
  C _ := 0
  D _ := 0
  J _ := 0

theorem sysZero_minimal (p q l : ℕ) (t : ℕ → ℝ) :
    (sysZero p q).IsMinimalRealization l t (sysZero p q) :=
  ⟨rfl, fun _ _ _ _ => Nat.zero_le _⟩

theorem sysZero_tailObservable (p q l : ℕ) (t : ℕ → ℝ) (i : ℕ) :
    (sysZero p q).TailObservable l t i := by
  intro u x x' y _ _ k _ r _
  exact Subsingleton.elim (α := Fin 0 → ℝ) _ _

/-- The minimal dimensions of the first example are `0, 2, 1`. -/
theorem sysA_dimensions : sysA.n 0 = 0 ∧ sysA.n 1 = 2 ∧ sysA.n 2 = 1 := ⟨rfl, rfl, rfl⟩

/-- The statement has no hypotheses. -/
theorem statement_witness : True := trivial

end SwitchedObservability
