import BCMPK5.K2.Statement

/-!
# Sanity of `BCMPK2.Statement`

* `G_s` has `2s + 1` states (p. 29).
* The side condition `0 < s` is satisfiable; the telescope of `Statement` has a model.
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

/-- `GsState s` is `{q̂} ⊕ {q_i} ⊕ {p_i}`. -/
def gsStateEquiv (s : ℕ) : GsState s ≃ Unit ⊕ Fin s ⊕ Fin s where
  toFun
    | .hat => .inl ()
    | .q i => .inr (.inl i)
    | .p i => .inr (.inr i)
  invFun
    | .inl () => .hat
    | .inr (.inl i) => .q i
    | .inr (.inr i) => .p i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance (s : ℕ) : Fintype (GsState s) := Fintype.ofEquiv _ (gsStateEquiv s).symm

/-- "Each tree node has `2s+1` states" (p. 29). -/
theorem card_gsState (s : ℕ) : Fintype.card (GsState s) = 2 * s + 1 := by
  rw [Fintype.card_congr (gsStateEquiv s)]
  simp
  omega

/-- Satisfiability of the telescope of `Statement`: `s = 1` meets `0 < s`, and `M = Unit` meets
`Fintype.card M ≤ s`. -/
theorem statement_witness :
    ∃ s : ℕ, ∃ _ : 0 < s, (∃ _ : Fin 3, True) ∧
      ∃ M : Type, ∃ _ : Fintype M, ∃ _ : Fintype.card M ≤ s, True :=
  ⟨1, Nat.one_pos, ⟨0, trivial⟩, Unit, inferInstance, le_rfl, trivial⟩

end BCMPK2
