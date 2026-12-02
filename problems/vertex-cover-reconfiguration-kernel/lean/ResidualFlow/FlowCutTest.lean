import ResidualFlow.AugmentFlow

/-! # Flow across a cut -/

namespace ResidualFlow

open Finset

variable {A V : Type*} [LinearOrder A] [LinearOrder V] [DecidableEq V] [Fintype V]
variable (tail head : A → V)

omit [LinearOrder A] [LinearOrder V] [Fintype V] in
/-- The capacity of any cut separating the two terminals bounds the flow value. -/
theorem unitFlow_le_cut {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q n) {X : Finset V} (hp : p ∉ X) (hq : q ∈ X) :
    n ≤ (enteringArcs tail head S X).card := by
  have eq := flow.2 X
  simp only [cutBalance, cutBit, if_pos hq, if_neg hp, sub_zero, mul_one] at eq
  have hle : (enteringArcs tail head U X).card ≤ (enteringArcs tail head S X).card := by
    apply card_le_card
    intro a ha
    obtain ⟨hu, hx, hy⟩ := (mem_enteringArcs _ _).mp ha
    exact (mem_enteringArcs _ _).mpr ⟨flow.1 hu, hx, hy⟩
  omega

end ResidualFlow
