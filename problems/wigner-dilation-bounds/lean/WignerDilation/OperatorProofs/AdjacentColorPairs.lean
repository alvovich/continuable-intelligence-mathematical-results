import WignerDilation.OperatorProofs.DoubledWord
import WignerDilation.OperatorProofs.WickPairCount
import Mathlib.Logic.Equiv.Fin.Rotate

namespace WignerDilation.OperatorProofs

open Equiv

private def adjacentMateFun {p : ℕ} (x : Fin (2 * p)) : Fin (2 * p) :=
  if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

private theorem adjacentMateFun_val {p : ℕ} (x : Fin (2 * p)) :
    (adjacentMateFun x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
  unfold adjacentMateFun
  split_ifs <;> rfl

private theorem adjacentMateFun_involutive (p : ℕ) :
    Function.Involutive (@adjacentMateFun p) := by
  intro x
  apply Fin.ext
  rw [adjacentMateFun_val (adjacentMateFun x), adjacentMateFun_val x]
  split_ifs <;> omega

/-- The original adjacent pairing of the two factors in each matrix square. -/
def adjacentMate (p : ℕ) : Perm (Fin (2 * p)) :=
  (adjacentMateFun_involutive p).toPerm adjacentMateFun

theorem adjacentMate_val {p : ℕ} (x : Fin (2 * p)) :
    (adjacentMate p x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 :=
  adjacentMateFun_val x

theorem adjacentMate_involutive (p : ℕ) : Function.Involutive (adjacentMate p) :=
  adjacentMateFun_involutive p

theorem adjacentMate_isWickPair (p : ℕ) : IsWickPair (adjacentMate p) := by
  constructor
  · apply Perm.ext
    intro x
    simp only [pow_two, Perm.mul_apply, Perm.one_apply]
    exact adjacentMateFun_involutive p x
  · intro x h
    change adjacentMateFun x = x at h
    have hc := congrArg Fin.val h
    rw [adjacentMateFun_val] at hc
    split_ifs at hc <;> omega

theorem doubledColor_adjacentMate {ι : Type*} {p : ℕ} (c : Fin p → ι) (x : Fin (2 * p)) :
    doubledColor c (adjacentMate p x) = doubledColor c x := by
  unfold doubledColor
  apply congrArg c
  apply Fin.ext
  change (adjacentMateFun x).val / 2 = x.val / 2
  rw [adjacentMateFun_val]
  split_ifs <;> omega

theorem adjacentMate_even_is_next {p : ℕ} (x : Fin (2 * p)) (h : x.val % 2 = 0) :
    adjacentMate p x = finRotate (2 * p) x := by
  have hp : p ≠ 0 := by intro hp; subst p; exact Fin.elim0 x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have hx' : x.val < 2 * k + 1 := by have := x.isLt; omega
  have e := finRotate_of_lt hx'
  apply Fin.ext
  change (adjacentMateFun x).val = (finRotate (2 * (k + 1)) x).val
  rw [adjacentMateFun_val, if_pos h]
  exact (congrArg Fin.val e).symm

open Classical in
/-- At most one surviving dart becomes unmatched per removed dart of the original pairing. -/
theorem card_adjacentMate_unmatched_le {p : ℕ} (surviving : Finset (Fin (2 * p))) :
    (surviving.filter (fun x ↦ adjacentMate p x ∉ surviving)).card ≤
      survivingᶜ.card := by
  classical
  apply Finset.card_le_card_of_injOn (adjacentMate p)
  · intro x hx
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2
  · exact (adjacentMate p).injective.injOn

end WignerDilation.OperatorProofs
