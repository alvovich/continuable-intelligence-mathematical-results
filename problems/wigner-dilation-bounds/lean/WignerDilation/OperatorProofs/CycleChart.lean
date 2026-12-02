import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [Finite D]

private theorem cyclePow_bijective (p : Perm D) (x : D)
    (h : ∀ y, p.SameCycle x y) : Function.Bijective (fun i : Fin (orderOf p) ↦ (p ^ i.val) x) := by
  constructor
  · intro i j hij
    change (p ^ i.val) x = (p ^ j.val) x at hij
    have heq : p ^ i.val = p ^ j.val := by
      apply Perm.ext
      intro z
      obtain ⟨n, _, rfl⟩ := (h z).exists_pow_eq'
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add,
        Nat.add_comm i.val n, Nat.add_comm j.val n, pow_add, pow_add,
        Perm.mul_apply, Perm.mul_apply, hij]
    have hm := (pow_eq_pow_iff_modEq.mp heq : i.val ≡ j.val [MOD orderOf p])
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm
  · intro y
    obtain ⟨i, hi, rfl⟩ := (h y).exists_pow_eq'
    exact ⟨⟨i, hi⟩, rfl⟩

/-- Once its first dart is fixed, a single cycle is enumerated by its successive powers. -/
noncomputable def cycleChart (p : Perm D) (x : D) (h : ∀ y, p.SameCycle x y) :
    Fin (orderOf p) ≃ D := Equiv.ofBijective _ (cyclePow_bijective p x h)

theorem cycleChart_apply (p : Perm D) (x : D) (h : ∀ y, p.SameCycle x y)
    (i : Fin (orderOf p)) : cycleChart p x h i = (p ^ i.val) x := rfl

theorem orderOf_eq_card_of_single_cycle [Fintype D] (p : Perm D) (x : D)
    (h : ∀ y, p.SameCycle x y) : orderOf p = Fintype.card D := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (cycleChart p x h)

theorem single_cycle_apply_apply_ne [Fintype D] (p : Perm D) (x : D)
    (h : ∀ y, p.SameCycle x y) (hc : 2 < Fintype.card D) : p (p x) ≠ x := by
  intro he
  have hx : (p ^ 2) x = x := by simpa only [pow_two, Perm.mul_apply] using he
  have hp : p ^ 2 = 1 := by
    apply Perm.ext
    intro y
    obtain ⟨n, _, rfl⟩ := (h y).exists_pow_eq'
    rw [Perm.one_apply, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply, hx]
  have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 2) hp
  rw [orderOf_eq_card_of_single_cycle p x h] at hle
  omega

theorem cycleChart_succ (p : Perm D) (x : D) (h : ∀ y, p.SameCycle x y)
    (i : Fin (orderOf p)) :
    cycleChart p x h (finRotate (orderOf p) i) = p (cycleChart p x h i) := by
  rw [cycleChart_apply, cycleChart_apply, ← Perm.mul_apply, ← pow_succ']
  have hval : (finRotate (orderOf p) i).val = (i.val + 1) % orderOf p := by
    let : NeZero (orderOf p) := i.neZero
    simp [finRotate_apply, Fin.add_def]
  rw [hval, pow_mod_orderOf]

end WignerDilation.OperatorProofs
