import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace WignerDilation.OperatorProofs

open Equiv

private theorem orbit_assignment_pow {ι β : Type*} (sigma : Perm ι) (f : ι → β)
    (h : ∀ x, f (sigma x) = f x) (k : ℕ) (x : ι) : f ((sigma ^ k) x) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih]

private theorem orbit_assignment_sameCycle {ι β : Type*} (sigma : Perm ι) (f : ι → β)
    (h : ∀ x, f (sigma x) = f x) {x y : ι} (hc : sigma.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := hc
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, orbit_assignment_pow sigma f h]
  | negSucc k =>
    rw [zpow_negSucc]
    have hinv (z : ι) : f (sigma⁻¹ z) = f z := by
      rw [← h (sigma⁻¹ z)]
      exact congrArg f (sigma.apply_symm_apply z)
    rw [← inv_pow, orbit_assignment_pow sigma⁻¹ f hinv]

/-- Each distinct cycle chooses its vertex index independently. -/
def orbitAssignmentEquiv {ι β : Type*} (sigma : Perm ι) :
    {f : ι → β // ∀ x, f (sigma x) = f x} ≃ (Quotient (Perm.SameCycle.setoid sigma) → β) where
  toFun f := Quotient.lift f.1 (fun _ _ hc ↦ orbit_assignment_sameCycle sigma f.1 f.2 hc)
  invFun q := ⟨fun x ↦ q (Quotient.mk _ x), fun x ↦ by
    apply congrArg q
    exact Quotient.sound ((show sigma.SameCycle x (sigma x) from ⟨1, by simp⟩).symm)⟩
  left_inv f := Subtype.ext rfl
  right_inv q := funext (fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The exact index multiplicity in a term of the finite Wick trace expansion. -/
theorem card_orbitAssignments {ι : Type*} [Finite ι] (sigma : Perm ι) (N : ℕ) :
    Nat.card {f : ι → Fin N // ∀ x, f (sigma x) = f x} =
      N ^ Nat.card (Quotient (Perm.SameCycle.setoid sigma)) := by
  classical
  let I := Quotient (Perm.SameCycle.setoid sigma)
  let : Fintype I := Fintype.ofFinite I
  rw [Nat.card_congr (orbitAssignmentEquiv (β := Fin N) sigma)]
  simp [I, Nat.card_eq_fintype_card]

end WignerDilation.OperatorProofs
