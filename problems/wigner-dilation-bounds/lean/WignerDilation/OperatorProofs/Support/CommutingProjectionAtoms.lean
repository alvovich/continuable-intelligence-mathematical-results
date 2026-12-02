import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! # Joint atoms of a finite family of commuting projections -/

namespace WignerDilation.OperatorProofs.Support.CommutingProjectionAtoms

open scoped BigOperators

variable {R : Type*} [Ring R] [StarRing R]

/-- Ordered product of the selected projections and their complements.
Commutativity is a theorem hypothesis, not a hidden instance on the ambient ring. -/
def atom {m : ℕ} (T : Fin m → R) (b : Fin m → Bool) : R :=
  (List.ofFn (fun a => if b a then T a else 1 - T a)).prod

omit [StarRing R] in
/-- Removing the first coordinate from the literal product. -/
theorem atom_cons {m : ℕ} (T : Fin (m + 1) → R) (b : Bool) (v : Fin m → Bool) :
    atom T (Fin.cons b v) = (if b then T 0 else 1 - T 0) * atom (fun a => T a.succ) v := by
  simp [atom, List.ofFn_succ]

omit [StarRing R] in
/-- Commutativity survives taking either complementary projection. -/
theorem choice_commute {A B : R} (h : Commute A B) (a b : Bool) :
    Commute (if a then A else 1 - A) (if b then B else 1 - B) := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h)
  · exact (Commute.one_left _).sub_left h
  · exact (Commute.one_right _).sub_right h
  · exact h

/-- Every joint atom is an actual self-adjoint projection. -/
theorem atom_projection {m : ℕ} (T : Fin m → R) (hT : ∀ a, IsStarProjection (T a))
    (hc : ∀ a b, Commute (T a) (T b)) (b : Fin m → Bool) : IsStarProjection (atom T b) := by
  induction m with
  | zero => simp [atom]
  | succ m ih =>
    have he : b = Fin.cons (b 0) (fun a => b a.succ) := by
      ext a
      exact Fin.cases rfl (fun _ => rfl) a
    rw [he, atom_cons]
    apply IsStarProjection.mul
    · cases b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (hT 0).one_sub
      · exact hT 0
    · exact ih (fun a => T a.succ) (fun a => hT a.succ) (fun a c => hc a.succ c.succ) _
    · apply Commute.list_prod_right
      intro z hz
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hz
      exact choice_commute (hc 0 a.succ) (b 0) (b a.succ)

omit [StarRing R] in
/-- The sum of all joint atoms is one, even without commuting or projection hypotheses. -/
theorem sum_atoms {m : ℕ} (T : Fin m → R) : (∑ b : Fin m → Bool, atom T b) = 1 := by
  induction m with
  | zero => simp [atom]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, atom_cons,
      ← Finset.mul_sum, ih, mul_one, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte]
    abel

omit [StarRing R] in
/-- Each given projection is recovered as the corresponding binary marginal. -/
theorem atom_marginal {m : ℕ} (T : Fin m → R) (a : Fin m) :
    (∑ b : Fin m → Bool, if b a then atom T b else 0) = T a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, atom_cons]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [Fin.cons_zero, ← Finset.mul_sum, sum_atoms]
    · simp only [Fin.cons_succ, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have hs (c : R) : (∑ b : Fin m → Bool,
          if b j then c * atom (fun k => T k.succ) b else 0) = c * T j.succ := by
        rw [← ih (fun k => T k.succ) j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> simp
      rw [hs, hs]
      noncomm_ring

end WignerDilation.OperatorProofs.Support.CommutingProjectionAtoms
