import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Sign cancellation

Flipping a single coordinate pairs opposite terms. The identities hold
for every finite set of coordinates.
-/

namespace WignerDilation

open Finset
open scoped BigOperators

/-- A vertex of the sign cube. -/
abbrev Signs (ι : Type*) := ι → Bool

/-- The real-valued coordinate of a sign vertex. -/
def sign {ι : Type*} (ε : Signs ι) (i : ι) : ℝ :=
  if ε i then 1 else -1

theorem sign_sq {ι : Type*} (ε : Signs ι) (i : ι) : sign ε i * sign ε i = 1 := by
  cases h : ε i <;> norm_num [sign, h]

variable {ι : Type*} [DecidableEq ι]

/-- Flip a single coordinate of the sign cube. -/
def flip (i : ι) : Signs ι ≃ Signs ι where
  toFun ε j := if j = i then !(ε j) else ε j
  invFun ε j := if j = i then !(ε j) else ε j
  left_inv ε := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv ε := by
    funext j
    by_cases h : j = i <;> simp [h]

theorem sign_flip_self (ε : Signs ι) (i : ι) : sign (flip i ε) i = -sign ε i := by
  cases h : ε i <;> norm_num [flip, sign, h]

theorem sign_flip_of_ne (ε : Signs ι) {i j : ι} (h : j ≠ i) :
    sign (flip i ε) j = sign ε j := by
  simp [flip, sign, h]

variable [Fintype ι]

private theorem sum_of_odd (i : ι) (f : Signs ι → ℝ)
    (h : ∀ ε, f (flip i ε) = -f ε) : ∑ ε, f ε = 0 := by
  have he : (∑ ε, f (flip i ε)) = ∑ ε, f ε := (flip i).sum_comp f
  simp_rw [h, Finset.sum_neg_distrib] at he
  linarith

theorem sum_sign (i : ι) : ∑ ε : Signs ι, sign ε i = 0 :=
  sum_of_odd i _ fun ε => sign_flip_self ε i

theorem sum_sign_pair (i j : ι) :
    ∑ ε : Signs ι, sign ε i * sign ε j =
      if i = j then (Fintype.card (Signs ι) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [sign_sq]
  · rw [if_neg h]
    refine sum_of_odd i _ fun ε => ?_
    rw [sign_flip_self, sign_flip_of_ne ε (Ne.symm h), neg_mul]

theorem sum_sign_triple (i j k : ι) : ∑ ε : Signs ι, sign ε i * sign ε j * sign ε k = 0 := by
  by_cases hij : i = j
  · subst j
    simp [sign_sq, sum_sign]
  by_cases hik : i = k
  · subst k
    calc
      ∑ ε : Signs ι, sign ε i * sign ε j * sign ε i =
          ∑ ε : Signs ι, sign ε j := by
        apply Finset.sum_congr rfl
        intro ε _
        rw [mul_right_comm, sign_sq, one_mul]
      _ = 0 := sum_sign j
  refine sum_of_odd i _ fun ε => ?_
  rw [sign_flip_self, sign_flip_of_ne ε (Ne.symm hij), sign_flip_of_ne ε (Ne.symm hik),
    neg_mul, neg_mul]

end WignerDilation
