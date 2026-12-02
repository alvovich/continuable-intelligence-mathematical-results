import WignerDilation.OperatorProofs.Support.BinarySigns

open WignerDilation.OperatorProofs.Support

/-!
# Sign cancellation

Flipping a single coordinate pairs opposite terms. The identities hold
for every finite set of coordinates.
-/

namespace WignerDilation.OperatorProofs

open Finset
open scoped BigOperators

/-- A vertex of the sign cube. -/
abbrev Signs (ι : Type*) := ι → Bool

/-- The real-valued coordinate of a sign vertex. -/
abbrev sign {ι : Type*} (ε : Signs ι) (i : ι) : ℝ :=
  BinarySigns.sign ε i

theorem sign_sq {ι : Type*} (ε : Signs ι) (i : ι) : sign ε i * sign ε i = 1 := by
  simpa only [pow_two] using BinarySigns.sign_sq ε i

variable {ι : Type*} [DecidableEq ι]

/-- Flip a single coordinate of the sign cube. -/
abbrev flip (i : ι) : Signs ι ≃ Signs ι := BinarySigns.flip i

theorem sign_flip_self (ε : Signs ι) (i : ι) : sign (flip i ε) i = -sign ε i :=
  BinarySigns.sign_flip_same i ε

theorem sign_flip_of_ne (ε : Signs ι) {i j : ι} (h : j ≠ i) :
    sign (flip i ε) j = sign ε j :=
  BinarySigns.sign_flip_ne i j h ε

variable [Fintype ι]

private theorem sum_of_odd (i : ι) (f : Signs ι → ℝ)
    (h : ∀ ε, f (flip i ε) = -f ε) : ∑ ε, f ε = 0 := by
  have he : (∑ ε, f (flip i ε)) = ∑ ε, f ε := (flip i).sum_comp f
  simp_rw [h, Finset.sum_neg_distrib] at he
  linarith

theorem sum_sign (i : ι) : ∑ ε : Signs ι, sign ε i = 0 :=
  BinarySigns.sum_sign i

theorem sum_sign_pair (i j : ι) :
    ∑ ε : Signs ι, sign ε i * sign ε j =
      if i = j then (Fintype.card (Signs ι) : ℝ) else 0 :=
  BinarySigns.sum_sign_product i j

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

end WignerDilation.OperatorProofs
