import FranklCoatom.Optimality

/-!
# The two instances after Corollary 2

At `(n, d) = (10, 2)` three tags and three disjoint pairs give a certificate with `1035`
members, and three is the minimum. At `(n, d) = (9, 4)` the minimum is nine tags.
-/

namespace FranklCoatom

open Finset

/-- Three disjoint pairs in a core of size ten. -/
def pairBlocks : Fin 3 → Finset (Fin 10) := ![{0, 1}, {2, 3}, {4, 5}]

/-- The three pairs are pairwise disjoint and each has two points. -/
theorem pairBlocks_disjoint_card :
    (∀ i j : Fin 3, i ≠ j → Disjoint (pairBlocks i) (pairBlocks j)) ∧
      ∀ j, (pairBlocks j).card = 2 := by
  decide

/-- The three disjoint pairs form a strict-minority certificate with cutoff `2`. -/
theorem pairBlocks_certificate : Certificate 2 pairBlocks := by
  have proper : ProperBlocks pairBlocks := by
    unfold ProperBlocks
    decide
  refine ⟨proper, fun j ↦ (pairBlocks_disjoint_card.2 j).ge, ?_⟩
  refine (strict_core_iff (by decide) (by decide) proper).mpr ?_
  decide

/-- The certificate built from three disjoint pairs has `1035` members. -/
theorem pairBlocks_family_card : (family pairBlocks).card = 1035 :=
  family_card (by decide) (by decide) pairBlocks_certificate.1

/-- At `(n, d) = (10, 2)` the minimum number of tags is three. -/
theorem minimumTags_ten_two : minimumTags 10 2 = 3 := by decide

/-- At `(n, d) = (10, 2)`: three tags and three disjoint pairs give a certificate with `1035`
members, and no certificate in the class uses fewer than three tags. -/
theorem instance_ten_two :
    Certificate 2 pairBlocks ∧ (family pairBlocks).card = 1035 ∧
      ∀ m, 2 ≤ m → ∀ blocks : Fin m → Finset (Fin 10), Certificate 2 blocks → 3 ≤ m := by
  refine ⟨pairBlocks_certificate, pairBlocks_family_card, fun m two_le blocks cert ↦ ?_⟩
  simpa [minimumTags_ten_two] using
    minimumTags_optimal (n := 10) (d := 2) (by decide) (by decide) two_le cert

/-- At `(n, d) = (9, 4)` the minimum number of tags is nine. -/
theorem minimumTags_nine_four : minimumTags 9 4 = 9 := by decide

/-- At `(n, d) = (9, 4)` a certificate with nine tags exists and every certificate in the
class has at least nine tags. -/
theorem instance_nine_four :
    (∃ blocks : Fin 9 → Finset (Fin 9), Certificate 4 blocks) ∧
      ∀ m, 2 ≤ m → ∀ blocks : Fin m → Finset (Fin 9), Certificate 4 blocks → 9 ≤ m := by
  refine ⟨?_, fun m two_le blocks cert ↦ ?_⟩
  · have h := minimumTags_attained (n := 9) (d := 4) (by decide) (by decide)
    rw [minimumTags_nine_four] at h
    exact h
  · simpa [minimumTags_nine_four] using
      minimumTags_optimal (n := 9) (d := 4) (by decide) (by decide) two_le cert

end FranklCoatom
