import Mathlib

set_option autoImplicit false

/-!
# From sums over `Set.Icc` of `ℕ+` to sums over `Finset.Icc` of `ℕ`

The statements sum over `Set.Icc a b` of `ℕ+` (the notation of formal-conjectures, which elaborates
to `Set.toFinset` with the `Fintype` instance of the interval). The proofs work with
`Finset.Icc (a : ℕ) (b : ℕ)`.
-/

namespace HarmonicComparable

/-- The finite set behind the sum over `Set.Icc a b` of `ℕ+` is `Finset.Icc a b`. -/
theorem toFinset_Icc_eq (a b : ℕ+) : (Set.Icc a b).toFinset = Finset.Icc a b := by
  ext x
  simp only [Set.mem_toFinset, Set.mem_Icc, Finset.mem_Icc]

/-- The sum of `1 / n` over `Set.Icc a b` of `ℕ+` equals the sum over `Finset.Icc a b` of `ℕ`. -/
theorem sum_Icc_pnat (a b : ℕ+) :
    ∑ n ∈ Set.Icc a b, ((n : ℕ+)⁻¹ : ℚ) = ∑ m ∈ Finset.Icc (a : ℕ) (b : ℕ), (1 : ℚ) / m := by
  rw [toFinset_Icc_eq, ← PNat.map_subtype_embedding_Icc]
  symm
  exact (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun n _ => by rw [one_div]; rfl)

end HarmonicComparable
