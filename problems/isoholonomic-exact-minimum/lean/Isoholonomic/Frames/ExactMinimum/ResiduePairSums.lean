import Isoholonomic.Frames.ExactMinimum.ResidueChains

namespace Isoholonomic.ResiduePairSums

open scoped BigOperators
open Isoholonomic.SpectralChain Isoholonomic.ResidueChains

noncomputable section

/-- The recursive symmetric cost is the diagonal and the strictly ordered pair sum. -/
theorem symmetricPhaseCost_ofFn {m : ℕ} (q : Fin m → ℝ) (hq : Monotone q) :
    symmetricPhaseCost (List.ofFn q) =
      (∑ i, q i * (1 - q i)) + ∑ i, ∑ j, if i < j then q i * (1 - q j) else 0 := by
  induction m with
  | zero => simp [symmetricPhaseCost]
  | succ m ih =>
    have htail : Monotone (fun i : Fin m => q i.succ) :=
      fun _ _ hij => hq (Fin.succ_le_succ_iff.mpr hij)
    rw [List.ofFn_succ, symmetricPhaseCost, ih _ htail]
    rw [← List.ofFn_comp', List.sum_ofFn]
    rw [Fin.sum_univ_succ (fun i => q i * (1 - q i))]
    rw [Fin.sum_univ_succ (fun i => ∑ j, if i < j then q i * (1 - q j) else 0)]
    have hhead : (∑ j : Fin (m + 1), if 0 < j then q 0 * (1 - q j) else 0) =
        ∑ j : Fin m, pairKernel (q 0) (q j.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
      apply Finset.sum_congr rfl
      intro j _
      have h := hq (Fin.zero_le j.succ)
      simp [pairKernel, min_eq_left h, max_eq_right h]
    have hrows : (∑ i : Fin m, ∑ j : Fin (m + 1),
        if i.succ < j then q i.succ * (1 - q j) else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then q i.succ * (1 - q j.succ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [hhead, hrows]
    ring

private theorem compressionIndex_mod {m d : ℕ} (r : Fin d)
    (i : Fin (chainLength m r)) : (compressionIndex r i).val % d = r.val := by
  rw [compressionIndex_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Summing ordered pairs in the residue chains is the same as summing the
ordered pairs of the original coordinates with equal residues. -/
theorem sum_chainPairs {M : Type*} [AddCommMonoid M] {m d : ℕ} (hd : 0 < d)
    (f : Fin m → Fin m → M) :
    (∑ r : Fin d, ∑ i : Fin (chainLength m r), ∑ j : Fin (chainLength m r),
      if i < j then f (compressionIndex r i) (compressionIndex r j) else 0) =
    ∑ i : Fin m, ∑ j : Fin m, if i < j ∧ i.val % d = j.val % d then f i j else 0 := by
  rw [← sum_compression hd (fun i : Fin m => ∑ j : Fin m,
    if i < j ∧ i.val % d = j.val % d then f i j else 0)]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_compression hd (fun j : Fin m =>
    if compressionIndex r i < j ∧ (compressionIndex r i).val % d = j.val % d then
      f (compressionIndex r i) j else 0)]
  symm
  rw [Finset.sum_eq_single r]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [compressionIndex_mod, and_true]
    simp only [(compressionIndex_strictMono (m := m) r).lt_iff_lt]
  · intro s _ hsr
    have hrs : r.val ≠ s.val := fun h => hsr (Fin.ext h.symm)
    simp only [compressionIndex_mod, hrs, and_false, if_false, Finset.sum_const_zero]
  · simp

/-- The complete normalized residue cost as the explicit coordinate pair sum. -/
theorem sum_symmetricPhaseCost_chainPhases {m d : ℕ} (hd : 0 < d)
    (q : Fin m → ℝ) (hq : Monotone q) :
    (∑ r : Fin d, symmetricPhaseCost (chainPhases q r)) =
      (∑ i, q i * (1 - q i)) +
        ∑ i, ∑ j, if i < j ∧ i.val % d = j.val % d then q i * (1 - q j) else 0 := by
  have hchain (r : Fin d) := symmetricPhaseCost_ofFn
    (fun k => q (compressionIndex r k)) (hq.comp (compressionIndex_strictMono r).monotone)
  simp only [chainPhases, hchain, Finset.sum_add_distrib]
  rw [sum_compression hd (fun i => q i * (1 - q i)),
    sum_chainPairs hd (fun i j => q i * (1 - q j))]

end
end Isoholonomic.ResiduePairSums

#print axioms Isoholonomic.ResiduePairSums.sum_symmetricPhaseCost_chainPhases
