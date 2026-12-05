import BasesSharp.Simplex

set_option autoImplicit false

/-!
# The generalized uncertainty principle

The inequality of R. Gribonval and M. Nielsen for a vector in the kernel of a union of `L`
orthonormal bases.
-/

namespace BasesSharp

open scoped InnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type} [Fintype ι] {L : ℕ}

/-- The generalized uncertainty principle: for a nonzero vector `G` in the kernel of the dictionary,
with `m l` nonzero entries in the block of the basis `l`. -/
theorem uncertainty (B : Fin L → OrthonormalBasis ι 𝕜 E) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_𝕜‖ ≤ μ) {G : Fin L → ι → 𝕜}
    (hker : ∑ l, ∑ i, G l i • B l i = 0) (hne : ∃ l i, G l i ≠ 0) {m : Fin L → ℕ}
    (hm : ∀ l, ∃ s : Finset ι, s.card ≤ m l ∧ ∀ i, i ∉ s → G l i = 0) :
    ∑ l, 1 / (1 + μ * m l) ≤ (L : ℝ) - 1 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin L → ℝ, a = fun l => ∑ i, ‖G l i‖ := ⟨_, rfl⟩
  have ha0 : ∀ l, 0 ≤ a l := fun l => by rw [ha]; positivity
  have hS : 0 < ∑ l, a l := by
    obtain ⟨l, i, h⟩ := hne
    refine Finset.sum_pos' (fun l _ => ha0 l) ⟨l, Finset.mem_univ l, ?_⟩
    rw [ha]
    exact Finset.sum_pos' (fun i _ => norm_nonneg _) ⟨i, Finset.mem_univ i, norm_pos_iff.2 h⟩
  -- one coefficient
  have hcoef : ∀ l i, ‖G l i‖ ≤ μ * (∑ k, a k - a l) := by
    intro l i
    have h1 : ⟪B l i, ∑ k, ∑ j, G k j • B k j⟫_𝕜 = 0 := by rw [hker, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h1
    have h2 : ⟪B l i, ∑ j, G l j • B l j⟫_𝕜 = G l i := by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, (B l).orthonormal.1 i]
        simp
      · intro j _ hj
        rw [inner_smul_right, (B l).orthonormal.2 (Ne.symm hj), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [h2] at h1
    have h3 : G l i = -∑ k ∈ Finset.univ.erase l, ⟪B l i, ∑ j, G k j • B k j⟫_𝕜 :=
      eq_neg_of_add_eq_zero_left h1
    have h4 : ∀ k ∈ Finset.univ.erase l, ‖⟪B l i, ∑ j, G k j • B k j⟫_𝕜‖ ≤ μ * a k := by
      intro k hk
      rw [inner_sum, ha, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [inner_smul_right, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hμ _ _ _ _ (Finset.ne_of_mem_erase hk).symm)
        (norm_nonneg _)
    rw [h3, norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h4).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), add_sub_cancel_left]
  -- one block
  have hblock : ∀ l, 1 / (1 + μ * m l) ≤ 1 - a l / ∑ k, a k := by
    intro l
    obtain ⟨s, hs, hs0⟩ := hm l
    have hle : a l ≤ ∑ k, a k := Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ l)
    have h1 : a l = ∑ i ∈ s, ‖G l i‖ := by
      rw [ha]
      refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
      rw [hs0 i hi, norm_zero]
    have h2 : a l ≤ m l * (μ * (∑ k, a k - a l)) := by
      have h3 : a l ≤ s.card * (μ * (∑ k, a k - a l)) := by
        rw [h1]
        refine (Finset.sum_le_sum fun i _ => hcoef l i).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ← h1]
      refine h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ?_)
      exact mul_nonneg hμ0 (by linarith)
    have hd : 0 < 1 + μ * m l := by positivity
    rw [div_le_iff₀ hd, sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
      ← le_sub_iff_add_le', add_sub_cancel_left, div_le_iff₀ hS]
    nlinarith
  refine (Finset.sum_le_sum fun l _ => hblock l).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hS.ne']
  simp

end BasesSharp
