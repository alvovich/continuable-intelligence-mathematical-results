import SparseMomentExtension.ComponentLattice

/-!
# Maximal allocations of the surplus units within a lexicographic block
-/

open Set

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ]

/-- Allocate exactly b nonnegative integral units on the allowed tail indices. -/
def IsAllocation (tail : Finset κ) (b : ℕ) (q : κ → ℕ) : Prop :=
  (∀ i, q i ≠ 0 → i ∈ tail) ∧ (∑ i, q i) = b

/-- A maximal allocation uses only tail coordinates of maximum weight. -/
theorem allocation_weight_eq_iff
    (tail : Finset κ) (w : κ → ℤ) (W : ℤ) (b : ℕ) (q : κ → ℕ)
    (hmax : ∀ i ∈ tail, w i ≤ W)
    (hq : IsAllocation tail b q) :
    (∑ i, w i * (q i : ℤ)) = W * b ↔ ∀ i, q i ≠ 0 → w i = W := by
  classical
  have hsum : (∑ i, W * (q i : ℤ)) = W * b := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, hq.2]
  have hterm (i : κ) : w i * (q i : ℤ) ≤ W * q i := by
    by_cases hi : q i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_right (hmax i (hq.1 i hi)) (Int.natCast_nonneg _)
  rw [← hsum]
  constructor
  · intro he i hi
    apply le_antisymm (hmax i (hq.1 i hi))
    by_contra! hne
    have hstrict : w i * (q i : ℤ) < W * q i :=
      mul_lt_mul_of_pos_right hne (by exact_mod_cast Nat.pos_of_ne_zero hi)
    have hsumlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hterm j)
      ⟨i, Finset.mem_univ i, hstrict⟩
    exact (not_lt_of_ge he.ge) hsumlt
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = 0
    · simp [hi]
    · rw [h i hi]

/-- Integer differences of all maximal allocations in one tail block. -/
def allocationDifference (tail : Finset κ) (w : κ → ℤ) (W : ℤ) (b : ℕ) :
    Set (κ → ℤ) :=
  {z | ∃ p q : κ → ℕ, IsAllocation tail b p ∧ IsAllocation tail b q ∧
    (∑ i, w i * (p i : ℤ)) = W * b ∧ (∑ i, w i * (q i : ℤ)) = W * b ∧
    z = fun i ↦ (p i : ℤ) - (q i : ℤ)}

/-- If there is at least one surplus unit, the span of differences of all maximizing
allocations is precisely the edge span on the tied tail coordinates. -/
theorem allocationDifference_span
    (tail : Finset κ) (w : κ → ℤ) (W : ℤ) (b : ℕ) (hb : 0 < b)
    (hmax : ∀ i ∈ tail, w i ≤ W)
    (hatt : ∃ i ∈ tail, w i = W) :
    Submodule.span ℤ (allocationDifference tail w W b) =
      Submodule.span ℤ {z | ∃ i ∈ tail, ∃ j ∈ tail,
        w i = W ∧ w j = W ∧ z = coordinateEdge i j} := by
  classical
  obtain ⟨k, hk, hkw⟩ := hatt
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro z ⟨p, q, hp, hq, hwp, hwq, rfl⟩
    let v : κ → ℤ := fun i ↦ (p i : ℤ) - (q i : ℤ)
    have hsupport (i : κ) (hi : v i ≠ 0) : i ∈ tail ∧ w i = W := by
      by_cases hp0 : p i = 0
      · have hq0 : q i ≠ 0 := by
          intro hq0
          exact hi (by simp [v, hp0, hq0])
        exact ⟨hq.1 i hq0, (allocation_weight_eq_iff tail w W b q hmax hq).mp hwq i hq0⟩
      · exact ⟨hp.1 i hp0, (allocation_weight_eq_iff tail w W b p hmax hp).mp hwp i hp0⟩
    have hsum : (∑ i, v i) = 0 := by
      simp only [v, Finset.sum_sub_distrib, ← Nat.cast_sum, hp.2, hq.2, sub_self]
    have he : (∑ i, v i • coordinateEdge i k) = v := by
      simp_rw [coordinateEdge, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    change v ∈ _
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : v i = 0
    · simp [hi]
    · obtain ⟨ht, hw⟩ := hsupport i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ht, k, hk, hw, hkw, rfl⟩)
  · rintro z ⟨i, hi, j, hj, hwi, hwj, rfl⟩
    let p : κ → ℕ := Pi.single i b
    let q : κ → ℕ := Pi.single i (b - 1) + Pi.single j 1
    have hp_s (r : κ) (hr : p r ≠ 0) : r = i := by
      by_contra h
      exact hr (by simp [p, h])
    have hq_s (r : κ) (hr : q r ≠ 0) : r = i ∨ r = j := by
      by_contra! h
      exact hr (by simp [q, h.1, h.2])
    have hp : IsAllocation tail b p := by
      refine ⟨fun r hr => hp_s r hr ▸ hi, ?_⟩
      simp [p]
    have hq : IsAllocation tail b q := by
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases hq_s r hr with he | he
        · exact he ▸ hi
        · exact he ▸ hj
      · simp [q, Pi.add_apply, Finset.sum_add_distrib, Nat.sub_add_cancel hb]
    apply Submodule.subset_span
    refine ⟨p, q, hp, hq, (allocation_weight_eq_iff tail w W b p hmax hp).mpr ?_,
      (allocation_weight_eq_iff tail w W b q hmax hq).mpr ?_, ?_⟩
    · intro r hr
      exact hp_s r hr ▸ hwi
    · intro r hr
      rcases hq_s r hr with he | he
      · exact he ▸ hwi
      · exact he ▸ hwj
    · ext r
      simp only [p, q, coordinateEdge, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst j
        by_cases hri : r = i
        · subst r
          simp
          omega
        · simp [hri]
      · by_cases hri : r = i
        · subst r
          simp [hij]
          omega
        · by_cases hrj : r = j
          · subst r
            simp [Ne.symm hij]
          · simp [hri, hrj]

end SparseMomentExtension
