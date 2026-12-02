import WignerDilation.OperatorProofs.ShiftNorm

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The upper edge of the shifted real part of an isometry with a unit defect vector.
The finite sums of its defect orbit have Rayleigh quotients tending to the upper endpoint. -/
theorem shifted_isometry_norm {V : H →L[ℂ] H} (hV : Isometry V)
    (v : H) (hv : ‖v‖ = 1) (h0 : V.adjoint v = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖b • (1 : H →L[ℂ] H) + a • (V + star V)‖ = b + 2 * a := by
  let T : H →L[ℂ] H := b • (1 : H →L[ℂ] H) + a • (V + star V)
  let w : ℕ → H := fun n ↦ Nat.rec v (fun _ y ↦ V y) n
  have hw0 : w 0 = v := rfl
  have hws (n : ℕ) : w (n + 1) = V (w n) := rfl
  have hin := V.inner_map_map_iff_adjoint_comp_self.mpr
    (V.isometry_iff_adjoint_comp_self.mp hV)
  have ho (m n : ℕ) : ⟪w m, w n⟫_ℂ = if m = n then 1 else 0 := by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => simp [hw0, inner_self_eq_norm_sq_to_K, hv]
      | succ n => rw [hws, hw0, ← adjoint_inner_left, h0]; simp
    | succ m hm =>
      cases n with
      | zero => rw [hws, hw0, ← adjoint_inner_right, h0]; simp
      | succ n => rw [hws, hws, hin, hm]; simp
  let x (n : ℕ) := ∑ i ∈ Finset.range n, w i
  have hxx (n : ℕ) : ⟪x n, x n⟫_ℂ = n := by
    simp only [x, sum_inner, inner_sum, ho, Finset.sum_ite_eq', Finset.mem_range]
    exact Finset.sum_congr rfl (fun _ hi ↦ if_pos (Finset.mem_range.mp hi)) |>.trans (by simp)
  have hxV (n : ℕ) : ⟪x (n + 1), V (x (n + 1))⟫_ℂ = n := by
    simp only [x, map_sum, sum_inner, inner_sum, ← hws, ho]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, if_false, add_zero, Nat.succ_lt_succ_iff]
    exact Finset.sum_congr rfl (fun _ hi ↦ if_pos (Finset.mem_range.mp hi)) |>.trans (by simp)
  have hxA (n : ℕ) : ⟪x (n + 1), V.adjoint (x (n + 1))⟫_ℂ = n := by
    rw [adjoint_inner_right, ← inner_conj_symm]
    simp [hxV n]
  apply le_antisymm
  · apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      isometry_add_adjoint_norm hV v hv h0]
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [mul_le_mul_of_nonneg_left h1 hb]
  · change b + 2 * a ≤ ‖T‖
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt ((‖T‖ - b) / (b + 2 * a - ‖T‖))
    let y := x (n + 1)
    have hnorm : ‖y‖ ^ 2 = (n : ℝ) + 1 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (⟪x (n + 1), x (n + 1)⟫_ℂ).re = _
      rw [hxx]
      simp
    have hRayleigh : (⟪y, T y⟫_ℂ).re = b * ((n : ℝ) + 1) + a * (2 * (n : ℝ)) := by
      change (⟪x (n + 1), (b : ℂ) • x (n + 1) +
        (a : ℂ) • (V (x (n + 1)) + V.adjoint (x (n + 1)))⟫_ℂ).re = _
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, hxx, hxV, hxA]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.one_re, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    have hbound : (⟪y, T y⟫_ℂ).re ≤ ‖T‖ * ((n : ℝ) + 1) := calc
      _ ≤ ‖y‖ * ‖T y‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖y‖ * (‖T‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = ‖T‖ * ((n : ℝ) + 1) := by rw [← hnorm]; ring
    have hh := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
    nlinarith

end WignerDilation.OperatorProofs
