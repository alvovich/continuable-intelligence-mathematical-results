import WordHankelGap.Basic

/-!
# Projection to the positive-degree space

The orthogonal projection onto `F²₀`, the closed span of the nonempty words, deletes the
row indexed by the empty word. It sends the vacuum approximation, which has norm one, to
zero.
-/

namespace WordHankelGap

open private unit unit_apply from WordHankelGap.Basic

private instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The projection onto `F²₀`: it sets the empty-word coordinate to zero. -/
noncomputable def positiveProj : Operator := ContinuousLinearMap.id ℝ Fock - unit [] []

theorem positiveProj_apply (x : Fock) (w : Word) :
    positiveProj x w = if w = [] then 0 else x w := by
  simp only [positiveProj, sub_apply, lp.coeFn_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, unit_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- The projection fixes exactly the vectors of `F²₀`. -/
theorem positiveProj_eq_self_iff (x : Fock) : positiveProj x = x ↔ x [] = 0 := by
  constructor
  · intro h
    have := congrArg (fun y : Fock => y []) h
    simpa [positiveProj_apply] using this.symm
  · intro h
    ext w
    rw [positiveProj_apply]
    split_ifs with hw
    · subst hw; exact h.symm
    · rfl

/-- The projection is idempotent. -/
theorem positiveProj_idem : positiveProj ∘L positiveProj = positiveProj := by
  ext x w
  simp only [ContinuousLinearMap.comp_apply, positiveProj_apply]
  split_ifs <;> rfl

/-- The projection is orthogonal (self-adjoint). -/
theorem positiveProj_symm (x y : Fock) : ⟪positiveProj x, y⟫ = ⟪x, positiveProj y⟫ := by
  have hu (z : Fock) : unit [] [] z = lp.single 2 [] (z []) := by
    ext w; rw [unit_apply]; simp [lp.single_apply, Pi.single_apply]
  simp only [positiveProj, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    inner_sub_right, hu, lp.inner_single_left, lp.inner_single_right]

/-- Composing with the projection deletes the row indexed by the empty word and keeps every
other row. -/
theorem positiveProj_comp_apply (T : Operator) (x : Fock) (w : Word) :
    (positiveProj ∘L T) x w = if w = [] then 0 else T x w := by
  rw [ContinuousLinearMap.comp_apply, positiveProj_apply]

/-- The vacuum approximation has norm one. -/
theorem norm_vacuum : ‖vacuum‖ = 1 := by
  have hv (x : Fock) : vacuum x = lp.single 2 [] (x []) := by
    ext w; simp only [vacuum]; rw [unit_apply]; simp [lp.single_apply, Pi.single_apply]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [hv, lp.norm_single (by norm_num), one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x []
  · have h := vacuum.le_opNorm (basis [])
    have hb : vacuum (basis []) = basis [] := by
      rw [hv]; simp [basis, lp.single_apply]
    rw [hb, norm_basis, mul_one] at h
    exact h

/-- The projection sends the vacuum approximation, of norm one, to zero. -/
theorem positiveProj_comp_vacuum : positiveProj ∘L vacuum = 0 := by
  ext x w
  rw [positiveProj_comp_apply]
  simp only [vacuum, unit_apply, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  split_ifs <;> rfl

end WordHankelGap
