import BasesSharp.Field

set_option autoImplicit false

/-!
# Rotating bases of small coherence so that they contain a regular simplex
-/

namespace BasesSharp

open scoped InnerProductSpace

section Rotate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The image of `v` under the reflection that exchanges the unit vectors `f` and `s`. -/
noncomputable def refl (f s v : E) : E := v - (2 * (⟪f - s, v⟫_ℝ / ‖f - s‖ ^ 2)) • (f - s)

theorem refl_eq (f s v : E) : refl f s v = (ℝ ∙ (f - s))ᗮ.reflection v := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, refl]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [neg_sub, mul_smul, two_smul ℝ, two_smul ℕ]

theorem norm_sub_sq_unit {f s : E} (hf : ‖f‖ = 1) (hs : ‖s‖ = 1) :
    ‖f - s‖ ^ 2 = 2 - 2 * ⟪f, s⟫_ℝ := by
  rw [norm_sub_sq_real, hf, hs]; ring

theorem refl_self {f s : E} (hf : ‖f‖ = 1) (hs : ‖s‖ = 1) (h : f ≠ s) : refl f s f = s := by
  have hn : ‖f - s‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have h1 : ⟪f - s, f⟫_ℝ = ‖f - s‖ ^ 2 / 2 := by
    rw [norm_sub_sq_unit hf hs, inner_sub_left, real_inner_self_eq_norm_sq, hf,
      real_inner_comm f s]
    ring
  have h2 : 2 * (⟪f - s, f⟫_ℝ / ‖f - s‖ ^ 2) = 1 := by
    rw [h1]; field_simp
  rw [refl, h2, one_smul, sub_sub_cancel]

variable {f s v f' s' v' : E} {ε : ℝ}

/-- The size of the reflection coefficient. -/
theorem abs_coeff_le (hf : ‖f‖ = 1) (hs : ‖s‖ = 1) (hε1 : ε ≤ 1 / 4) (hfs : |⟪f, s⟫_ℝ| ≤ 2 * ε)
    (hfv : ⟪f, v⟫_ℝ = 0) (hsv : |⟪s, v⟫_ℝ| ≤ 2 * ε) :
    |2 * (⟪f - s, v⟫_ℝ / ‖f - s‖ ^ 2)| ≤ 4 * ε := by
  have h1 : 1 ≤ ‖f - s‖ ^ 2 := by
    rw [norm_sub_sq_unit hf hs]
    have := (abs_le.1 hfs).2
    linarith
  rw [inner_sub_left, hfv, zero_sub, abs_mul, abs_div, abs_neg, abs_two,
    abs_of_pos (by linarith : 0 < ‖f - s‖ ^ 2)]
  have h2 : |⟪s, v⟫_ℝ| / ‖f - s‖ ^ 2 ≤ |⟪s, v⟫_ℝ| := div_le_self (abs_nonneg _) h1
  linarith

omit [InnerProductSpace ℝ E] in
theorem norm_sub_le_two (hf : ‖f‖ = 1) (hs : ‖s‖ = 1) : ‖f - s‖ ≤ 2 := by
  have := norm_sub_le f s
  rw [hf, hs] at this
  linarith

theorem abs_inner_le_two {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (ha : 0 ≤ a) :
    |⟪x, y⟫_ℝ| ≤ a * b :=
  (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) ha)

/-- A simplex vector against a reflected vector. -/
theorem abs_inner_simplex_le (hf' : ‖f'‖ = 1) (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1) (hε : 0 ≤ ε)
    (hc : |2 * (⟪f' - s', v'⟫_ℝ / ‖f' - s'‖ ^ 2)| ≤ 4 * ε) (hsv : |⟪s, v'⟫_ℝ| ≤ 2 * ε) :
    |⟪s, refl f' s' v'⟫_ℝ| ≤ 10 * ε := by
  rw [refl, inner_sub_right, real_inner_smul_right]
  generalize 2 * (⟪f' - s', v'⟫_ℝ / ‖f' - s'‖ ^ 2) = c at *
  have h1 := abs_inner_le_two hs.le (norm_sub_le_two hf' hs') zero_le_one
  have h2 := abs_sub (⟪s, v'⟫_ℝ) (c * ⟪s, f' - s'⟫_ℝ)
  rw [abs_mul] at h2
  have h3 : |c| * |⟪s, f' - s'⟫_ℝ| ≤ 4 * ε * (1 * 2) :=
    mul_le_mul hc h1 (abs_nonneg _) (by linarith)
  linarith

/-- Two reflected vectors. -/
theorem abs_inner_refl_le (hf : ‖f‖ = 1) (hf' : ‖f'‖ = 1) (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1)
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : |2 * (⟪f - s, v⟫_ℝ / ‖f - s‖ ^ 2)| ≤ 4 * ε)
    (hc' : |2 * (⟪f' - s', v'⟫_ℝ / ‖f' - s'‖ ^ 2)| ≤ 4 * ε) (hvv : |⟪v, v'⟫_ℝ| ≤ ε) :
    |⟪refl f s v, refl f' s' v'⟫_ℝ| ≤ 81 * ε := by
  rw [refl, refl]
  generalize 2 * (⟪f - s, v⟫_ℝ / ‖f - s‖ ^ 2) = c at *
  generalize 2 * (⟪f' - s', v'⟫_ℝ / ‖f' - s'‖ ^ 2) = c' at *
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  have h1 := abs_inner_le_two hv.le (norm_sub_le_two hf' hs') zero_le_one
  have h2 := abs_inner_le_two (norm_sub_le_two hf hs) hv'.le zero_le_two
  have h3 := abs_inner_le_two (norm_sub_le_two hf hs) (norm_sub_le_two hf' hs') zero_le_two
  have k1 : |c' * ⟪v, f' - s'⟫_ℝ| ≤ 4 * ε * (1 * 2) := by
    rw [abs_mul]; exact mul_le_mul hc' h1 (abs_nonneg _) (by linarith)
  have k2 : |c * ⟪f - s, v'⟫_ℝ| ≤ 4 * ε * (2 * 1) := by
    rw [abs_mul]; exact mul_le_mul hc h2 (abs_nonneg _) (by linarith)
  have k3 : |c * (c' * ⟪f - s, f' - s'⟫_ℝ)| ≤ 4 * ε * (4 * ε * (2 * 2)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hc (mul_le_mul hc' h3 (abs_nonneg _) (by linarith)) (by positivity)
      (by linarith)
  have k4 : 4 * ε * (4 * ε * (2 * 2)) ≤ 64 * ε := by nlinarith
  have a1 := abs_le.1 hvv
  have a2 := abs_le.1 k1
  have a3 := abs_le.1 k2
  have a4 := abs_le.1 k3
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

end Rotate

end BasesSharp
