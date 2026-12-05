import GolombRuler.Table

/-!
# The finite inequalities

The inequality of a cut and the inequality of a gap, for a ruler and a strong WT-triple at the
scale `1 / h`.
-/

set_option autoImplicit false

open MeasureTheory Finset

open scoped NNReal ENNReal

namespace GolombRuler

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {υ α β σ : ℝ} {w t : Ω → ℝ → ℝ≥0∞} {γ : ℕ} {A : Finset ℤ} {h : ℝ}

theorem cell_bounds {a : ℤ} {x : ℝ} (hx : x ∈ Set.Ioo (a • h) ((a + 1) • h)) :
    (a : ℝ) * h < x ∧ x < ((a : ℝ) + 1) * h := by
  have h1 := hx.1
  have h2 := hx.2
  rw [zsmul_eq_mul] at h1 h2
  push_cast at h2
  exact ⟨h1, h2⟩

/-- The inequality of a cut: `n` elements of the ruler in `[0, N)` are smaller than `N₀`. -/
theorem cut_inequality (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hk : γ ≤ #A) (hh : 0 < h)
    {N N₀ : ℤ} (hAN : ∀ a ∈ A, 0 ≤ a ∧ a < N) (h0 : 0 ≤ N₀) (hσ : σ ≤ N * h) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    h * (#A + θ * #{a ∈ A | a < N₀}) ^ 2 ≤
      ((#A - γ) * (h * β) + γ) *
        (N * h + α + (2 * θ + θ ^ 2) * (N₀ * h + α + υ)) := by
  have hυ := W.pos
  have hσυ := W.le
  have hα := W.alpha_pos
  have hN0 : (0 : ℝ) ≤ N₀ := by exact_mod_cast h0
  have hN : 0 ≤ N * h := by linarith
  have key := basic_real (P := P) (m := fun a => if a < N₀ then 1 + θ else 1) hA hk hh W.meas_w
    (measurable_lift W.meas_t σ (N * h) (N₀ * h) θ) W.mass
    (fun a _ => by split_ifs <;> positivity) (fun a ha x hx => by
      obtain ⟨hx1, hx2⟩ := cell_bounds hx
      obtain ⟨ha1, ha2⟩ := hAN a ha
      have ha1' : (0 : ℝ) ≤ a := by exact_mod_cast ha1
      have ha2' : (a : ℝ) + 1 ≤ N := by exact_mod_cast ha2
      have hmem : x ∈ Set.Ioo (0 : ℝ) (N * h) :=
        ⟨by nlinarith, by nlinarith⟩
      split_ifs with hlt
      · have hlt' : (a : ℝ) + 1 ≤ N₀ := by exact_mod_cast hlt
        exact W.lift_test_left hσ hmem (by nlinarith)
      · rw [ENNReal.ofReal_one]
        exact W.lift_test hσ hθ hmem)
    W.beta_pos.le (V := N * h + α + (2 * θ + θ ^ 2) * (N₀ * h + α + υ)) (by positivity) W.sq
    (W.lift_cost hσ (by positivity) hθ)
  refine le_trans (le_of_eq ?_) key
  congr 2
  have e : ∀ a : ℤ, (if a < N₀ then 1 + θ else 1 : ℝ) = 1 + if a < N₀ then θ else 0 := by
    intro a
    split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- The inequality of two tables. -/
theorem two_tables (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hk : γ ≤ #A) (hh : 0 < h)
    {N₁ N₂ N : ℤ} (hAN : ∀ a ∈ A, (0 ≤ a ∧ a < N₁) ∨ (N₂ ≤ a ∧ a < N))
    {T T' : Ω → ℝ → ℝ≥0∞} {c c' : ℝ} (hT : IsTable P w T 0 (N₁ * h) c)
    (hT' : IsTable P w T' (N₂ * h) (N * h) c') (h0 : 0 ≤ N₁ * h + c)
    (h0' : 0 ≤ N * h - N₂ * h + c') :
    h * (#A : ℝ) ^ 2 ≤ ((#A - γ) * (h * β) + γ) * ((N₁ + N - N₂) * h + (c + c')) := by
  have hm : Measurable (Function.uncurry fun ω x => T ω x ⊔ T' ω x) := hT.meas.sup hT'.meas
  have key := basic_real (P := P) (m := fun _ => 1) hA hk hh W.meas_w hm W.mass
    (fun a _ => zero_le_one) (fun a ha x hx => by
      obtain ⟨hx1, hx2⟩ := cell_bounds hx
      rw [ENNReal.ofReal_one]
      rcases hAN a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have ha1' : (0 : ℝ) ≤ a := by exact_mod_cast ha1
        have ha2' : (a : ℝ) + 1 ≤ N₁ := by exact_mod_cast ha2
        have hx' : x ∈ Set.Ioo 0 (N₁ * h) := ⟨by nlinarith, by nlinarith⟩
        exact (hT.test x hx').trans (W.test_mono (T := T) (T' := fun ω x => T ω x ⊔ T' ω x)
          fun ω y _ => le_sup_left)
      · have ha1' : (N₂ : ℝ) ≤ a := by exact_mod_cast ha1
        have ha2' : (a : ℝ) + 1 ≤ N := by exact_mod_cast ha2
        have hx' : x ∈ Set.Ioo (N₂ * h) (N * h) := ⟨by nlinarith, by nlinarith⟩
        exact (hT'.test x hx').trans (W.test_mono (T := T') (T' := fun ω x => T ω x ⊔ T' ω x)
          fun ω y _ => le_sup_right))
    W.beta_pos.le (V := N₁ * h - 0 + c + (N * h - N₂ * h + c')) (by linarith) W.sq
    (sup_cost hT hT' (by linarith) h0')
  rw [sum_const, nsmul_eq_mul, mul_one] at key
  refine key.trans (le_of_eq ?_)
  ring

/-- The inequality of a gap with a constant table. -/
theorem gap_inequality_const (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hk : γ ≤ #A)
    (hh : 0 < h) {N₁ N₂ N : ℤ} (hAN : ∀ a ∈ A, (0 ≤ a ∧ a < N₁) ∨ (N₂ ≤ a ∧ a < N))
    (h1 : 0 ≤ N₁) (h2 : N₂ ≤ N) :
    h * (#A : ℝ) ^ 2 ≤ ((#A - γ) * (h * β) + γ) * ((N₁ + N - N₂) * h + 2 * υ) := by
  have hυ := W.pos
  have h1' : 0 ≤ N₁ * h := mul_nonneg (by exact_mod_cast h1) hh.le
  have h2' : N₂ * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hh.le
  obtain ⟨T, hT⟩ := W.table_const 0 (N₁ * h)
  obtain ⟨T', hT'⟩ := W.table_const (N₂ * h) (N * h)
  have := two_tables W hA hk hh hAN hT hT' (by linarith) (by linarith)
  rwa [← two_mul] at this

/-- The inequality of a gap: one of the two intervals is long. -/
theorem gap_inequality (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hk : γ ≤ #A)
    (hh : 0 < h) {N₁ N₂ N : ℤ} (hAN : ∀ a ∈ A, (0 ≤ a ∧ a < N₁) ∨ (N₂ ≤ a ∧ a < N))
    (h1 : 0 ≤ N₁) (h2 : N₂ ≤ N) (hσ : σ ≤ N₁ * h ∨ σ ≤ (N - N₂) * h) :
    h * (#A : ℝ) ^ 2 ≤ ((#A - γ) * (h * β) + γ) * ((N₁ + N - N₂) * h + (α + υ)) := by
  have hυ := W.pos
  have hα := W.alpha_pos
  have h1' : 0 ≤ N₁ * h := mul_nonneg (by exact_mod_cast h1) hh.le
  have h2' : N₂ * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hh.le
  rcases hσ with hσ | hσ
  · obtain ⟨T', hT'⟩ := W.table_const (N₂ * h) (N * h)
    exact two_tables W hA hk hh hAN (W.table hσ) hT' (by linarith) (by linarith)
  · obtain ⟨T, hT⟩ := W.table_const 0 (N₁ * h)
    have hT' := (W.table hσ).shift (N₂ * h)
    rw [zero_add, ← add_mul, sub_add_cancel] at hT'
    have := two_tables W hA hk hh hAN hT hT' (by linarith) (by linarith)
    rwa [add_comm υ α] at this

end GolombRuler
