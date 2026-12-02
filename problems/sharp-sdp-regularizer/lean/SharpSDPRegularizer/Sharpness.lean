import SharpSDPRegularizer.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Sharpness on an interval

The model radius and the data radius are both one. The observation and target
are identities. A rational parametrization gives exact error ratios.
-/

namespace SharpSDPRegularizer

open Set

/-- The scalar model map for the interval of radius `A`. -/
noncomputable def scalarModel (A : ℝ) : ℝ →L[ℝ] ℝ :=
  A⁻¹ • ContinuousLinearMap.id ℝ ℝ

/-- The scalar observation and target. -/
abbrev scalarIdentity : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

private theorem scalar_gram (A c d h : ℝ) :
    c * ‖scalarModel A h‖ ^ 2 + d * ‖scalarIdentity h‖ ^ 2 =
      (c / A ^ 2 + d) * h ^ 2 := by
  simp [scalarModel, Real.norm_eq_abs, mul_pow, sq_abs, div_eq_mul_inv, inv_pow]
  ring

private theorem scalar_dom (A c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Dominates (scalarModel A) scalarIdentity scalarIdentity c d ↔ 1 ≤ c / A ^ 2 + d := by
  constructor
  · intro h
    have hh := h.2.2 1
    rw [scalar_gram] at hh
    simpa using hh
  · intro h
    refine ⟨hc, hd, fun v => ?_⟩
    rw [scalar_gram]
    simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right h (sq_nonneg v)

private theorem scalar_residual (A y c d x : ℝ) :
    weighted (residual (scalarModel A) 0) (residual scalarIdentity y) c d x =
      (c / A ^ 2) * x ^ 2 + d * (x - y) ^ 2 := by
  simp [weighted, residual, scalarModel, Real.norm_eq_abs, mul_pow, sq_abs,
    div_eq_mul_inv, inv_pow]
  ring

private theorem quadratic_square (C d y x : ℝ) (hs : 0 < C + d) :
    C * x ^ 2 + d * (x - y) ^ 2 = C * d * y ^ 2 / (C + d) +
      (C + d) * (x - d * y / (C + d)) ^ 2 := by
  field_simp [hs.ne']
  ring

private theorem scalar_minimizer (A y c d : ℝ) (hs : 0 < c / A ^ 2 + d) :
    Minimizer (residual (scalarModel A) 0) (residual scalarIdentity y) c d
      (d * y / (c / A ^ 2 + d)) := by
  intro x
  simp only [scalar_residual]
  rw [quadratic_square (c / A ^ 2) d y (d * y / (c / A ^ 2 + d)) hs,
    quadratic_square (c / A ^ 2) d y x hs]
  have h := mul_nonneg hs.le (sq_nonneg (x - d * y / (c / A ^ 2 + d)))
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  linarith

private theorem scalar_reduced (A y c d : ℝ) (hA : A ≠ 0) (hs : 0 < c / A ^ 2 + d)
    (hy : y ^ 2 = A ^ 2 - 1) :
    objective (residual (scalarModel A) 0) (residual scalarIdentity y) 1 1 c d =
      (c / A ^ 2 + d) + (A ^ 2 - 1) * (c / A ^ 2) ^ 2 / (c / A ^ 2 + d) := by
  rw [objective, minimum_eq_of_minimizer (scalar_minimizer A y c d hs), scalar_residual]
  rw [quadratic_square (c / A ^ 2) d y (d * y / (c / A ^ 2 + d)) hs, hy]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, mul_one]
  let C := c / A ^ 2
  have hc : c = A ^ 2 * C := by dsimp [C]; field_simp
  change c + d - C * d * (A ^ 2 - 1) / (C + d) =
    C + d + (A ^ 2 - 1) * C ^ 2 / (C + d)
  rw [hc]
  have hs' : C + d ≠ 0 := hs.ne'
  field_simp [hs']
  ring

/-- The sharpness family attains the original SDP optimum at weights `(0, 1)`. -/
theorem scalar_sdp_optimum {A y : ℝ} (hA : 1 < A) (hy : y ^ 2 = A ^ 2 - 1) :
    Dominates (scalarModel A) scalarIdentity scalarIdentity 0 1 ∧
    Block (scalarModel A) scalarIdentity y 0 1 (y ^ 2) ∧
    Minimizer (residual (scalarModel A) 0) (residual scalarIdentity y) 0 1 y ∧
    ∀ c d t, Dominates (scalarModel A) scalarIdentity scalarIdentity c d →
      Block (scalarModel A) scalarIdentity y c d t →
      blockObjective y 1 1 0 1 (y ^ 2) ≤ blockObjective y 1 1 c d t := by
  have hmin : Minimizer (residual (scalarModel A) 0) (residual scalarIdentity y) 0 1 y := by
    intro z
    simpa [scalar_residual] using sq_nonneg (z - y)
  have hB : Block (scalarModel A) scalarIdentity y 0 1 (y ^ 2) := by
    apply (block_iff (scalarModel A) scalarIdentity y (by norm_num) (by norm_num) hmin).2
    rw [minimum_eq_of_minimizer hmin, scalar_residual]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨(scalar_dom A 0 1 (by norm_num) (by norm_num)).2 (by norm_num), hB, hmin, ?_⟩
  intro c d t hD hBt
  have hs₁ := (scalar_dom A c d hD.1 hD.2.1).mp hD
  have hs : 0 < c / A ^ 2 + d := zero_lt_one.trans_le hs₁
  have ha : 0 < A := zero_lt_one.trans hA
  have hl := (block_iff (scalarModel A) scalarIdentity y hD.1 hD.2.1
    (scalar_minimizer A y c d hs)).1 hBt
  have ho := scalar_reduced A y c d ha.ne' hs hy
  have hnon : 0 ≤ (A ^ 2 - 1) * (c / A ^ 2) ^ 2 / (c / A ^ 2 + d) :=
    div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) hs.le
  unfold blockObjective objective at *
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [Real.norm_eq_abs, sq_abs] at hl
  linarith

private theorem scalar_fiber {A y : ℝ} (hA : 1 < A)
    (hy : 0 ≤ y) (hgap' : A - y < 1) :
    Fiber (scalarModel A) scalarIdentity y 1 1 = Icc (y - 1) A := by
  have hA₀ := zero_lt_one.trans hA
  ext x
  have hscale : ‖scalarModel A x‖ ^ 2 ≤ 1 ↔ |x| ≤ A := by
    have hnorm : ‖scalarModel A x‖ = |x| / A := by
      simp [scalarModel, Real.norm_eq_abs, abs_of_pos hA₀, div_eq_mul_inv,
        mul_comm]
    rw [hnorm, sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (abs_nonneg _) hA₀.le),
      div_le_iff₀ hA₀, one_mul]
  change (‖scalarModel A x - 0‖ ^ 2 ≤ 1 ∧ ‖x - y‖ ^ 2 ≤ 1) ↔ _
  rw [sub_zero, hscale, Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one, abs_le, abs_le]
  constructor
  · rintro ⟨⟨_, h₁⟩, h₂, _⟩
    exact ⟨by linarith, h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith only [hA, hy, h₁], h₂⟩, by linarith, by linarith⟩

private theorem interval_error_and_radius {a b y : ℝ} (ha : a = y - 1) (hb : y ≤ b)
    (hby : b - y ≤ 1) :
    localError scalarIdentity (Icc a b) y = 1 ∧
    minimaxRadius scalarIdentity (Icc a b) = (b - a) / 2 := by
  have hab : a ≤ b := by linarith
  have hI : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have hr (z : ℝ) : localError scalarIdentity (Icc a b) z = max |a - z| |b - z| := by
    have hup (x : ℝ) (hx : x ∈ Icc a b) : |x - z| ≤ max |a - z| |b - z| := by
      have h₁ := neg_abs_le (a - z)
      have h₂ := le_abs_self (b - z)
      have h₃ := le_max_left |a - z| |b - z|
      have h₄ := le_max_right |a - z| |b - z|
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hB : BddAbove ((fun x : ℝ => ‖scalarIdentity x - z‖) '' Icc a b) := by
      refine ⟨max |a - z| |b - z|, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hup x hx
    refine le_antisymm (csSup_le (hI.image _) ?_) (max_le ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hup x hx
    · exact le_csSup hB ⟨a, ⟨le_rfl, hab⟩, rfl⟩
    · exact le_csSup hB ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  constructor
  · rw [hr, ha]
    have h₁ : |y - 1 - y| = 1 := by rw [show y - 1 - y = -1 by ring]; norm_num
    rw [h₁, abs_of_nonneg (sub_nonneg.mpr hb), max_eq_left hby]
  · unfold minimaxRadius
    have lower (z : ℝ) : (b - a) / 2 ≤ localError scalarIdentity (Icc a b) z := by
      rw [hr]
      linarith [neg_abs_le (a - z), le_abs_self (b - z), le_max_left |a - z| |b - z|,
        le_max_right |a - z| |b - z|]
    refine le_antisymm ((ciInf_le ⟨(b - a) / 2, fun w hw => ?_⟩ ((a + b) / 2)).trans_eq ?_)
      (le_ciInf lower)
    · obtain ⟨z, rfl⟩ := hw
      exact lower z
    · rw [hr, abs_of_nonpos (by linarith : a - (a + b) / 2 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ b - (a + b) / 2)]
      have h : -(a - (a + b) / 2) = (b - a) / 2 := by ring
      have h' : b - (a + b) / 2 = (b - a) / 2 := by ring
      rw [h, h', max_self]

/-- Every gap parameter in `(0,1)` realizes error one and minimax radius `(1+g)/2`. -/
theorem sharp_examples {g : ℝ} (hg : 0 < g) (hg₁ : g < 1) :
    ∃ A y : ℝ, 1 < A ∧ y ^ 2 = A ^ 2 - 1 ∧
      localError scalarIdentity (Fiber (scalarModel A) scalarIdentity y 1 1) y = 1 ∧
      minimaxRadius scalarIdentity (Fiber (scalarModel A) scalarIdentity y 1 1) = (1 + g) / 2 := by
  let A := (1 + g ^ 2) / (2 * g)
  let y := (1 - g ^ 2) / (2 * g)
  have hden : 0 < 2 * g := by positivity
  have hA : 1 < A := by
    apply (lt_div_iff₀ hden).2
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hg₁.ne)
    nlinarith
  have hy : 0 ≤ y := by
    exact div_nonneg (by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁.le)]) hden.le
  have hgap : A - y = g := by dsimp [A, y]; field_simp; ring
  have he : y ^ 2 = A ^ 2 - 1 := by dsimp [A, y]; field_simp; ring
  refine ⟨A, y, hA, he, ?_⟩
  rw [scalar_fiber hA hy (hgap ▸ hg₁)]
  have hs := interval_error_and_radius (a := y - 1) (b := A) (y := y) rfl
    (by linarith) (by linarith)
  exact ⟨hs.1, hs.2.trans (by linarith)⟩

/-- No number below two bounds the error-to-radius ratio throughout the family. -/
theorem no_smaller_factor {C : ℝ} (hC : C < 2) :
    ∃ A y : ℝ, 1 < A ∧ y ^ 2 = A ^ 2 - 1 ∧
      C * minimaxRadius scalarIdentity (Fiber (scalarModel A) scalarIdentity y 1 1) <
        localError scalarIdentity (Fiber (scalarModel A) scalarIdentity y 1 1) y := by
  let g := min (1 / 2) ((2 - C) / 4)
  have hg : 0 < g := lt_min (by norm_num) (by linarith)
  have hg₁ : g < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨A, y, hA, hy, herr, hrad⟩ := sharp_examples hg hg₁
  refine ⟨A, y, hA, hy, ?_⟩
  rw [herr, hrad]
  have hgl : g ≤ (2 - C) / 4 := min_le_right _ _
  nlinarith [mul_pos hg (sub_pos.mpr hC)]

end SharpSDPRegularizer
