import DominatedMatrixGames.SingularBridge
import Mathlib.Analysis.Normed.Module.Normalize

namespace DominatedMatrixGames

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sign_alignment_of_near_line {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c : ℝ) : ∃ s : ℝ, |s| = 1 ∧ ‖v - s • u‖ ≤ 2 * ‖v - c • u‖ := by
  let s : ℝ := if 0 ≤ c then 1 else -1
  have hs : |s| = 1 := by by_cases hc : 0 ≤ c <;> simp [s, hc]
  have hsc : |c - s| = abs (1 - |c|) := by
    by_cases hc : 0 ≤ c
    · simp only [s, if_pos hc, abs_of_nonneg hc]
      exact abs_sub_comm _ _
    · simp only [s, if_neg hc, abs_of_neg (lt_of_not_ge hc), sub_neg_eq_add]
      rw [add_comm c 1]
  have hnorm := abs_norm_sub_norm_le v (c • u)
  rw [hv, norm_smul, Real.norm_eq_abs, hu, mul_one, ← hsc] at hnorm
  refine ⟨s, hs, ?_⟩
  have heq : v - s • u = (v - c • u) + (c - s) • u := by
    rw [sub_smul]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  linarith only [hnorm]

/-- Appending a right factor changes the dominant output direction by at most twice the
relative rank-one error, multiplied by the normalized size of the appended factor. -/
theorem append_singularDirection_alignment {A B : E →L[ℝ] E}
    (hA : A ≠ 0) (hAB : A * B ≠ 0) {e f e' f' : E}
    (hf : ‖f‖ = 1) (he' : ‖e'‖ = 1) (hf' : ‖f'‖ = 1)
    (htop : (A * B) e' = ‖A * B‖ • f') {ε : ℝ}
    (herr : ‖‖A‖⁻¹ • A - rankOne ℝ f e‖ ≤ ε) :
    ∃ s : ℝ, |s| = 1 ∧ ‖f' - s • f‖ ≤ 2 * (‖A‖ / ‖A * B‖) * ε * ‖B‖ := by
  let r := ‖A‖ / ‖A * B‖
  let c := r * ⟪e, B e'⟫_ℝ
  have hAn := norm_pos_iff.mpr hA
  have hABn := norm_pos_iff.mpr hAB
  have hr : 0 ≤ r := (div_pos hAn hABn).le
  have hCoeff : r * ‖A‖⁻¹ = ‖A * B‖⁻¹ := by
    dsimp [r]
    field_simp
  have htop' : ‖A * B‖⁻¹ • A (B e') = f' := by
    change ‖A * B‖⁻¹ • (A * B) e' = f'
    rw [htop, smul_smul, inv_mul_cancel₀ hABn.ne', one_smul]
  have hE : f' - c • f = r • ((‖A‖⁻¹ • A - rankOne ℝ f e) (B e')) := by
    rw [sub_apply, smul_apply, rankOne_apply, smul_sub, smul_smul,
      smul_smul, hCoeff, htop']
  obtain ⟨s, hs, hAlign⟩ := sign_alignment_of_near_line hf hf' c
  refine ⟨s, hs, hAlign.trans ?_⟩
  rw [hE, norm_smul, Real.norm_of_nonneg hr]
  have hE' := (‖A‖⁻¹ • A - rankOne ℝ f e : E →L[ℝ] E).le_opNorm (B e')
  have hBn := B.le_opNorm e'
  rw [he', mul_one] at hBn
  have hε : 0 ≤ ε := (norm_nonneg _).trans herr
  have h := hE'.trans (mul_le_mul herr hBn (norm_nonneg _) hε)
  calc
    2 * (r * ‖(‖A‖⁻¹ • A - rankOne ℝ f e) (B e')‖) ≤ 2 * (r * (ε * ‖B‖)) := by
      gcongr
    _ = 2 * r * ε * ‖B‖ := by ring

/-- Inserting a single left factor changes the normalized product norm by the expansion of its
dominant output direction, up to the existing rank-one error. -/
theorem norm_increment_of_rankOne_approx {A : E →L[ℝ] E} (hA : A ≠ 0)
    (C : E →L[ℝ] E) {e f : E} (he : ‖e‖ = 1) {ε : ℝ}
    (herr : ‖‖A‖⁻¹ • A - rankOne ℝ f e‖ ≤ ε) :
    |‖C * A‖ / ‖A‖ - ‖C f‖| ≤ ‖C‖ * ε := by
  have hAn := norm_pos_iff.mpr hA
  let T : E →L[ℝ] E := ‖A‖⁻¹ • A
  have hCT : ‖C * T‖ = ‖C * A‖ / ‖A‖ := by
    rw [show T = ‖A‖⁻¹ • A by rfl, mul_smul_comm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hAn.le), inv_mul_eq_div]
  have hCR : C * rankOne ℝ f e = rankOne ℝ (C f) e := by
    exact comp_rankOne f e C
  have hd := abs_norm_sub_norm_le (C * T) (C * rankOne ℝ f e)
  rw [hCT, hCR, norm_rankOne, he, mul_one, ← hCR, ← mul_sub] at hd
  exact hd.trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _)))

/-- The expansion of any next left factor changes by only the signed alignment error. -/
theorem norm_expansion_diff_of_signed_alignment (C : E →L[ℝ] E) {u v : E} {s η : ℝ}
    (hs : |s| = 1) (h : ‖v - s • u‖ ≤ η) :
    |‖C v‖ - ‖C u‖| ≤ ‖C‖ * η := by
  have hn : ‖C (s • u)‖ = ‖C u‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, hs, one_mul]
  have h₁ := abs_norm_sub_norm_le (C v) (C (s • u))
  rw [hn, ← map_sub] at h₁
  exact h₁.trans ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

/-- Normalizing two vectors changes their distance by at most twice their original distance,
relative to the norm of the first vector. -/
theorem norm_normalize_sub_normalize_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  let ny := NormedSpace.normalize y
  have hny : ‖ny‖ = 1 := NormedSpace.norm_normalize hy
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hEq : NormedSpace.normalize x - ny =
      ‖x‖⁻¹ • ((x - y) + (‖y‖ - ‖x‖) • ny) := by
    have hyn : ‖y‖ • ny = y := NormedSpace.norm_smul_normalize y
    calc
      _ = ‖x‖⁻¹ • x - ‖x‖⁻¹ • (‖x‖ • ny) := by
        rw [NormedSpace.normalize, smul_smul, inv_mul_cancel₀ hx'.ne', one_smul]
      _ = _ := by
        rw [← smul_sub, sub_smul, hyn]
        congr 1
        abel
  rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'.le)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hx'.le)).trans
  rw [norm_smul, Real.norm_eq_abs, hny, mul_one]
  have h := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h
  calc
    _ ≤ ‖x‖⁻¹ * (‖x - y‖ + ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (inv_nonneg.mpr hx'.le)
    _ = _ := by ring

/-- Any input that retains a fraction of the operator norm is mapped close to a signed
dominant output direction. -/
theorem normalized_image_near_output {A : E →L[ℝ] E} (hA : A ≠ 0)
    {e f x : E} (hf : ‖f‖ = 1) (hx : ‖x‖ = 1) {q ε : ℝ} (hq : 0 < q)
    (hg : q * ‖A‖ ≤ ‖A x‖) (herr : ‖‖A‖⁻¹ • A - rankOne ℝ f e‖ ≤ ε) :
    ∃ s : ℝ, |s| = 1 ∧ ‖NormedSpace.normalize (A x) - s • f‖ ≤ 2 * ε / q := by
  have ha := norm_pos_iff.mpr hA
  have hxpos := (mul_pos hq ha).trans_le hg
  have hux : ‖NormedSpace.normalize (A x)‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hxpos)
  let r := ‖A‖ / ‖A x‖
  have hr : 0 < r := div_pos ha hxpos
  have hrq : r ≤ q⁻¹ := by
    apply (div_le_iff₀ hxpos).mpr
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hq).mpr (by simpa only [mul_comm q] using hg)
  let c := r * ⟪e, x⟫_ℝ
  have hCoeff : r * ‖A‖⁻¹ = ‖A x‖⁻¹ := by dsimp [r]; field_simp
  have hEq : NormedSpace.normalize (A x) - c • f =
      r • ((‖A‖⁻¹ • A - rankOne ℝ f e) x) := by
    rw [sub_apply, smul_apply, rankOne_apply, smul_sub, smul_smul, smul_smul, hCoeff]
    rfl
  obtain ⟨s, hs, h⟩ := sign_alignment_of_near_line hf hux c
  refine ⟨s, hs, h.trans ?_⟩
  rw [hEq, norm_smul, Real.norm_of_nonneg hr.le]
  have hNorm := (‖A‖⁻¹ • A - rankOne ℝ f e : E →L[ℝ] E).le_opNorm x
  rw [hx, mul_one] at hNorm
  have hε : 0 ≤ ε := (norm_nonneg _).trans herr
  calc
    _ ≤ 2 * (q⁻¹ * ε) := by gcongr; exact hNorm.trans herr
    _ = _ := by ring

end DominatedMatrixGames
