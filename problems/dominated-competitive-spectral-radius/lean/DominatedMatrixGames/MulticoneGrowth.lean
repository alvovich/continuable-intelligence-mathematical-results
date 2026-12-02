import DominatedMatrixGames.Thickening

namespace DominatedMatrixGames

open ContinuousLinearMap Set
open scoped Matrix.Norms.L2Operator

private theorem mul_abs_le_of_affine_ne_zero {a b t : ℝ}
    (h : ∀ s : ℝ, |s| ≤ t → a + s * b ≠ 0) : t * |b| ≤ |a| := by
  by_contra! hn
  have hb : b ≠ 0 := by
    intro hz
    simp [hz, not_lt.mpr (abs_nonneg a)] at hn
  have hb' : 0 < |b| := abs_pos.mpr hb
  have ha : |-a / b| ≤ t := by
    rw [abs_div, abs_neg]
    exact (div_le_iff₀ hb').mpr hn.le
  apply h _ ha
  field_simp
  ring

private theorem abs_affine_sum {a z : ℝ} (h : |z| ≤ |a|) :
    |a + z| + |a - z| = 2 * |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h ⊢
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    rw [abs_of_nonneg (by linarith : 0 ≤ a + z), abs_of_nonneg (by linarith : 0 ≤ a - z)]
    ring
  · rw [abs_of_nonpos ha] at h ⊢
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    rw [abs_of_nonpos (by linarith : a + z ≤ 0), abs_of_nonpos (by linarith : a - z ≤ 0)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A quantitative operator growth estimate from a ball about the input direction whose images
all make a uniform angle with the same hyperplane. -/
theorem norm_growth_of_transverse_ball (P : E →L[ℝ] E) (hP : Function.Injective P)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) {u : E} (hu : u ≠ 0)
    {δ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hη : 0 < η)
    (hball : ∀ x, ‖x - u‖ ≤ δ * ‖u‖ → η * ‖P x‖ ≤ |l (P x)|) :
    (δ * η / ‖l‖) * ‖P‖ * ‖u‖ ≤ ‖P u‖ := by
  let t := δ * ‖u‖
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ht : 0 < t := mul_pos hδ hu'
  have hl' : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hstep (w : E) (hw : ‖w‖ = 1) (s : ℝ) (hs : |s| ≤ t) :
      η * ‖P (u + s • w)‖ ≤ |l (P (u + s • w))| := by
    apply hball
    simpa [norm_smul, hw] using hs
  have hlinear (w : E) (s : ℝ) : l (P (u + s • w)) = l (P u) + s * l (P w) := by
    simp
  have happly (w : E) (hw : ‖w‖ = 1) : t * η * ‖P w‖ ≤ ‖l‖ * ‖P u‖ := by
    have hne (s : ℝ) (hs : |s| ≤ t) : l (P u) + s * l (P w) ≠ 0 := by
      rw [← hlinear]
      have hx : u + s • w ≠ 0 := by
        intro he
        have huEq : u = -(s • w) := eq_neg_of_add_eq_zero_left he
        have hnorm : ‖u‖ = |s| := by
          nth_rw 1 [huEq]
          simp [norm_smul, hw]
        have hlt : t < ‖u‖ := by
          dsimp [t]
          nlinarith [mul_lt_mul_of_pos_right hδ₁ hu']
        exact (hlt.not_ge (hnorm ▸ hs))
      have hPx : P (u + s • w) ≠ 0 := fun h ↦ hx (hP (h.trans (map_zero P).symm))
      have hpos := mul_pos hη (norm_pos_iff.mpr hPx)
      exact abs_pos.mp (hpos.trans_le (hstep w hw s hs))
    have hAbs := mul_abs_le_of_affine_ne_zero hne
    have hsum : |l (P (u + t • w))| + |l (P (u - t • w))| = 2 * |l (P u)| := by
      rw [sub_eq_add_neg, ← neg_smul, hlinear, hlinear, neg_mul, ← sub_eq_add_neg]
      apply abs_affine_sum
      simpa only [abs_mul, abs_of_nonneg ht.le] using hAbs
    have hplus := hstep w hw t (by rw [abs_of_nonneg ht.le])
    have hminus := hstep w hw (-t) (by rw [abs_neg, abs_of_nonneg ht.le])
    rw [neg_smul, ← sub_eq_add_neg] at hminus
    have hdiff : P (u + t • w) - P (u - t • w) = (2 * t) • P w := by
      simp only [map_add, map_sub, map_smul]
      module
    have htriangle := norm_sub_le (P (u + t • w)) (P (u - t • w))
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at htriangle
    have hpu : |l (P u)| ≤ ‖l‖ * ‖P u‖ := l.le_opNorm (P u)
    nlinarith only [hplus, hminus, hsum, hpu, mul_le_mul_of_nonneg_right htriangle hη.le]
  have hcoef : 0 < t * η := mul_pos ht hη
  have hnormP : ‖P‖ ≤ ‖l‖ * ‖P u‖ / (t * η) := by
    apply opNorm_le_of_unit_norm (by positivity)
    intro w hw
    apply (le_div_iff₀ hcoef).mpr
    linarith only [happly w hw]
  have h := (le_div_iff₀ hcoef).mp hnormP
  calc
    (δ * η / ‖l‖) * ‖P‖ * ‖u‖ = (‖P‖ * (t * η)) / ‖l‖ := by
      dsimp [t]
      ring
    _ ≤ ‖P u‖ := by
      apply (div_le_iff₀ hl').mpr
      linarith only [h]

end DominatedMatrixGames
