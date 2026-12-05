import HarmonicCubicFour.Average

set_option autoImplicit false

/-!
# A cell of the certificate
-/

namespace HarmonicCubicFour

variable {w : ℝ} {c : ℕ → ℂ}

/-- The cell `h`. -/
theorem cell_h (h : Model w c) {r : ℝ} (hc : c 6 = r) (hwa : 0 ≤ w - (3 / 4))
    (hwb : 0 ≤ 1 - w) (hra : 0 ≤ r - 0) :
    vform w c + 1 / 10 * ((1 - w) ^ 2 + r ^ 2 + Complex.normSq (c 2) + Complex.normSq (c 3) +
      Complex.normSq (c 4) + Complex.normSq (c 5)) ≤ 9 := by
  have R1 := h.rowT 1 1 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 := h.rowT 1 1 1 (5 / 13) (12 / 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R3 := h.rowS 0 1 (by norm_num)
  have R4 := h.rowT 1 1 1 (24 / 25) (7 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R5 := h.rowT 1 1 1 (-5 / 13) (12 / 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R6 := h.rowT (19 / 20) (11 / 10) (126 / 125) (8 / 17) (15 / 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R7 := h.rowT 1 1 1 (12 / 13) (5 / 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R8 := h.rowT 1 1 1 (-8 / 17) (15 / 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R9 := h.rowT (19 / 20) (11 / 10) (126 / 125) (5 / 13) (12 / 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R10 := h.rowT 1 1 1 (4 / 5) (3 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R11 := h.rowT 1 1 1 (8 / 17) (-15 / 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R12 := h.rowT 1 1 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p1 := mul_nonneg hwa (mean_six R1 hc)
  have p2 := mul_nonneg hwa (mean_six R2 hc)
  have p3 := mul_nonneg hra (mean_six R3 hc)
  have p4 := avg_six R4 R2 hc
  have p5 := avg_six R4 R5 hc
  have p6 := avg_six R4 R6 hc
  have p7 := avg_six R7 R8 hc
  have p8 := avg_six R7 R9 hc
  have p9 := avg_six R10 R11 hc
  have p10 := avg_six R12 R3 hc
  rw [vec_six] at p1
  rw [vec_six] at p2
  rw [vec_six] at p3
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p4
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p5
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p6
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p7
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p8
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p9
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p10
  rw [vform, hc, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply]
  linarith [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, mul_nonneg hwb hwa, mul_nonneg hwb hwb,
    mul_nonneg hwb hra, mul_nonneg hra hwa, mul_nonneg hra hra,
    sq_nonneg ((c 2).re + (-7) * (c 4).re), sq_nonneg (c 2).re, sq_nonneg (c 4).re,
    sq_nonneg (c 3).re, sq_nonneg (c 5).re, sq_nonneg ((c 2).im + 7 * (c 4).im),
    sq_nonneg (c 2).im, sq_nonneg (c 4).im, sq_nonneg (c 3).im, sq_nonneg (c 5).im]

end HarmonicCubicFour
