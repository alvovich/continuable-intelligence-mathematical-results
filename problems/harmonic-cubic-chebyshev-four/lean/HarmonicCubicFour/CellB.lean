import HarmonicCubicFour.Average

set_option autoImplicit false

/-!
# A cell of the certificate
-/

namespace HarmonicCubicFour

variable {w : ℝ} {c : ℕ → ℂ}

/-- The cell `b`. -/
theorem cell_b (h : Model w c) {r : ℝ} (hc : c 4 = r) (hwa : 0 ≤ w - (1 / 2))
    (hwb : 0 ≤ 3 / 5 - w) (hra : 0 ≤ r - 0) (hθ : ‖c 5‖ ≤ 27 / 200) :
    vform w c + 1 / 25 ≤ 9 := by
  have R1 := h.rowS (4 / 5) (3 / 5) (by norm_num)
  have R2 := h.rowR (12 / 13) (5 / 13) (by norm_num) (5 / 3 * w) 1 (Or.inr ⟨rfl, rfl⟩)
  have R3 := h.rowT 1 1 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R4 := h.rowT 1 1 1 (-1) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R5 := h.rowT (11 / 10) (31 / 40) (1011 / 1000) (8 / 17) (15 / 17) (by norm_num) (by
    norm_num)
    (by norm_num) (by norm_num)
  have R6 := h.rowT 1 1 1 (24 / 25) (7 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R7 := h.rowT 1 1 1 (-24 / 25) (-7 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R8 := h.rowT 1 1 1 (4 / 5) (-3 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R9 := h.rowS 1 0 (by norm_num)
  have R10 := h.rowS 0 1 (by norm_num)
  have R11 := h.rowS (12 / 13) (5 / 13) (by norm_num)
  have R12 := h.rowS (-5 / 13) (12 / 13) (by norm_num)
  have R13 := h.rowSt 1 0 (by norm_num)
  have R14 := h.rowSt 0 1 (by norm_num)
  have R15 := h.rowSt (12 / 13) (5 / 13) (by norm_num)
  have R16 := h.rowSt (-5 / 13) (12 / 13) (by norm_num)
  have R17 := h.rowSt (15 / 17) (8 / 17) (by norm_num)
  have R18 := h.rowSt (8 / 17) (15 / 17) (by norm_num)
  have R19 := rowC hθ 1 0 (by norm_num)
  have R20 := rowC hθ (-1) 0 (by norm_num)
  have p1 := mul_nonneg hwa hwb
  have p2 := mul_nonneg hwb (mean_four R1 hc)
  have p3 := mul_nonneg hwb (mean_four R2 hc)
  have p4 := mul_nonneg hra (mean_four R3 hc)
  have p5 := avg_four R3 R4 hc
  have p6 := avg_four R3 R5 hc
  have p7 := avg_four R6 R7 hc
  have p8 := avg_four R6 R8 hc
  have p9 := avg_four R9 R10 hc
  have p10 := avg_four R11 R12 hc
  have p11 := avg_four R13 R14 hc
  have p12 := avg_four R15 R16 hc
  have p13 := avg_four R17 R18 hc
  have p14 := avg_four R19 R20 hc
  rw [vec_four] at p2
  rw [vec_four] at p3
  rw [vec_four] at p4
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p5
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p6
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p7
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p8
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p9
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p10
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p11
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p12
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p13
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p14
  rw [vform, hc, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply]
  linarith [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, mul_nonneg hwa hwa,
    mul_nonneg hwa hra, mul_nonneg hra hra, sq_nonneg ((c 2).re + (-1 / 3) * (c 6).re),
    sq_nonneg (c 2).re, sq_nonneg (c 6).re, sq_nonneg ((c 3).re + 98 * (c 5).re),
    sq_nonneg (c 3).re, sq_nonneg (c 5).re, sq_nonneg ((c 2).im + 1 * (c 6).im),
    sq_nonneg (c 2).im, sq_nonneg (c 6).im, sq_nonneg ((c 3).im + (-98) * (c 5).im),
    sq_nonneg (c 3).im, sq_nonneg (c 5).im]

end HarmonicCubicFour
