import HarmonicCubicFour.Average

set_option autoImplicit false

/-!
# A cell of the certificate
-/

namespace HarmonicCubicFour

variable {w : ℝ} {c : ℕ → ℂ}

/-- The cell `a`. -/
theorem cell_a (h : Model w c) {r : ℝ} (hc : c 5 = r) (hwa : 0 ≤ w - (1 / 2))
    (hwb : 0 ≤ 13 / 20 - w) (hra : 0 ≤ r - (27 / 200)) :
    vform w c + 1 / 25 ≤ 9 := by
  have R1 := h.rowT (19 / 20) (-11 / 10) (126 / 125) (3 / 5) (4 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 := h.rowT (11 / 10) (31 / 40) (1011 / 1000) (5 / 13) (12 / 13) (by norm_num) (by
    norm_num)
    (by norm_num) (by norm_num)
  have R3 := h.rowT (18 / 25) (7 / 5) (999 / 1000) 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R4 := h.rowT (18 / 25) (-7 / 5) (999 / 1000) (7 / 25) (24 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R5 := h.rowT 1 1 1 (3 / 5) (4 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R6 := h.rowT 1 1 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R7 := h.rowT 1 1 1 (-15 / 17) (8 / 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R8 := h.rowT 1 1 1 (-15 / 17) (-8 / 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R9 := h.rowT (19 / 20) (11 / 10) (126 / 125) 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R10 := h.rowT (19 / 20) (11 / 10) (126 / 125) (-4 / 5) (3 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R11 := h.rowT (19 / 20) (11 / 10) (126 / 125) (7 / 25) (24 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R12 := h.rowT (19 / 20) (11 / 10) (126 / 125) (7 / 25) (-24 / 25) (by norm_num) (by
    norm_num)
    (by norm_num) (by norm_num)
  have R13 := h.rowS 1 0 (by norm_num)
  have R14 := h.rowR (-1) 0 (by norm_num) (w / 3) (-1) (Or.inl ⟨rfl, rfl⟩)
  have R15 := h.rowS (3 / 5) (4 / 5) (by norm_num)
  have R16 := h.rowSt (5 / 13) (12 / 13) (by norm_num)
  have p1 := mul_nonneg hwa hwb
  have p2 := mul_nonneg hwb (mean_five R1 hc)
  have p3 := mul_nonneg hra (mean_five R2 hc)
  have p4 := mul_nonneg hra (mean_five R3 hc)
  have p5 := mul_nonneg hra (mean_five R4 hc)
  have p6 := avg_five R5 R6 hc
  have p7 := avg_five R7 R8 hc
  have p8 := avg_five R9 R10 hc
  have p9 := avg_five R11 R12 hc
  have p10 := avg_five R13 R14 hc
  have p11 := avg_five R15 R16 hc
  rw [vec_five] at p2
  rw [vec_five] at p3
  rw [vec_five] at p4
  rw [vec_five] at p5
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p6
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p7
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p8
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p9
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p10
  simp only [vec_two, vec_three, vec_four, vec_five, vec_six] at p11
  rw [vform, hc, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply]
  linarith [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, mul_nonneg hwa hwa, mul_nonneg hwa hra,
    mul_nonneg hra hra, sq_nonneg ((c 2).re + (-1) * (c 3).re), sq_nonneg (c 2).re,
    sq_nonneg (c 3).re, sq_nonneg ((c 4).re + (-5) * (c 6).re), sq_nonneg (c 4).re,
    sq_nonneg (c 6).re, sq_nonneg ((c 2).im + 1 * (c 3).im), sq_nonneg (c 2).im,
    sq_nonneg (c 3).im, sq_nonneg ((c 4).im + 5 * (c 6).im), sq_nonneg (c 4).im,
    sq_nonneg (c 6).im]

end HarmonicCubicFour
