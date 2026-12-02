import PositiveRealizationOrder.Basic

/-! # The order-three characteristic recurrence and its sharp boundary -/

open Matrix Polynomial
open scoped BigOperators

namespace PositiveRealizationOrder

noncomputable def phase (r : ℝ) (j : ℕ) : ℂ :=
  (Complex.I * (r : ℂ)) ^ j

noncomputable def signal (r w u v : ℝ) (j : ℕ) : ℝ :=
  w + u * (phase r j).re + v * (phase r j).im

private theorem phase_two (r : ℝ) (j : ℕ) :
    phase r (j + 2) = (-(r : ℂ)^2) * phase r j := by
  unfold phase
  rw [pow_add]
  rw [mul_pow (Complex.I) (r : ℂ) 2, Complex.I_sq]
  ring

theorem signal_initial (r w u v : ℝ) :
    signal r w u v 0 = w + u ∧ signal r w u v 1 = w + v * r ∧
    signal r w u v 2 = w - u * r ^ 2 ∧ signal r w u v 3 = w - v * r ^ 3 ∧
    signal r w u v 4 = w + u * r ^ 4 := by
  unfold signal
  rw [show 2 = 0 + 2 by rfl, phase_two r 0, show 3 = 1 + 2 by rfl, phase_two r 1,
    show 4 = 2 + 2 by rfl, phase_two r 2, phase_two r 0]
  norm_num [phase, pow_succ, Complex.mul_re, Complex.mul_im]
  exact ⟨by ring, by ring, Or.inl (by ring)⟩

theorem signal_rec3 (r w u v : ℝ) : Rec3 r (signal r w u v) := by
  intro j
  have h3 : phase r (j + 3) = (-(r : ℂ)^2) * phase r (j + 1) := phase_two r (j + 1)
  have h2 := phase_two r j
  unfold signal
  rw [h3, h2]
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem hankel_signal_det (r w u v : ℝ) :
    (hankel (signal r w u v) 3 3).det = -w * (u ^ 2 + v ^ 2) * r ^ 2 * (1 + r ^ 2)^2 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := signal_initial r w u v
  rw [Matrix.det_fin_three]
  simp [hankel, h0, h1, h2, h3, h4]
  ring

theorem hankel_signal_nonsingular {r w u v : ℝ} (hr : 0 < r) (hw : 0 < w)
    (huv : 0 < u ^ 2 + v ^ 2) : (hankel (signal r w u v) 3 3).det ≠ 0 := by
  rw [hankel_signal_det]
  have hp : 0 < w * (u ^ 2 + v ^ 2) * r ^ 2 * (1 + r ^ 2)^2 := by positivity
  linarith

def minorSum (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
    (A 0 1 * A 1 0 + A 0 2 * A 2 0 + A 1 2 * A 2 1)

theorem charpoly_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly = X^3 - C A.trace * X^2 + C (minorSum A) * X - C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.trace, Fin.sum_univ_three,
    minorSum, map_add, map_sub, map_mul]
  ring

theorem minorSum_trace (A : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * minorSum A = A.trace ^ 2 - (A ^ 2).trace := by
  simp [minorSum, Matrix.trace, Fin.sum_univ_three, pow_two, Matrix.mul_apply]
  ring

theorem matrix_ch3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ^ 3 = A.trace • A ^ 2 - minorSum A • A + A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h := Matrix.aeval_self_charpoly A
  rw [charpoly_three] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at h
  calc
    A ^ 3 = (A ^ 3 - A.trace • A ^ 2 + minorSum A • A - A.det • 1) +
        (A.trace • A ^ 2 - minorSum A • A + A.det • 1) := by abel
    _ = _ := by rw [h, zero_add]

theorem moment_ch3 (A : Matrix (Fin 3) (Fin 3) ℝ) (b c : Fin 3 → ℝ) :
    ∀ j, moment A b c (j + 3) = A.trace * moment A b c (j + 2) -
      minorSum A * moment A b c (j + 1) + A.det * moment A b c j := by
  intro j
  simp only [moment, pow_add]
  rw [matrix_ch3, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_smul]
  simp only [smul_eq_mul, pow_succ, pow_zero, one_mul]

theorem rec3_coefficients {h : ℕ → ℝ} {r : ℝ} (hh : Rec3 r h)
    (hd : (hankel h 3 3).det ≠ 0) {a b c : ℝ}
    (hc : ∀ j, h (j + 3) = a * h (j + 2) - b * h (j + 1) + c * h j) :
    a = 1 ∧ b = r ^ 2 ∧ c = r ^ 2 := by
  let x : Fin 3 → ℝ := ![c - r ^ 2, r ^ 2 - b, a - 1]
  have hx : hankel h 3 3 *ᵥ x = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hankel, x]
    linear_combination hh i.val - hc i.val
  have hunit : IsUnit (hankel h 3 3) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (show hankel h 3 3 *ᵥ x = hankel h 3 3 *ᵥ 0 by simpa using hx)
  have h0 := congrFun hi (0 : Fin 3)
  have h1 := congrFun hi (1 : Fin 3)
  have h2 := congrFun hi (2 : Fin 3)
  simp [x] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem forced_spectral_data {h : ℕ → ℝ} {r : ℝ} (hh : Rec3 r h)
    (hd : (hankel h 3 3).det ≠ 0) {A : Matrix (Fin 3) (Fin 3) ℝ} {b c : Fin 3 → ℝ}
    (hm : Realizes h A b c) :
    A.trace = 1 ∧ (A ^ 2).trace = 1 - 2 * r ^ 2 ∧ A.det = r ^ 2 := by
  have hc (j : ℕ) : h (j + 3) = A.trace * h (j + 2) -
      minorSum A * h (j + 1) + A.det * h j := by
    rw [← hm (j + 3), ← hm (j + 2), ← hm (j + 1), ← hm j]
    exact moment_ch3 A b c j
  obtain ⟨ht, hs, hdet⟩ := rec3_coefficients hh hd hc
  have hi := minorSum_trace A
  rw [ht, hs] at hi
  exact ⟨ht, by linarith, hdet⟩

private theorem trace_square_ge_diag (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : EntryNonneg A) :
    A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2 ≤ (A ^ 2).trace := by
  simp [Matrix.trace, Fin.sum_univ_three, pow_two, Matrix.mul_apply]
  linarith only [mul_nonneg (hA 0 1) (hA 1 0), mul_nonneg (hA 0 2) (hA 2 0),
    mul_nonneg (hA 1 0) (hA 0 1), mul_nonneg (hA 1 2) (hA 2 1),
    mul_nonneg (hA 2 0) (hA 0 2), mul_nonneg (hA 2 1) (hA 1 2)]

theorem three_state_trace_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : EntryNonneg A) :
    A.trace^2 ≤ 3 * (A ^ 2).trace := by
  have h := trace_square_ge_diag A hA
  simp [Matrix.trace, Fin.sum_univ_three] at h ⊢
  nlinarith only [h, sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 0 - A 2 2),
    sq_nonneg (A 1 1 - A 2 2)]

theorem radius_sq_le_third {h : ℕ → ℝ} {r : ℝ} (hh : Rec3 r h)
    (hd : (hankel h 3 3).det ≠ 0) (hp : HasPositiveOrder h 3) : r ^ 2 ≤ 1 / 3 := by
  obtain ⟨A, b, c, hA, _, _, hm⟩ := hp
  obtain ⟨ht, hs, _⟩ := forced_spectral_data hh hd hm
  have h := three_state_trace_bound A hA
  rw [ht, hs] at h
  linarith

theorem boundary_diagonal {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : EntryNonneg A)
    (ht : A.trace = 1) (hs : (A ^ 2).trace = 1 / 3) : ∀ i, A i i = 1 / 3 := by
  have h := trace_square_ge_diag A hA
  rw [hs] at h
  have hsum : (A 0 0 - 1 / 3)^2 + (A 1 1 - 1 / 3)^2 + (A 2 2 - 1 / 3)^2 ≤ 0 := by
    simp [Matrix.trace, Fin.sum_univ_three] at ht
    nlinarith only [h, ht]
  have h0 : (A 0 0 - 1 / 3)^2 = 0 := by
    nlinarith [sq_nonneg (A 1 1 - 1 / 3), sq_nonneg (A 2 2 - 1 / 3)]
  have h1 : (A 1 1 - 1 / 3)^2 = 0 := by
    nlinarith [sq_nonneg (A 0 0 - 1 / 3), sq_nonneg (A 2 2 - 1 / 3)]
  have h2 : (A 2 2 - 1 / 3)^2 = 0 := by
    nlinarith [sq_nonneg (A 0 0 - 1 / 3), sq_nonneg (A 1 1 - 1 / 3)]
  intro i
  fin_cases i
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

end PositiveRealizationOrder
