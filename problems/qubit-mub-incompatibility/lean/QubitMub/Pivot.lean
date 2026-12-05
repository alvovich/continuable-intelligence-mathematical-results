import QubitMub.Frames

/-!
# One large overlap in dimension three

The pivot is the cell `(2, 2)` (indices start from zero). The four vectors `h_ij`, `i, j ≠ 2`, lie
in the planes of the cells `(2, j)` and `(i, 2)`; the rank-one operators are added in the cells
`(2, 2)` and `(i, j)` and subtracted in the cells `(2, j)` and `(i, 2)`.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

/-- The cofactors of a unitary matrix have the moduli of its entries. -/
theorem normSq_adjugate {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (i j : Fin 3) :
    normSq (U.adjugate i j) = normSq (U j i) := by
  have h1 : U.adjugate = U.det • Uᴴ := by
    calc U.adjugate = U.adjugate * (U * Uᴴ) := by rw [hU, mul_one]
      _ = U.det • Uᴴ := by rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  have h2 : normSq U.det = 1 := by
    have h := congrArg det hU
    rw [det_mul, det_conjTranspose, det_one, star_def, mul_conj] at h
    exact_mod_cast h
  rw [h1, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, normSq_mul, h2, one_mul, star_def,
    normSq_conj]

/-- A rank-one matrix with a weight. -/
noncomputable def ray (w : ℝ) (h : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (w : ℂ) • vecMulVec h (star h)

theorem isHermitian_ray (w : ℝ) (h : Fin 3 → ℂ) : (ray w h).IsHermitian := by
  rw [IsHermitian, ray, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_def,
    conj_ofReal]

theorem form_ray (w : ℝ) (h x : Fin 3 → ℂ) :
    (star x ⬝ᵥ (ray w h *ᵥ x)).re = w * normSq (star h ⬝ᵥ x) := by
  have e : vecMulVec h (star h) *ᵥ x = (star h ⬝ᵥ x) • h := by
    ext k
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ray, smul_mulVec, e, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show star x ⬝ᵥ h = conj (star h ⬝ᵥ x) by
      rw [starRingEnd_apply, ← star_dotProduct_star, star_star, dotProduct_comm],
    mul_conj, re_ofReal_mul, ofReal_re]

/-- The vector `m a_2 + s b_j` in the plane of a cell. -/
noncomputable def planeVec (a b : Bases 3) (m s : ℂ) (j : Fin 3) : Fin 3 → ℂ :=
  m • (a 2).ofLp + s • (b j).ofLp

theorem planeVec_dot (a b : Bases 3) (m s : ℂ) (j : Fin 3) (x : Fin 3 → ℂ) :
    star (planeVec a b m s j) ⬝ᵥ x = conj m * coord a x 2 + conj s * coord b x j := by
  rw [planeVec, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
  rfl

/-- The correction with four rays. -/
noncomputable def corr (H₀₀ H₀₁ H₁₀ H₁₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![![H₀₀, H₀₁, -(H₀₀ + H₀₁)], ![H₁₀, H₁₁, -(H₁₀ + H₁₁)],
    ![-(H₀₀ + H₁₀), -(H₀₁ + H₁₁), H₀₀ + H₀₁ + (H₁₀ + H₁₁)]]

set_option maxHeartbeats 800000 in
-- nine cells with explicit complex identities in one context
/-- Two bases of `ℂ³` whose only overlap above `1 / √2` is the overlap of the last vectors. -/
theorem jointlyMeasurable_of_pivot (a b : Bases 3)
    (hz : 1 / 2 < normSq (overlap a b 2 2))
    (hsmall : ∀ i j, ¬(i = 2 ∧ j = 2) → normSq (overlap a b i j) ≤ 1 / 2) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  have hU := overlap_mul_conjTranspose a b
  have hU' : (overlap a b)ᴴ * overlap a b = 1 := mul_eq_one_comm.1 hU
  have hcof := normSq_adjugate hU
  have hβ := coord_change a b
  have hα : ∀ x i, coord a x i = ∑ j, overlap a b i j * coord b x j := fun x i => by
    rw [coord_change b a x i]
    simp_rw [overlap_conj]
  generalize hUe : overlap a b = U at *
  -- rows and columns
  have hrow : ∀ i, normSq (U i 0) + normSq (U i 1) + normSq (U i 2) = 1 := fun i => by
    have h := congrFun (congrFun hU i) i
    simp only [mul_apply, conjTranspose_apply, Fin.sum_univ_three, one_apply_eq, star_def,
      mul_conj] at h
    exact_mod_cast h
  have hcol : ∀ j, normSq (U 0 j) + normSq (U 1 j) + normSq (U 2 j) = 1 := fun j => by
    have h := congrFun (congrFun hU' j) j
    simp only [mul_apply, conjTranspose_apply, Fin.sum_univ_three, one_apply_eq, star_def,
      mul_comm (conj _), mul_conj] at h
    exact_mod_cast h
  have h20 : U 2 0 * conj (U 0 0) + U 2 1 * conj (U 0 1) + U 2 2 * conj (U 0 2) = 0 := by
    have h := congrFun (congrFun hU 2) 0
    simpa [mul_apply, Fin.sum_univ_three] using h
  have h21 : U 2 0 * conj (U 1 0) + U 2 1 * conj (U 1 1) + U 2 2 * conj (U 1 2) = 0 := by
    have h := congrFun (congrFun hU 2) 1
    simpa [mul_apply, Fin.sum_univ_three] using h
  have h22 : U 2 0 * conj (U 2 0) + U 2 1 * conj (U 2 1) + U 2 2 * conj (U 2 2) = 1 := by
    have h := congrFun (congrFun hU 2) 2
    simpa [mul_apply, Fin.sum_univ_three] using h
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  have s00 := hsmall 0 0 (by decide)
  have s01 := hsmall 0 1 (by decide)
  have s10 := hsmall 1 0 (by decide)
  have s11 := hsmall 1 1 (by decide)
  have s02 := hsmall 0 2 (by decide)
  have s12 := hsmall 1 2 (by decide)
  have s20 := hsmall 2 0 (by decide)
  have s21 := hsmall 2 1 (by decide)
  -- cofactors
  have m00 : normSq (U 1 0 * U 2 2 - U 1 2 * U 2 0) = normSq (U 0 1) := by
    rw [← hcof 1 0, adjugate_fin_three, ← normSq_neg]
    congr 1
    simp
    ring
  have m10 : normSq (U 0 0 * U 2 2 - U 0 2 * U 2 0) = normSq (U 1 1) := by
    rw [← hcof 1 1, adjugate_fin_three]
    rfl
  have m01 : normSq (U 1 1 * U 2 2 - U 1 2 * U 2 1) = normSq (U 0 0) := by
    rw [← hcof 0 0, adjugate_fin_three]
    rfl
  have m11 : normSq (U 0 1 * U 2 2 - U 0 2 * U 2 1) = normSq (U 1 0) := by
    rw [← hcof 0 1, adjugate_fin_three, ← normSq_neg]
    congr 1
    simp
    ring
  have n0 : normSq (U 1 2 * U 0 0 - U 1 0 * U 0 2) = normSq (U 2 1) := by
    rw [← hcof 1 2, adjugate_fin_three, ← normSq_neg]
    congr 1
    simp
    ring
  have n1 : normSq (U 1 2 * U 0 1 - U 1 1 * U 0 2) = normSq (U 2 0) := by
    rw [← hcof 0 2, adjugate_fin_three]
    congr 1
    simp
    ring
  have n0' : normSq (U 0 2 * U 1 0 - U 0 0 * U 1 2) = normSq (U 2 1) := by
    rw [← n0, ← normSq_neg]
    congr 1
    ring
  have n1' : normSq (U 0 2 * U 1 1 - U 0 1 * U 1 2) = normSq (U 2 0) := by
    rw [← n1, ← normSq_neg]
    congr 1
    ring
  obtain ⟨u, hu⟩ : ∃ u, normSq (U 2 2) = 1 - u := ⟨1 - normSq (U 2 2), by ring⟩
  have hq : normSq (U 0 2) + normSq (U 1 2) = u := by linarith
  have hr : normSq (U 2 0) + normSq (U 2 1) = u := by linarith
  have hu2 : u ≤ 1 / 2 := by linarith
  have p02 := normSq_nonneg (U 0 2)
  have p12 := normSq_nonneg (U 1 2)
  have p20 := normSq_nonneg (U 2 0)
  have p21 := normSq_nonneg (U 2 1)
  -- the phase condition
  have hyz : u ^ 2 ≤ 4 * (normSq (U 0 2) * normSq (U 1 2)) +
      4 * (normSq (U 2 0) * normSq (U 2 1)) := by
    have f00 := phase_bound (U 0 0 * U 2 2) (U 0 2 * U 2 0)
    have f01 := phase_bound (U 0 1 * U 2 2) (U 0 2 * U 2 1)
    have f10 := phase_bound (U 1 0 * U 2 2) (U 1 2 * U 2 0)
    have f11 := phase_bound (U 1 1 * U 2 2) (U 1 2 * U 2 1)
    rw [m10, normSq_mul, normSq_mul, hu] at f00
    rw [m11, normSq_mul, normSq_mul, hu] at f01
    rw [m00, normSq_mul, normSq_mul, hu] at f10
    rw [m01, normSq_mul, normSq_mul, hu] at f11
    rcases le_total (normSq (U 0 2)) (normSq (U 1 2)) with hx | hx <;>
      rcases le_total (normSq (U 2 0)) (normSq (U 2 1)) with hy | hy
    · exact corner p02 p20 hq hr hx hy (by linarith) s00 (by linarith) f00
    · have := corner p02 p21 hq (by linarith) hx hy (by linarith) s01 (by linarith) f01
      linarith
    · have := corner p12 p20 (by linarith) hr hx hy (by linarith) s10 (by linarith) f10
      linarith
    · have := corner p12 p21 (by linarith) (by linarith) hx hy (by linarith) s11 (by linarith) f11
      linarith
  -- the correction
  set w : Fin 3 → Fin 3 → ℝ := fun i j =>
    3 / 8 * (2 - u) * (1 - 2 * normSq (U i 2)) * (1 - 2 * normSq (U 2 j)) with hw
  have hw0 : ∀ i j, i ≠ 2 → j ≠ 2 → 0 ≤ w i j := fun i j hi hj =>
    mul_nonneg (mul_nonneg (by linarith) (by linarith [hsmall i 2 (by tauto)]))
      (by linarith [hsmall 2 j (by tauto)])
  set h₀₀ := planeVec a b (U 1 0 * U 2 2 - U 1 2 * U 2 0) (U 1 2) 0 with hh₀₀
  set h₀₁ := planeVec a b (U 1 1 * U 2 2 - U 1 2 * U 2 1) (U 1 2) 1 with hh₀₁
  set h₁₀ := planeVec a b (U 0 0 * U 2 2 - U 0 2 * U 2 0) (U 0 2) 0 with hh₁₀
  set h₁₁ := planeVec a b (U 0 1 * U 2 2 - U 0 2 * U 2 1) (U 0 2) 1 with hh₁₁
  -- the second expression of the four vectors
  have e00 : ∀ x, star h₀₀ ⬝ᵥ x = conj (U 1 0) * coord b x 2 +
      conj (U 1 2 * U 0 0 - U 1 0 * U 0 2) * coord a x 0 := fun x => by
    rw [hh₀₀, planeVec_dot, hβ, hβ, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [map_sub, map_mul]
    ring
  have e01 : ∀ x, star h₀₁ ⬝ᵥ x = conj (U 1 1) * coord b x 2 +
      conj (U 1 2 * U 0 1 - U 1 1 * U 0 2) * coord a x 0 := fun x => by
    rw [hh₀₁, planeVec_dot, hβ, hβ, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [map_sub, map_mul]
    ring
  have e10 : ∀ x, star h₁₀ ⬝ᵥ x = conj (U 0 0) * coord b x 2 +
      conj (U 0 2 * U 1 0 - U 0 0 * U 1 2) * coord a x 1 := fun x => by
    rw [hh₁₀, planeVec_dot, hβ, hβ, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [map_sub, map_mul]
    ring
  have e11 : ∀ x, star h₁₁ ⬝ᵥ x = conj (U 0 1) * coord b x 2 +
      conj (U 0 2 * U 1 1 - U 0 1 * U 1 2) * coord a x 1 := fun x => by
    rw [hh₁₁, planeVec_dot, hβ, hβ, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [map_sub, map_mul]
    ring
  set H₀₀ := ray (w 0 0) h₀₀ with hH₀₀
  set H₀₁ := ray (w 0 1) h₀₁ with hH₀₁
  set H₁₀ := ray (w 1 0) h₁₀ with hH₁₀
  set H₁₁ := ray (w 1 1) h₁₁ with hH₁₁
  have k00 : H₀₀.IsHermitian := isHermitian_ray _ _
  have k01 : H₀₁.IsHermitian := isHermitian_ray _ _
  have k10 : H₁₀.IsHermitian := isHermitian_ray _ _
  have k11 : H₁₁.IsHermitian := isHermitian_ray _ _
  have fadd : ∀ (M M' : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ),
      (star x ⬝ᵥ ((M + M') *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ x)).re + (star x ⬝ᵥ (M' *ᵥ x)).re :=
    fun M M' x => by rw [add_mulVec, dotProduct_add, add_re]
  have fneg : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ),
      (star x ⬝ᵥ (-M *ᵥ x)).re = -(star x ⬝ᵥ (M *ᵥ x)).re :=
    fun M x => by rw [neg_mulVec, dotProduct_neg, neg_re]
  have g00 : ∀ x, (star x ⬝ᵥ (H₀₀ *ᵥ x)).re = w 0 0 * normSq (star h₀₀ ⬝ᵥ x) := form_ray _ _
  have g01 : ∀ x, (star x ⬝ᵥ (H₀₁ *ᵥ x)).re = w 0 1 * normSq (star h₀₁ ⬝ᵥ x) := form_ray _ _
  have g10 : ∀ x, (star x ⬝ᵥ (H₁₀ *ᵥ x)).re = w 1 0 * normSq (star h₁₀ ⬝ᵥ x) := form_ray _ _
  have g11 : ∀ x, (star x ⬝ᵥ (H₁₁ *ᵥ x)).re = w 1 1 * normSq (star h₁₁ ⬝ᵥ x) := form_ray _ _
  have v00 : w 0 0 = 3 / 8 * (2 - u) * (1 - 2 * normSq (U 0 2)) *
      (1 - 2 * normSq (U 2 0)) := rfl
  have w00 := hw0 0 0 (by decide) (by decide)
  have v01 : w 0 1 = 3 / 8 * (2 - u) * (1 - 2 * normSq (U 0 2)) *
      (1 - 2 * normSq (U 2 1)) := rfl
  have w01 := hw0 0 1 (by decide) (by decide)
  have v10 : w 1 0 = 3 / 8 * (2 - u) * (1 - 2 * normSq (U 1 2)) *
      (1 - 2 * normSq (U 2 0)) := rfl
  have w10 := hw0 1 0 (by decide) (by decide)
  have v11 : w 1 1 = 3 / 8 * (2 - u) * (1 - 2 * normSq (U 1 2)) *
      (1 - 2 * normSq (U 2 1)) := rfl
  have w11 := hw0 1 1 (by decide) (by decide)
  refine jointlyMeasurable_of_correction (by norm_num) a b (corr H₀₀ H₀₁ H₁₀ H₁₁) ?_ ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j
    · exact k00
    · exact k01
    · exact (k00.add k01).neg
    · exact k10
    · exact k11
    · exact (k10.add k11).neg
    · exact (k00.add k10).neg
    · exact (k01.add k11).neg
    · exact (k00.add k01).add (k10.add k11)
  · intro i
    rw [Fin.sum_univ_three]
    fin_cases i
    · change H₀₀ + H₀₁ + -(H₀₀ + H₀₁) = 0
      abel
    · change H₁₀ + H₁₁ + -(H₁₀ + H₁₁) = 0
      abel
    · change -(H₀₀ + H₁₀) + -(H₀₁ + H₁₁) + (H₀₀ + H₀₁ + (H₁₀ + H₁₁)) = 0
      abel
  · intro j
    rw [Fin.sum_univ_three]
    fin_cases j
    · change H₀₀ + H₁₀ + -(H₀₀ + H₁₀) = 0
      abel
    · change H₀₁ + H₁₁ + -(H₀₁ + H₁₁) = 0
      abel
    · change -(H₀₀ + H₀₁) + -(H₁₀ + H₁₁) + (H₀₀ + H₀₁ + (H₁₀ + H₁₁)) = 0
      abel
  intro i j x
  rw [hUe]
  have c00 : 0 ≤ normSq (coord a x 0) + normSq (coord b x 0) +
      2 * √2 * (conj (coord a x 0) * U 0 0 * coord b x 0).re + (star x ⬝ᵥ (H₀₀ *ᵥ x)).re := by
    rw [g00]
    exact add_nonneg (small_cell s00 _ _) (mul_nonneg w00 (normSq_nonneg _))
  have c01 : 0 ≤ normSq (coord a x 0) + normSq (coord b x 1) +
      2 * √2 * (conj (coord a x 0) * U 0 1 * coord b x 1).re + (star x ⬝ᵥ (H₀₁ *ᵥ x)).re := by
    rw [g01]
    exact add_nonneg (small_cell s01 _ _) (mul_nonneg w01 (normSq_nonneg _))
  have c10 : 0 ≤ normSq (coord a x 1) + normSq (coord b x 0) +
      2 * √2 * (conj (coord a x 1) * U 1 0 * coord b x 0).re + (star x ⬝ᵥ (H₁₀ *ᵥ x)).re := by
    rw [g10]
    exact add_nonneg (small_cell s10 _ _) (mul_nonneg w10 (normSq_nonneg _))
  have c11 : 0 ≤ normSq (coord a x 1) + normSq (coord b x 1) +
      2 * √2 * (conj (coord a x 1) * U 1 1 * coord b x 1).re + (star x ⬝ᵥ (H₁₁ *ᵥ x)).re := by
    rw [g11]
    exact add_nonneg (small_cell s11 _ _) (mul_nonneg w11 (normSq_nonneg _))
  have c02 : 0 ≤ normSq (coord a x 0) + normSq (coord b x 2) +
      2 * √2 * (conj (coord a x 0) * U 0 2 * coord b x 2).re +
      (star x ⬝ᵥ (-(H₀₀ + H₀₁) *ᵥ x)).re := by
    have h := col_cell hu hq hr hu2 s10 s11 r0 r1 c0 c1 n0 n1 hyz (coord a x 0) (coord b x 2)
    rw [fneg, fadd, g00, g01, e00, e01]
    rw [v00, v01]
    linarith
  have c12 : 0 ≤ normSq (coord a x 1) + normSq (coord b x 2) +
      2 * √2 * (conj (coord a x 1) * U 1 2 * coord b x 2).re +
      (star x ⬝ᵥ (-(H₁₀ + H₁₁) *ᵥ x)).re := by
    have h := col_cell hu ((add_comm _ _).trans hq) hr hu2 s00 s01 r1 r0 (by linarith)
      (by linarith) n0' n1' (by linarith) (coord a x 1) (coord b x 2)
    rw [fneg, fadd, g10, g11, e10, e11]
    rw [v10, v11]
    linarith
  have c20 : 0 ≤ normSq (coord a x 2) + normSq (coord b x 0) +
      2 * √2 * (conj (coord a x 2) * U 2 0 * coord b x 0).re +
      (star x ⬝ᵥ (-(H₀₀ + H₁₀) *ᵥ x)).re := by
    have h := row_cell hu hq hr hu2 s01 s11 r0 r1 c1 m00 m10 hyz (coord a x 2) (coord b x 0)
    rw [fneg, fadd, g00, g10, hh₀₀, hh₁₀, planeVec_dot, planeVec_dot]
    rw [v00, v10]
    linarith
  have c21 : 0 ≤ normSq (coord a x 2) + normSq (coord b x 1) +
      2 * √2 * (conj (coord a x 2) * U 2 1 * coord b x 1).re +
      (star x ⬝ᵥ (-(H₀₁ + H₁₁) *ᵥ x)).re := by
    have h := row_cell hu hq ((add_comm _ _).trans hr) hu2 s00 s10 (by linarith) (by linarith)
      c0 m01 m11 (by linarith) (coord a x 2) (coord b x 1)
    rw [fneg, fadd, g01, g11, hh₀₁, hh₁₁, planeVec_dot, planeVec_dot]
    rw [v01, v11]
    linarith
  have c22 : 0 ≤ normSq (coord a x 2) + normSq (coord b x 2) +
      2 * √2 * (conj (coord a x 2) * U 2 2 * coord b x 2).re +
      (star x ⬝ᵥ ((H₀₀ + H₀₁ + (H₁₀ + H₁₁)) *ᵥ x)).re := by
    rw [fadd, fadd, fadd, g00, g01, g10, g11, v00, v01, v10, v11]
    have hα2 := hα x 2
    have hβ2 := hβ x 2
    rw [Fin.sum_univ_three] at hα2 hβ2
    refine pivot_cell (n₀ := U 1 2 * U 0 0 - U 1 0 * U 0 2)
      (n₁ := U 1 2 * U 0 1 - U 1 1 * U 0 2) hu hq hr hu2 n0 n1 ?_ ?_ ?_ ?_ ?_ hyz
    · intro x0 x1
      rw [hβ2, x0, x1, map_zero, zero_mul, zero_mul, zero_add, zero_add]
    · rw [e00, e10, hβ2]
      simp only [map_sub, map_mul]
      ring
    · rw [e01, e11, hβ2]
      simp only [map_sub, map_mul]
      ring
    · rw [hh₀₀, hh₀₁, planeVec_dot, planeVec_dot]
      simp only [map_sub, map_mul]
      linear_combination conj (U 2 2) * coord a x 2 * h21 - conj (U 1 2) * coord a x 2 * h22 -
        conj (U 1 2) * hα2
    · rw [hh₁₀, hh₁₁, planeVec_dot, planeVec_dot]
      simp only [map_sub, map_mul]
      linear_combination conj (U 2 2) * coord a x 2 * h20 - conj (U 0 2) * coord a x 2 * h22 -
        conj (U 0 2) * hα2
  fin_cases i <;> fin_cases j
  · exact c00
  · exact c01
  · exact c02
  · exact c10
  · exact c11
  · exact c12
  · exact c20
  · exact c21
  · exact c22

end QubitMub
