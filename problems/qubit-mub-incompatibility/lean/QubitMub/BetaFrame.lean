import QubitMub.BetaCells
import QubitMub.Pivot
import QubitMub.OnePivot

/-!
# The bilinear family with two weights and the four rays of the third cell

The correction is `bilinear` with the weights `M₀`, `M₁` at the cells `(0, 0)`, `(1, 1)`, plus the
four rays of `QubitMub.Pivot` at the cell `(2, 2)` with the weights
`t (1 - 2 |u_i2|^2) (1 - 2 |u_2j|^2)`.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

set_option maxHeartbeats 800000 in
-- nine cells with explicit complex identities in one context
/-- The bilinear family with the weights `M₀`, `M₁`, `g` and the rays of the cell `(2, 2)`: the
conditions are inequalities between the nine moduli. -/
theorem jointlyMeasurable_of_rays (a b : Bases 3) {p : Fin 3 → Fin 3 → ℝ} {M₀ M₁ g t u : ℝ}
    (hp : ∀ i j, p i j = normSq (overlap a b i j)) (hg : g = √2 + (M₀ + M₁) / 2) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (ht : 0 ≤ t) (ht₀ : t ≤ 1 - M₀) (ht₁ : t ≤ 1 - M₁) (hpu : p 2 2 = 1 - u)
    (hu2 : u ≤ 1 / 2)
    (d₀ : 0 ≤ (1 - ‖overlap a b 0 0‖) * (1 - g * ‖overlap a b 0 0‖) + M₀ * ‖overlap a b 0 0‖)
    (d₁ : 0 ≤ (1 - ‖overlap a b 1 1‖) * (1 - g * ‖overlap a b 1 1‖) + M₁ * ‖overlap a b 1 1‖)
    (o₀ : g ^ 2 * p 0 1 ≤ (1 - M₀) * (1 - M₁)) (o₁ : g ^ 2 * p 1 0 ≤ (1 - M₀) * (1 - M₁))
    (l₀ : g ^ 2 * p 2 0 + t * (1 - 2 * p 2 0) *
      ((1 - 2 * p 0 2) * (p 0 1 + (1 - M₀) * p 1 2 -
        g * (p 1 0 * (1 - u) - p 0 1 - p 1 2 * p 2 0)) +
      (1 - 2 * p 1 2) * (p 1 1 + (1 - M₀) * p 0 2 - g * (p 0 0 * (1 - u) - p 1 1 - p 0 2 * p 2 0)))
      ≤ 1 - M₀)
    (l₁ : g ^ 2 * p 2 1 + t * (1 - 2 * p 2 1) *
      ((1 - 2 * p 0 2) * (p 0 0 + (1 - M₁) * p 1 2 -
        g * (p 1 1 * (1 - u) - p 0 0 - p 1 2 * p 2 1)) +
      (1 - 2 * p 1 2) * (p 1 0 + (1 - M₁) * p 0 2 - g * (p 0 1 * (1 - u) - p 1 0 - p 0 2 * p 2 1)))
      ≤ 1 - M₁)
    (k₀ : g ^ 2 * p 0 2 + t * (1 - 2 * p 0 2) *
      ((1 - 2 * p 2 0) * (p 1 0 + (1 - M₀) * p 2 1 -
        g * (p 0 1 * (1 - u) - p 1 0 - p 2 1 * p 0 2)) +
      (1 - 2 * p 2 1) * (p 1 1 + (1 - M₀) * p 2 0 - g * (p 0 0 * (1 - u) - p 1 1 - p 2 0 * p 0 2)))
      ≤ 1 - M₀)
    (k₁ : g ^ 2 * p 1 2 + t * (1 - 2 * p 1 2) *
      ((1 - 2 * p 2 0) * (p 0 0 + (1 - M₁) * p 2 1 -
        g * (p 1 1 * (1 - u) - p 0 0 - p 2 1 * p 1 2)) +
      (1 - 2 * p 2 1) * (p 0 1 + (1 - M₁) * p 2 0 - g * (p 1 0 * (1 - u) - p 0 1 - p 2 0 * p 1 2)))
      ≤ 1 - M₁)
    (c : 0 < u → g ^ 2 * (1 - u) ≤
      (1 + t * (1 - u) * ((1 - 2 * p 0 2) * (1 - 2 * p 1 2)) *
        ((1 - 2 * p 2 1) * p 2 0 + (1 - 2 * p 2 0) * p 2 1) /
        ((1 - 2 * p 1 2) * p 0 2 + (1 - 2 * p 0 2) * p 1 2)) *
      (1 + t * (1 - u) * ((1 - 2 * p 2 0) * (1 - 2 * p 2 1)) *
        ((1 - 2 * p 1 2) * p 0 2 + (1 - 2 * p 0 2) * p 1 2) /
        ((1 - 2 * p 2 1) * p 2 0 + (1 - 2 * p 2 0) * p 2 1))) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  obtain rfl : p = fun i j => normSq (overlap a b i j) := by
    ext i j
    exact hp i j
  clear hp
  beta_reduce at *
  have hbes := bessel a b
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
  have hu : normSq (U 2 2) = 1 - u := hpu
  have hq : normSq (U 0 2) + normSq (U 1 2) = u := by linarith
  have hr : normSq (U 2 0) + normSq (U 2 1) = u := by linarith
  have p00 := normSq_nonneg (U 0 0)
  have p01 := normSq_nonneg (U 0 1)
  have p10 := normSq_nonneg (U 1 0)
  have p11 := normSq_nonneg (U 1 1)
  have p02 := normSq_nonneg (U 0 2)
  have p12 := normSq_nonneg (U 1 2)
  have p20 := normSq_nonneg (U 2 0)
  have p21 := normSq_nonneg (U 2 1)
  have s02 : normSq (U 0 2) ≤ 1 / 2 := by linarith
  have s12 : normSq (U 1 2) ≤ 1 / 2 := by linarith
  have s20 : normSq (U 2 0) ≤ 1 / 2 := by linarith
  have s21 : normSq (U 2 1) ≤ 1 / 2 := by linarith
  have hg0 : 0 ≤ g := by
    rw [hg]
    positivity
  -- the correction
  set w : Fin 3 → Fin 3 → ℝ := fun i j =>
    t * (1 - 2 * normSq (U i 2)) * (1 - 2 * normSq (U 2 j)) with hw
  have hs2 : ∀ i, i ≠ 2 → normSq (U i 2) ≤ 1 / 2 := fun i hi => by
    fin_cases i
    · exact s02
    · exact s12
    · exact absurd rfl hi
  have h2s : ∀ j, j ≠ 2 → normSq (U 2 j) ≤ 1 / 2 := fun j hj => by
    fin_cases j
    · exact s20
    · exact s21
    · exact absurd rfl hj
  have hw0 : ∀ i j, i ≠ 2 → j ≠ 2 → 0 ≤ w i j := fun i j hi hj =>
    mul_nonneg (mul_nonneg ht (by linarith [hs2 i hi])) (by linarith [h2s j hj])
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
  have v00 : w 0 0 = t * (1 - 2 * normSq (U 0 2)) *
      (1 - 2 * normSq (U 2 0)) := rfl
  have w00 := hw0 0 0 (by decide) (by decide)
  have v01 : w 0 1 = t * (1 - 2 * normSq (U 0 2)) *
      (1 - 2 * normSq (U 2 1)) := rfl
  have w01 := hw0 0 1 (by decide) (by decide)
  have v10 : w 1 0 = t * (1 - 2 * normSq (U 1 2)) *
      (1 - 2 * normSq (U 2 0)) := rfl
  have w10 := hw0 1 0 (by decide) (by decide)
  have v11 : w 1 1 = t * (1 - 2 * normSq (U 1 2)) *
      (1 - 2 * normSq (U 2 1)) := rfl
  have w11 := hw0 1 1 (by decide) (by decide)
  obtain ⟨m, m0, m1, m2⟩ : ∃ m : Fin 3 → ℝ, m 0 = M₀ ∧ m 1 = M₁ ∧ m 2 = 0 :=
    ⟨![M₀, M₁, 0], rfl, rfl, rfl⟩
  set B := bilinear a b 1 m with hB
  have hMs : ∑ k, m k = M₀ + M₁ := by
    rw [Fin.sum_univ_three, m0, m1, m2, add_zero]
  have fB : ∀ i j x, (star x ⬝ᵥ (B i j *ᵥ x)).re =
      (M₀ + M₁) * (conj (coord a x i) * U i j * coord b x j).re -
      m j * normSq (coord a x i) - m i * normSq (coord b x j) +
      (if j = i then m i else 0) * (star x ⬝ᵥ x).re := fun i j x => by
    rw [hB, form_bilinear, hMs, hUe]
    rfl
  have hC : ∀ i j, (corr H₀₀ H₀₁ H₁₀ H₁₁ i j).IsHermitian := by
    intro i j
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
  have hCr : ∀ i, ∑ j, corr H₀₀ H₀₁ H₁₀ H₁₁ i j = 0 := by
    intro i
    rw [Fin.sum_univ_three]
    fin_cases i
    · change H₀₀ + H₀₁ + -(H₀₀ + H₀₁) = 0
      abel
    · change H₁₀ + H₁₁ + -(H₁₀ + H₁₁) = 0
      abel
    · change -(H₀₀ + H₁₀) + -(H₀₁ + H₁₁) + (H₀₀ + H₀₁ + (H₁₀ + H₁₁)) = 0
      abel
  have hCc : ∀ j, ∑ i, corr H₀₀ H₀₁ H₁₀ H₁₁ i j = 0 := by
    intro j
    rw [Fin.sum_univ_three]
    fin_cases j
    · change H₀₀ + H₁₀ + -(H₀₀ + H₁₀) = 0
      abel
    · change H₀₁ + H₁₁ + -(H₀₁ + H₁₁) = 0
      abel
    · change -(H₀₀ + H₀₁) + -(H₁₀ + H₁₁) + (H₀₀ + H₀₁ + (H₁₀ + H₁₁)) = 0
      abel
  refine jointlyMeasurable_of_correction (by norm_num) a b
    (fun i j => B i j + corr H₀₀ H₀₁ H₁₀ H₁₁ i j)
    (fun i j => (isHermitian_bilinear ..).add (hC i j))
    (fun i => ?_) (fun j => ?_) ?_
  · rw [Finset.sum_add_distrib, hB, sum_bilinear_right, hCr, add_zero]
  · rw [Finset.sum_add_distrib, hB, sum_bilinear_left, hCc, add_zero]
  intro i j x
  rw [hUe, fadd, fB]
  have hxx : 0 ≤ (star x ⬝ᵥ x).re := by
    rw [re_dotProduct_self]
    exact Finset.sum_nonneg fun k _ => normSq_nonneg _
  have hn1 : ∀ i j, ‖U i j‖ ≤ 1 := fun i j => hUe ▸ norm_overlap_le_one a b i j
  have hm1 : ∀ i j, normSq ((g : ℂ) * U i j) = g ^ 2 * normSq (U i j) := fun i j => by
    rw [normSq_mul, normSq_ofReal, ← pow_two]
  have hre : ∀ i j, (conj (coord a x i) * ((g : ℂ) * U i j) * coord b x j).re =
      g * (conj (coord a x i) * U i j * coord b x j).re := fun i j => by
    rw [← re_ofReal_mul]; congr 1; ring
  have c00 : 0 ≤ (1 - M₀) * normSq (coord a x 0) + (1 - M₀) * normSq (coord b x 0) +
      2 * g * (conj (coord a x 0) * U 0 0 * coord b x 0).re + M₀ * (star x ⬝ᵥ x).re +
      (star x ⬝ᵥ (H₀₀ *ᵥ x)).re := by
    rw [g00]
    refine add_nonneg (matched_cell (norm_nonneg _) (hn1 0 0) (normSq_eq_norm_sq _) hM₀
      (by linarith) hg0 d₀ ?_ hxx) (mul_nonneg w00 (normSq_nonneg _))
    rw [← normSq_eq_norm_sq]
    exact hbes x 0 0
  have c11 : 0 ≤ (1 - M₁) * normSq (coord a x 1) + (1 - M₁) * normSq (coord b x 1) +
      2 * g * (conj (coord a x 1) * U 1 1 * coord b x 1).re + M₁ * (star x ⬝ᵥ x).re +
      (star x ⬝ᵥ (H₁₁ *ᵥ x)).re := by
    rw [g11]
    refine add_nonneg (matched_cell (norm_nonneg _) (hn1 1 1) (normSq_eq_norm_sq _) hM₁
      (by linarith) hg0 d₁ ?_ hxx) (mul_nonneg w11 (normSq_nonneg _))
    rw [← normSq_eq_norm_sq]
    exact hbes x 1 1
  have c01 : 0 ≤ (1 - M₁) * normSq (coord a x 0) + (1 - M₀) * normSq (coord b x 1) +
      2 * g * (conj (coord a x 0) * U 0 1 * coord b x 1).re + (star x ⬝ᵥ (H₀₁ *ᵥ x)).re := by
    have h := form_nonneg (D₁ := 1 - M₁) (D₂ := 1 - M₀) (κ := (g : ℂ) * U 0 1) (by linarith)
      (by linarith) (by rw [hm1]; linarith) (coord a x 0) (coord b x 1)
    rw [hre] at h
    rw [g01]
    have := mul_nonneg w01 (normSq_nonneg (star h₀₁ ⬝ᵥ x))
    linarith
  have c10 : 0 ≤ (1 - M₀) * normSq (coord a x 1) + (1 - M₁) * normSq (coord b x 0) +
      2 * g * (conj (coord a x 1) * U 1 0 * coord b x 0).re + (star x ⬝ᵥ (H₁₀ *ᵥ x)).re := by
    have h := form_nonneg (D₁ := 1 - M₀) (D₂ := 1 - M₁) (κ := (g : ℂ) * U 1 0) (by linarith)
      (by linarith) (by rw [hm1]; linarith) (coord a x 1) (coord b x 0)
    rw [hre] at h
    rw [g10]
    have := mul_nonneg w10 (normSq_nonneg (star h₁₀ ⬝ᵥ x))
    linarith
  have c02 : 0 ≤ normSq (coord a x 0) + (1 - M₀) * normSq (coord b x 2) +
      2 * g * (conj (coord a x 0) * U 0 2 * coord b x 2).re +
      (star x ⬝ᵥ (-(H₀₀ + H₀₁) *ᵥ x)).re := by
    have h := weighted_col_cell (c := 1 - u) ht ht₀ hM₀ s02 s20 s21 (by linarith)
      ?_ ?_ n0 n1 k₀ (coord a x 0) (coord b x 2)
    · rw [fneg, fadd, g00, g01, e00, e01]
      rw [v00, v01]
      linarith
    · have e1 : normSq (U 1 2) = u - normSq (U 0 2) := by linarith
      have e2 : normSq (U 2 1) = u - normSq (U 2 0) := by linarith
      have e3 : normSq (U 0 1) = 1 - normSq (U 0 2) - normSq (U 0 0) := by linarith
      have e4 : normSq (U 1 0) = 1 - normSq (U 2 0) - normSq (U 0 0) := by linarith
      rw [e1, e2, e3, e4]
      ring
    · have e1 : normSq (U 1 2) = u - normSq (U 0 2) := by linarith
      have e2 : normSq (U 2 0) = u - normSq (U 2 1) := by linarith
      have e3 : normSq (U 0 0) = 1 - normSq (U 0 2) - normSq (U 0 1) := by linarith
      have e4 : normSq (U 1 1) = 1 - normSq (U 2 1) - normSq (U 0 1) := by linarith
      rw [e1, e2, e3, e4]
      ring
  have c12 : 0 ≤ normSq (coord a x 1) + (1 - M₁) * normSq (coord b x 2) +
      2 * g * (conj (coord a x 1) * U 1 2 * coord b x 2).re +
      (star x ⬝ᵥ (-(H₁₀ + H₁₁) *ᵥ x)).re := by
    have h := weighted_col_cell (c := 1 - u) ht ht₁ hM₁ s12 s20 s21 (by linarith)
      ?_ ?_ n0' n1' k₁ (coord a x 1) (coord b x 2)
    · rw [fneg, fadd, g10, g11, e10, e11]
      rw [v10, v11]
      linarith
    · have e1 : normSq (U 0 2) = u - normSq (U 1 2) := by linarith
      have e2 : normSq (U 2 1) = u - normSq (U 2 0) := by linarith
      have e3 : normSq (U 1 1) = 1 - normSq (U 1 2) - normSq (U 1 0) := by linarith
      have e4 : normSq (U 0 0) = 1 - normSq (U 2 0) - normSq (U 1 0) := by linarith
      rw [e1, e2, e3, e4]
      ring
    · have e1 : normSq (U 0 2) = u - normSq (U 1 2) := by linarith
      have e2 : normSq (U 2 0) = u - normSq (U 2 1) := by linarith
      have e3 : normSq (U 1 0) = 1 - normSq (U 1 2) - normSq (U 1 1) := by linarith
      have e4 : normSq (U 0 1) = 1 - normSq (U 2 1) - normSq (U 1 1) := by linarith
      rw [e1, e2, e3, e4]
      ring
  have c20 : 0 ≤ (1 - M₀) * normSq (coord a x 2) + normSq (coord b x 0) +
      2 * g * (conj (coord a x 2) * U 2 0 * coord b x 0).re +
      (star x ⬝ᵥ (-(H₀₀ + H₁₀) *ᵥ x)).re := by
    have h := weighted_row_cell ht ht₀ hM₀ hu s02 s12 s20 (by linarith) m00 m10 l₀
      (coord a x 2) (coord b x 0)
    rw [fneg, fadd, g00, g10, hh₀₀, hh₁₀, planeVec_dot, planeVec_dot]
    rw [v00, v10]
    linarith
  have c21 : 0 ≤ (1 - M₁) * normSq (coord a x 2) + normSq (coord b x 1) +
      2 * g * (conj (coord a x 2) * U 2 1 * coord b x 1).re +
      (star x ⬝ᵥ (-(H₀₁ + H₁₁) *ᵥ x)).re := by
    have h := weighted_row_cell ht ht₁ hM₁ hu s02 s12 s21 (by linarith) m01 m11 l₁
      (coord a x 2) (coord b x 1)
    rw [fneg, fadd, g01, g11, hh₀₁, hh₁₁, planeVec_dot, planeVec_dot]
    rw [v01, v11]
    linarith
  have c22 : 0 ≤ normSq (coord a x 2) + normSq (coord b x 2) +
      2 * g * (conj (coord a x 2) * U 2 2 * coord b x 2).re +
      (star x ⬝ᵥ ((H₀₀ + H₀₁ + (H₁₀ + H₁₁)) *ᵥ x)).re := by
    rw [fadd, fadd, fadd, g00, g01, g10, g11, v00, v01, v10, v11]
    have hα2 := hα x 2
    have hβ2 := hβ x 2
    rw [Fin.sum_univ_three] at hα2 hβ2
    refine weighted_pivot_cell (n₀ := U 1 2 * U 0 0 - U 1 0 * U 0 2)
      (n₁ := U 1 2 * U 0 1 - U 1 1 * U 0 2) ht hg0 hu hq hr hu2 n0 n1 ?_ ?_ ?_ ?_ ?_ c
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
  rw [hg] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  fin_cases i <;> fin_cases j
  · change 0 ≤ normSq (coord a x 0) + normSq (coord b x 0) +
      2 * √2 * (conj (coord a x 0) * U 0 0 * coord b x 0).re +
      ((M₀ + M₁) * (conj (coord a x 0) * U 0 0 * coord b x 0).re -
        m 0 * normSq (coord a x 0) - m 0 * normSq (coord b x 0) +
        (if (0 : Fin 3) = 0 then m 0 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ (H₀₀ *ᵥ x)).re)
    rw [if_pos rfl, m0]
    linarith
  · change 0 ≤ normSq (coord a x 0) + normSq (coord b x 1) +
      2 * √2 * (conj (coord a x 0) * U 0 1 * coord b x 1).re +
      ((M₀ + M₁) * (conj (coord a x 0) * U 0 1 * coord b x 1).re -
        m 1 * normSq (coord a x 0) - m 0 * normSq (coord b x 1) +
        (if (1 : Fin 3) = 0 then m 0 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ (H₀₁ *ᵥ x)).re)
    rw [if_neg (by decide), m1, m0]
    linarith
  · change 0 ≤ normSq (coord a x 0) + normSq (coord b x 2) +
      2 * √2 * (conj (coord a x 0) * U 0 2 * coord b x 2).re +
      ((M₀ + M₁) * (conj (coord a x 0) * U 0 2 * coord b x 2).re -
        m 2 * normSq (coord a x 0) - m 0 * normSq (coord b x 2) +
        (if (2 : Fin 3) = 0 then m 0 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ ((-(H₀₀ + H₀₁)) *ᵥ x)).re)
    rw [if_neg (by decide), m2, m0]
    linarith
  · change 0 ≤ normSq (coord a x 1) + normSq (coord b x 0) +
      2 * √2 * (conj (coord a x 1) * U 1 0 * coord b x 0).re +
      ((M₀ + M₁) * (conj (coord a x 1) * U 1 0 * coord b x 0).re -
        m 0 * normSq (coord a x 1) - m 1 * normSq (coord b x 0) +
        (if (0 : Fin 3) = 1 then m 1 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ (H₁₀ *ᵥ x)).re)
    rw [if_neg (by decide), m0, m1]
    linarith
  · change 0 ≤ normSq (coord a x 1) + normSq (coord b x 1) +
      2 * √2 * (conj (coord a x 1) * U 1 1 * coord b x 1).re +
      ((M₀ + M₁) * (conj (coord a x 1) * U 1 1 * coord b x 1).re -
        m 1 * normSq (coord a x 1) - m 1 * normSq (coord b x 1) +
        (if (1 : Fin 3) = 1 then m 1 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ (H₁₁ *ᵥ x)).re)
    rw [if_pos rfl, m1]
    linarith
  · change 0 ≤ normSq (coord a x 1) + normSq (coord b x 2) +
      2 * √2 * (conj (coord a x 1) * U 1 2 * coord b x 2).re +
      ((M₀ + M₁) * (conj (coord a x 1) * U 1 2 * coord b x 2).re -
        m 2 * normSq (coord a x 1) - m 1 * normSq (coord b x 2) +
        (if (2 : Fin 3) = 1 then m 1 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ ((-(H₁₀ + H₁₁)) *ᵥ x)).re)
    rw [if_neg (by decide), m2, m1]
    linarith
  · change 0 ≤ normSq (coord a x 2) + normSq (coord b x 0) +
      2 * √2 * (conj (coord a x 2) * U 2 0 * coord b x 0).re +
      ((M₀ + M₁) * (conj (coord a x 2) * U 2 0 * coord b x 0).re -
        m 0 * normSq (coord a x 2) - m 2 * normSq (coord b x 0) +
        (if (0 : Fin 3) = 2 then m 2 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ ((-(H₀₀ + H₁₀)) *ᵥ x)).re)
    rw [if_neg (by decide), m0, m2]
    linarith
  · change 0 ≤ normSq (coord a x 2) + normSq (coord b x 1) +
      2 * √2 * (conj (coord a x 2) * U 2 1 * coord b x 1).re +
      ((M₀ + M₁) * (conj (coord a x 2) * U 2 1 * coord b x 1).re -
        m 1 * normSq (coord a x 2) - m 2 * normSq (coord b x 1) +
        (if (1 : Fin 3) = 2 then m 2 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ ((-(H₀₁ + H₁₁)) *ᵥ x)).re)
    rw [if_neg (by decide), m1, m2]
    linarith
  · change 0 ≤ normSq (coord a x 2) + normSq (coord b x 2) +
      2 * √2 * (conj (coord a x 2) * U 2 2 * coord b x 2).re +
      ((M₀ + M₁) * (conj (coord a x 2) * U 2 2 * coord b x 2).re -
        m 2 * normSq (coord a x 2) - m 2 * normSq (coord b x 2) +
        (if (2 : Fin 3) = 2 then m 2 else 0) * (star x ⬝ᵥ x).re +
        (star x ⬝ᵥ ((H₀₀ + H₀₁ + (H₁₀ + H₁₁)) *ᵥ x)).re)
    rw [if_pos rfl, m2]
    linarith

end QubitMub
