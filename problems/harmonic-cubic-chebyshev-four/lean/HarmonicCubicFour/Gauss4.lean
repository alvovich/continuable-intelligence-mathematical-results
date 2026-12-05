import HarmonicCubicFour.Form4

set_option autoImplicit false

/-!
# The mean over the sphere of the square of a cubic form in four variables
-/

namespace HarmonicCubicFour

open MeasureTheory MvPolynomial Real

theorem hasG_mono4 (i j k l : ℕ) :
    HasG (fun x : Space 4 => x 0 ^ i * x 1 ^ j * x 2 ^ k * x 3 ^ l)
      (mom i * mom j * mom k * mom l) := by
  let e : Fin 4 → ℕ := ![i, j, k, l]
  let F : (Fin 4 → ℝ) → ℝ := fun y => ∏ l, (y l ^ e l * exp (-(y l) ^ 2))
  have hF : ∀ x : Space 4, x 0 ^ i * x 1 ^ j * x 2 ^ k * x 3 ^ l * wt x = F x.ofLp := fun x => by
    rw [wt_eq]
    simp only [F, Fin.prod_univ_four, e]
    simp
    ring
  have hint : Integrable F := by
    have := Integrable.fintype_prod (f := fun l (t : ℝ) => t ^ e l * exp (-t ^ 2))
      (μ := fun _ => volume) (fun l => integrable_mom (e l))
    exact this
  have hmp := PiLp.volume_preserving_ofLp (Fin 4)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Space 4 → (Fin 4 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding
  constructor
  · simp only [hF]
    exact (hmp.integrable_comp_emb hemb).2 hint
  · simp only [hF]
    have h1 : ∫ x : Space 4, F x.ofLp = ∫ y, F y := hmp.integral_comp hemb F
    rw [h1]
    have h2 := integral_fintype_prod_volume_eq_prod (fun l (t : ℝ) => t ^ e l * exp (-t ^ 2))
    refine h2.trans ?_
    rw [Fin.prod_univ_four]
    rfl

theorem norm_sq_four (x : Space 4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

/-- The Gaussian integral of `‖x‖ ^ 6`. -/
theorem hasG_norm4 : ∫ x : Space 4, ‖x‖ ^ 6 * wt x = 24 * mom 0 ^ 4 := by
  have t0 := (hasG_mono4 6 0 0 0).const_mul 1
  have t1 := (hasG_mono4 4 2 0 0).const_mul 3
  have t2 := (hasG_mono4 4 0 2 0).const_mul 3
  have t3 := (hasG_mono4 4 0 0 2).const_mul 3
  have t4 := (hasG_mono4 2 4 0 0).const_mul 3
  have t5 := (hasG_mono4 2 2 2 0).const_mul 6
  have t6 := (hasG_mono4 2 2 0 2).const_mul 6
  have t7 := (hasG_mono4 2 0 4 0).const_mul 3
  have t8 := (hasG_mono4 2 0 2 2).const_mul 6
  have t9 := (hasG_mono4 2 0 0 4).const_mul 3
  have t10 := (hasG_mono4 0 6 0 0).const_mul 1
  have t11 := (hasG_mono4 0 4 2 0).const_mul 3
  have t12 := (hasG_mono4 0 4 0 2).const_mul 3
  have t13 := (hasG_mono4 0 2 4 0).const_mul 3
  have t14 := (hasG_mono4 0 2 2 2).const_mul 6
  have t15 := (hasG_mono4 0 2 0 4).const_mul 3
  have t16 := (hasG_mono4 0 0 6 0).const_mul 1
  have t17 := (hasG_mono4 0 0 4 2).const_mul 3
  have t18 := (hasG_mono4 0 0 2 4).const_mul 3
  have t19 := (hasG_mono4 0 0 0 6).const_mul 1
  have s0 := t0
  have s1 := s0.add t1
  have s2 := s1.add t2
  have s3 := s2.add t3
  have s4 := s3.add t4
  have s5 := s4.add t5
  have s6 := s5.add t6
  have s7 := s6.add t7
  have s8 := s7.add t8
  have s9 := s8.add t9
  have s10 := s9.add t10
  have s11 := s10.add t11
  have s12 := s11.add t12
  have s13 := s12.add t13
  have s14 := s13.add t14
  have s15 := s14.add t15
  have s16 := s15.add t16
  have s17 := s16.add t17
  have s18 := s17.add t18
  have s19 := s18.add t19
  have h' : HasG (fun x : Space 4 => ‖x‖ ^ 6) (24 * mom 0 ^ 4) := by
    refine s19.congr (fun x => ?_) ?_
    · have : ‖x‖ ^ 6 = (‖x‖ ^ 2) ^ 3 := by ring
      rw [this, norm_sq_four]
      ring
    · rw [mom_two, mom_four, mom_six]
      ring
  exact h'.2

/-- The mean of the square through the Gaussian integral. -/
theorem meanSq_mul4 {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 3) :
    meanSq p * (24 * mom 0 ^ 4) = ∫ x, val p x ^ 2 * wt x := by
  rw [← hasG_norm4]
  exact mean_eq (f := fun x => val p x ^ 2) fun r x => by rw [val_smul hp]; ring

theorem meanSq_of_hasG4 {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 3) {v : ℝ}
    (h : HasG (fun x => val p x ^ 2) (mom 0 ^ 4 / 8 * v)) : meanSq p = v / 192 := by
  have h1 := meanSq_mul4 hp
  rw [h.2] at h1
  have hm := mom_zero_pos
  have h2 : (24 * mom 0 ^ 4) ≠ 0 := by positivity
  have h3 : meanSq p * (24 * mom 0 ^ 4) = v / 192 * (24 * mom 0 ^ 4) := by
    rw [h1]; ring
  exact mul_right_cancel₀ h2 h3

theorem meanSq_of_val4 {p q : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 3)
    (hq : q.IsHomogeneous 3) {c : ℝ} (A : Space 4 ≃ₗᵢ[ℝ] Space 4)
    (h : ∀ x, val p x = c * val q (A x)) : meanSq p = c ^ 2 * meanSq q := by
  have hm := mom_zero_pos
  have h2 : (24 * mom 0 ^ 4) ≠ 0 := by positivity
  refine mul_right_cancel₀ h2 ?_
  rw [meanSq_mul4 hp, mul_assoc, meanSq_mul4 hq, ← integral_const_mul]
  have hinv := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (fun x => c ^ 2 * (val q x ^ 2 * wt x))
  rw [← hinv]
  congr 1
  ext x
  rw [h, wt, wt, A.norm_map]
  ring

theorem ratio_of_val4 {p q : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 3)
    (hq : q.IsHomogeneous 3) {c : ℝ} (hc : c ≠ 0) (A : Space 4 ≃ₗᵢ[ℝ] Space 4)
    (h : ∀ x, val p x = c * val q (A x)) : ratio p = ratio q := by
  rw [ratio, ratio, supNorm_of_val A h, meanSq_of_val4 hp hq A h, mul_pow, sq_abs,
    mul_div_mul_left _ _ (by positivity)]

/-- The quadratic form of the mean square. -/
def msq (a : Fin 20 → ℝ) : ℝ :=
  15 * a 0 ^ 2 + 6 * a 0 * a 4 + 3 * a 1 ^ 2 + 6 * a 0 * a 7 + 3 * a 2 ^ 2 + 6 * a 0 * a 9 +
    3 * a 3 ^ 2 + 6 * a 1 * a 10 + 3 * a 4 ^ 2 + 2 * a 1 * a 13 + 2 * a 2 * a 11 + 2 * a 4 * a 7 +
    a 5 ^ 2 + 2 * a 1 * a 15 + 2 * a 3 * a 12 + 2 * a 4 * a 9 + a 6 ^ 2 + 6 * a 2 * a 16 +
    3 * a 7 ^ 2 + 2 * a 2 * a 18 + 2 * a 3 * a 17 + 2 * a 7 * a 9 + a 8 ^ 2 + 6 * a 3 * a 19 +
    3 * a 9 ^ 2 + 15 * a 10 ^ 2 + 6 * a 10 * a 13 + 3 * a 11 ^ 2 + 6 * a 10 * a 15 +
    3 * a 12 ^ 2 + 6 * a 11 * a 16 + 3 * a 13 ^ 2 + 2 * a 11 * a 18 + 2 * a 12 * a 17 +
    2 * a 13 * a 15 + a 14 ^ 2 + 6 * a 12 * a 19 + 3 * a 15 ^ 2 + 15 * a 16 ^ 2 +
    6 * a 16 * a 18 + 3 * a 17 ^ 2 + 6 * a 17 * a 19 + 3 * a 18 ^ 2 + 15 * a 19 ^ 2

/-- The Gaussian integral of the square of a quaternary cubic. -/
theorem hasG_quart (a : Fin 20 → ℝ) :
    HasG (fun x => val (quart a) x ^ 2) (mom 0 ^ 4 / 8 * msq a) := by
  have t0 := (hasG_mono4 6 0 0 0).const_mul (a 0 ^ 2)
  have t1 := (hasG_mono4 5 1 0 0).const_mul (2 * a 0 * a 1)
  have t2 := (hasG_mono4 5 0 1 0).const_mul (2 * a 0 * a 2)
  have t3 := (hasG_mono4 5 0 0 1).const_mul (2 * a 0 * a 3)
  have t4 := (hasG_mono4 4 2 0 0).const_mul (2 * a 0 * a 4 + a 1 ^ 2)
  have t5 := (hasG_mono4 4 1 1 0).const_mul (2 * a 0 * a 5 + 2 * a 1 * a 2)
  have t6 := (hasG_mono4 4 1 0 1).const_mul (2 * a 0 * a 6 + 2 * a 1 * a 3)
  have t7 := (hasG_mono4 4 0 2 0).const_mul (2 * a 0 * a 7 + a 2 ^ 2)
  have t8 := (hasG_mono4 4 0 1 1).const_mul (2 * a 0 * a 8 + 2 * a 2 * a 3)
  have t9 := (hasG_mono4 4 0 0 2).const_mul (2 * a 0 * a 9 + a 3 ^ 2)
  have t10 := (hasG_mono4 3 3 0 0).const_mul (2 * a 0 * a 10 + 2 * a 1 * a 4)
  have t11 := (hasG_mono4 3 2 1 0).const_mul (2 * a 0 * a 11 + 2 * a 1 * a 5 + 2 * a 2 * a 4)
  have t12 := (hasG_mono4 3 2 0 1).const_mul (2 * a 0 * a 12 + 2 * a 1 * a 6 + 2 * a 3 * a 4)
  have t13 := (hasG_mono4 3 1 2 0).const_mul (2 * a 0 * a 13 + 2 * a 1 * a 7 + 2 * a 2 * a 5)
  have t14 := (hasG_mono4 3 1 1 1).const_mul (2 * a 0 * a 14 + 2 * a 1 * a 8 + 2 * a 2 * a 6 +
    2 * a 3 * a 5)
  have t15 := (hasG_mono4 3 1 0 2).const_mul (2 * a 0 * a 15 + 2 * a 1 * a 9 + 2 * a 3 * a 6)
  have t16 := (hasG_mono4 3 0 3 0).const_mul (2 * a 0 * a 16 + 2 * a 2 * a 7)
  have t17 := (hasG_mono4 3 0 2 1).const_mul (2 * a 0 * a 17 + 2 * a 2 * a 8 + 2 * a 3 * a 7)
  have t18 := (hasG_mono4 3 0 1 2).const_mul (2 * a 0 * a 18 + 2 * a 2 * a 9 + 2 * a 3 * a 8)
  have t19 := (hasG_mono4 3 0 0 3).const_mul (2 * a 0 * a 19 + 2 * a 3 * a 9)
  have t20 := (hasG_mono4 2 4 0 0).const_mul (2 * a 1 * a 10 + a 4 ^ 2)
  have t21 := (hasG_mono4 2 3 1 0).const_mul (2 * a 1 * a 11 + 2 * a 2 * a 10 + 2 * a 4 * a 5)
  have t22 := (hasG_mono4 2 3 0 1).const_mul (2 * a 1 * a 12 + 2 * a 3 * a 10 + 2 * a 4 * a 6)
  have t23 := (hasG_mono4 2 2 2 0).const_mul (2 * a 1 * a 13 + 2 * a 2 * a 11 + 2 * a 4 * a 7 +
    a 5 ^ 2)
  have t24 := (hasG_mono4 2 2 1 1).const_mul (2 * a 1 * a 14 + 2 * a 2 * a 12 + 2 * a 3 * a 11 +
    2 * a 4 * a 8 + 2 * a 5 * a 6)
  have t25 := (hasG_mono4 2 2 0 2).const_mul (2 * a 1 * a 15 + 2 * a 3 * a 12 + 2 * a 4 * a 9 +
    a 6 ^ 2)
  have t26 := (hasG_mono4 2 1 3 0).const_mul (2 * a 1 * a 16 + 2 * a 2 * a 13 + 2 * a 5 * a 7)
  have t27 := (hasG_mono4 2 1 2 1).const_mul (2 * a 1 * a 17 + 2 * a 2 * a 14 + 2 * a 3 * a 13 +
    2 * a 5 * a 8 + 2 * a 6 * a 7)
  have t28 := (hasG_mono4 2 1 1 2).const_mul (2 * a 1 * a 18 + 2 * a 2 * a 15 + 2 * a 3 * a 14 +
    2 * a 5 * a 9 + 2 * a 6 * a 8)
  have t29 := (hasG_mono4 2 1 0 3).const_mul (2 * a 1 * a 19 + 2 * a 3 * a 15 + 2 * a 6 * a 9)
  have t30 := (hasG_mono4 2 0 4 0).const_mul (2 * a 2 * a 16 + a 7 ^ 2)
  have t31 := (hasG_mono4 2 0 3 1).const_mul (2 * a 2 * a 17 + 2 * a 3 * a 16 + 2 * a 7 * a 8)
  have t32 := (hasG_mono4 2 0 2 2).const_mul (2 * a 2 * a 18 + 2 * a 3 * a 17 + 2 * a 7 * a 9 +
    a 8 ^ 2)
  have t33 := (hasG_mono4 2 0 1 3).const_mul (2 * a 2 * a 19 + 2 * a 3 * a 18 + 2 * a 8 * a 9)
  have t34 := (hasG_mono4 2 0 0 4).const_mul (2 * a 3 * a 19 + a 9 ^ 2)
  have t35 := (hasG_mono4 1 5 0 0).const_mul (2 * a 4 * a 10)
  have t36 := (hasG_mono4 1 4 1 0).const_mul (2 * a 4 * a 11 + 2 * a 5 * a 10)
  have t37 := (hasG_mono4 1 4 0 1).const_mul (2 * a 4 * a 12 + 2 * a 6 * a 10)
  have t38 := (hasG_mono4 1 3 2 0).const_mul (2 * a 4 * a 13 + 2 * a 5 * a 11 + 2 * a 7 * a 10)
  have t39 := (hasG_mono4 1 3 1 1).const_mul (2 * a 4 * a 14 + 2 * a 5 * a 12 + 2 * a 6 * a 11 +
    2 * a 8 * a 10)
  have t40 := (hasG_mono4 1 3 0 2).const_mul (2 * a 4 * a 15 + 2 * a 6 * a 12 + 2 * a 9 * a 10)
  have t41 := (hasG_mono4 1 2 3 0).const_mul (2 * a 4 * a 16 + 2 * a 5 * a 13 + 2 * a 7 * a 11)
  have t42 := (hasG_mono4 1 2 2 1).const_mul (2 * a 4 * a 17 + 2 * a 5 * a 14 + 2 * a 6 * a 13 +
    2 * a 7 * a 12 + 2 * a 8 * a 11)
  have t43 := (hasG_mono4 1 2 1 2).const_mul (2 * a 4 * a 18 + 2 * a 5 * a 15 + 2 * a 6 * a 14 +
    2 * a 8 * a 12 + 2 * a 9 * a 11)
  have t44 := (hasG_mono4 1 2 0 3).const_mul (2 * a 4 * a 19 + 2 * a 6 * a 15 + 2 * a 9 * a 12)
  have t45 := (hasG_mono4 1 1 4 0).const_mul (2 * a 5 * a 16 + 2 * a 7 * a 13)
  have t46 := (hasG_mono4 1 1 3 1).const_mul (2 * a 5 * a 17 + 2 * a 6 * a 16 + 2 * a 7 * a 14 +
    2 * a 8 * a 13)
  have t47 := (hasG_mono4 1 1 2 2).const_mul (2 * a 5 * a 18 + 2 * a 6 * a 17 + 2 * a 7 * a 15 +
    2 * a 8 * a 14 + 2 * a 9 * a 13)
  have t48 := (hasG_mono4 1 1 1 3).const_mul (2 * a 5 * a 19 + 2 * a 6 * a 18 + 2 * a 8 * a 15 +
    2 * a 9 * a 14)
  have t49 := (hasG_mono4 1 1 0 4).const_mul (2 * a 6 * a 19 + 2 * a 9 * a 15)
  have t50 := (hasG_mono4 1 0 5 0).const_mul (2 * a 7 * a 16)
  have t51 := (hasG_mono4 1 0 4 1).const_mul (2 * a 7 * a 17 + 2 * a 8 * a 16)
  have t52 := (hasG_mono4 1 0 3 2).const_mul (2 * a 7 * a 18 + 2 * a 8 * a 17 + 2 * a 9 * a 16)
  have t53 := (hasG_mono4 1 0 2 3).const_mul (2 * a 7 * a 19 + 2 * a 8 * a 18 + 2 * a 9 * a 17)
  have t54 := (hasG_mono4 1 0 1 4).const_mul (2 * a 8 * a 19 + 2 * a 9 * a 18)
  have t55 := (hasG_mono4 1 0 0 5).const_mul (2 * a 9 * a 19)
  have t56 := (hasG_mono4 0 6 0 0).const_mul (a 10 ^ 2)
  have t57 := (hasG_mono4 0 5 1 0).const_mul (2 * a 10 * a 11)
  have t58 := (hasG_mono4 0 5 0 1).const_mul (2 * a 10 * a 12)
  have t59 := (hasG_mono4 0 4 2 0).const_mul (2 * a 10 * a 13 + a 11 ^ 2)
  have t60 := (hasG_mono4 0 4 1 1).const_mul (2 * a 10 * a 14 + 2 * a 11 * a 12)
  have t61 := (hasG_mono4 0 4 0 2).const_mul (2 * a 10 * a 15 + a 12 ^ 2)
  have t62 := (hasG_mono4 0 3 3 0).const_mul (2 * a 10 * a 16 + 2 * a 11 * a 13)
  have t63 := (hasG_mono4 0 3 2 1).const_mul (2 * a 10 * a 17 + 2 * a 11 * a 14 + 2 * a 12 * a 13)
  have t64 := (hasG_mono4 0 3 1 2).const_mul (2 * a 10 * a 18 + 2 * a 11 * a 15 + 2 * a 12 * a 14)
  have t65 := (hasG_mono4 0 3 0 3).const_mul (2 * a 10 * a 19 + 2 * a 12 * a 15)
  have t66 := (hasG_mono4 0 2 4 0).const_mul (2 * a 11 * a 16 + a 13 ^ 2)
  have t67 := (hasG_mono4 0 2 3 1).const_mul (2 * a 11 * a 17 + 2 * a 12 * a 16 + 2 * a 13 * a 14)
  have t68 := (hasG_mono4 0 2 2 2).const_mul (2 * a 11 * a 18 + 2 * a 12 * a 17 +
    2 * a 13 * a 15 + a 14 ^ 2)
  have t69 := (hasG_mono4 0 2 1 3).const_mul (2 * a 11 * a 19 + 2 * a 12 * a 18 + 2 * a 14 * a 15)
  have t70 := (hasG_mono4 0 2 0 4).const_mul (2 * a 12 * a 19 + a 15 ^ 2)
  have t71 := (hasG_mono4 0 1 5 0).const_mul (2 * a 13 * a 16)
  have t72 := (hasG_mono4 0 1 4 1).const_mul (2 * a 13 * a 17 + 2 * a 14 * a 16)
  have t73 := (hasG_mono4 0 1 3 2).const_mul (2 * a 13 * a 18 + 2 * a 14 * a 17 + 2 * a 15 * a 16)
  have t74 := (hasG_mono4 0 1 2 3).const_mul (2 * a 13 * a 19 + 2 * a 14 * a 18 + 2 * a 15 * a 17)
  have t75 := (hasG_mono4 0 1 1 4).const_mul (2 * a 14 * a 19 + 2 * a 15 * a 18)
  have t76 := (hasG_mono4 0 1 0 5).const_mul (2 * a 15 * a 19)
  have t77 := (hasG_mono4 0 0 6 0).const_mul (a 16 ^ 2)
  have t78 := (hasG_mono4 0 0 5 1).const_mul (2 * a 16 * a 17)
  have t79 := (hasG_mono4 0 0 4 2).const_mul (2 * a 16 * a 18 + a 17 ^ 2)
  have t80 := (hasG_mono4 0 0 3 3).const_mul (2 * a 16 * a 19 + 2 * a 17 * a 18)
  have t81 := (hasG_mono4 0 0 2 4).const_mul (2 * a 17 * a 19 + a 18 ^ 2)
  have t82 := (hasG_mono4 0 0 1 5).const_mul (2 * a 18 * a 19)
  have t83 := (hasG_mono4 0 0 0 6).const_mul (a 19 ^ 2)
  have s0 := t0
  have s1 := s0.add t1
  have s2 := s1.add t2
  have s3 := s2.add t3
  have s4 := s3.add t4
  have s5 := s4.add t5
  have s6 := s5.add t6
  have s7 := s6.add t7
  have s8 := s7.add t8
  have s9 := s8.add t9
  have s10 := s9.add t10
  have s11 := s10.add t11
  have s12 := s11.add t12
  have s13 := s12.add t13
  have s14 := s13.add t14
  have s15 := s14.add t15
  have s16 := s15.add t16
  have s17 := s16.add t17
  have s18 := s17.add t18
  have s19 := s18.add t19
  have s20 := s19.add t20
  have s21 := s20.add t21
  have s22 := s21.add t22
  have s23 := s22.add t23
  have s24 := s23.add t24
  have s25 := s24.add t25
  have s26 := s25.add t26
  have s27 := s26.add t27
  have s28 := s27.add t28
  have s29 := s28.add t29
  have s30 := s29.add t30
  have s31 := s30.add t31
  have s32 := s31.add t32
  have s33 := s32.add t33
  have s34 := s33.add t34
  have s35 := s34.add t35
  have s36 := s35.add t36
  have s37 := s36.add t37
  have s38 := s37.add t38
  have s39 := s38.add t39
  have s40 := s39.add t40
  have s41 := s40.add t41
  have s42 := s41.add t42
  have s43 := s42.add t43
  have s44 := s43.add t44
  have s45 := s44.add t45
  have s46 := s45.add t46
  have s47 := s46.add t47
  have s48 := s47.add t48
  have s49 := s48.add t49
  have s50 := s49.add t50
  have s51 := s50.add t51
  have s52 := s51.add t52
  have s53 := s52.add t53
  have s54 := s53.add t54
  have s55 := s54.add t55
  have s56 := s55.add t56
  have s57 := s56.add t57
  have s58 := s57.add t58
  have s59 := s58.add t59
  have s60 := s59.add t60
  have s61 := s60.add t61
  have s62 := s61.add t62
  have s63 := s62.add t63
  have s64 := s63.add t64
  have s65 := s64.add t65
  have s66 := s65.add t66
  have s67 := s66.add t67
  have s68 := s67.add t68
  have s69 := s68.add t69
  have s70 := s69.add t70
  have s71 := s70.add t71
  have s72 := s71.add t72
  have s73 := s72.add t73
  have s74 := s73.add t74
  have s75 := s74.add t75
  have s76 := s75.add t76
  have s77 := s76.add t77
  have s78 := s77.add t78
  have s79 := s78.add t79
  have s80 := s79.add t80
  have s81 := s80.add t81
  have s82 := s81.add t82
  have s83 := s82.add t83
  refine s83.congr (fun x => ?_) ?_
  · rw [val_quart, qv]
    ring
  · rw [mom_one, mom_two, mom_three, mom_four, mom_five, mom_six, msq]
    ring

/-- The mean of the square of a quaternary cubic. -/
theorem meanSq_quart {a : Fin 20 → ℝ} (hp : (quart a).IsHomogeneous 3) :
    meanSq (quart a) = msq a / 192 :=
  meanSq_of_hasG4 hp (hasG_quart a)

theorem isHomogeneous_quart (a : Fin 20 → ℝ) : (quart a).IsHomogeneous 3 := by
  have h : ∀ i j k : Fin 4, ((X i : MvPolynomial (Fin 4) ℝ) * X j * X k).IsHomogeneous 3 :=
    fun i j k => ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)).mul (isHomogeneous_X ℝ k)
  have hc : ∀ (c : ℝ) (q : MvPolynomial (Fin 4) ℝ), q.IsHomogeneous 3 →
      (C c * q).IsHomogeneous 3 := fun c q hq => by
    simpa using (isHomogeneous_C (Fin 4) c).mul hq
  have e : quart a =
      C (a 0) * (X 0 * X 0 * X 0) + C (a 1) * (X 0 * X 0 * X 1) + C (a 2) * (X 0 * X 0 * X 2) +
      C (a 3) * (X 0 * X 0 * X 3) + C (a 4) * (X 0 * X 1 * X 1) + C (a 5) * (X 0 * X 1 * X 2) +
      C (a 6) * (X 0 * X 1 * X 3) + C (a 7) * (X 0 * X 2 * X 2) + C (a 8) * (X 0 * X 2 * X 3) +
      C (a 9) * (X 0 * X 3 * X 3) + C (a 10) * (X 1 * X 1 * X 1) + C (a 11) * (X 1 * X 1 * X 2) +
      C (a 12) * (X 1 * X 1 * X 3) + C (a 13) * (X 1 * X 2 * X 2) + C (a 14) * (X 1 * X 2 * X 3) +
      C (a 15) * (X 1 * X 3 * X 3) + C (a 16) * (X 2 * X 2 * X 2) + C (a 17) * (X 2 * X 2 * X 3) +
      C (a 18) * (X 2 * X 3 * X 3) + C (a 19) * (X 3 * X 3 * X 3) := by
    rw [quart]
    ring
  rw [e]
  repeat refine IsHomogeneous.add ?_ ?_
  all_goals exact hc _ _ (h _ _ _)

end HarmonicCubicFour
