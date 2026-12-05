import HarmonicCubicFour.Statement

set_option autoImplicit false

/-!
# The mean over the sphere through Gaussian integrals
-/

namespace HarmonicCubicFour

open MeasureTheory Real Set Module

/-- The Gaussian weight. -/
noncomputable def wt {n : ℕ} (x : Space n) : ℝ := exp (-‖x‖ ^ 2)

/-- The one-dimensional moments. -/
noncomputable def mom (k : ℕ) : ℝ := ∫ t : ℝ, t ^ k * exp (-t ^ 2)

theorem integrable_mom (k : ℕ) : Integrable fun t : ℝ => t ^ k * exp (-t ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := k)
    (by have : (0 : ℝ) ≤ k := by positivity
        linarith)
  simpa [rpow_natCast] using h

theorem mom_odd (j : ℕ) : mom (2 * j + 1) = 0 := by
  have h : mom (2 * j + 1) = -mom (2 * j + 1) := by
    conv_lhs => rw [mom, ← integral_neg_eq_self]
    rw [mom, ← integral_neg]
    congr 1
    ext t
    rw [neg_sq, Odd.neg_pow ⟨j, rfl⟩, neg_mul]
  linarith

theorem mom_even (j : ℕ) : mom (2 * j) = Gamma (j + 1 / 2) := by
  have h1 : mom (2 * j) = ∫ t : ℝ, (fun u : ℝ => u ^ (2 * j) * exp (-u ^ 2)) |t| := by
    rw [mom]
    congr 1
    ext t
    simp only [pow_mul, sq_abs]
  have h4 : ∫ t : ℝ, (fun u : ℝ => u ^ (2 * j) * exp (-u ^ 2)) |t| =
      2 * ∫ t in Ioi (0 : ℝ), t ^ (2 * j) * exp (-t ^ 2) :=
    integral_comp_abs (f := fun u : ℝ => u ^ (2 * j) * exp (-u ^ 2))
  rw [h1, h4]
  have h2 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * j : ℕ)) two_pos
    (by have : (0 : ℝ) ≤ (2 * j : ℕ) := by positivity
        linarith)
  have h3 : ∫ t in Ioi (0 : ℝ), t ^ (2 * j) * exp (-t ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ ((2 * j : ℕ) : ℝ) * exp (-x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [rpow_natCast, rpow_ofNat]
  rw [h3, h2]
  have : (((2 * j : ℕ) : ℝ) + 1) / 2 = j + 1 / 2 := by push_cast; ring
  rw [this]
  ring

theorem mom_succ (j : ℕ) : mom (2 * j + 2) = (j + 1 / 2) * mom (2 * j) := by
  rw [show 2 * j + 2 = 2 * (j + 1) by ring, mom_even, mom_even]
  have : ((j + 1 : ℕ) : ℝ) + 1 / 2 = (j + 1 / 2) + 1 := by push_cast; ring
  rw [this, Gamma_add_one (by positivity)]

theorem mom_zero_pos : 0 < mom 0 := by
  have := mom_even 0
  rw [mul_zero] at this
  rw [this]
  exact Gamma_pos_of_pos (by positivity)

theorem mom_one : mom 1 = 0 := mom_odd 0
theorem mom_three : mom 3 = 0 := mom_odd 1
theorem mom_five : mom 5 = 0 := mom_odd 2
theorem mom_two : mom 2 = mom 0 / 2 := by have := mom_succ 0; norm_num at this; linarith
theorem mom_four : mom 4 = 3 * mom 0 / 4 := by
  have := mom_succ 1; norm_num at this; rw [this, mom_two]; ring
theorem mom_six : mom 6 = 15 * mom 0 / 8 := by
  have := mom_succ 2; norm_num at this; rw [this, mom_four]; ring

/-- The Gaussian integral of `f` exists and has the value `v`. -/
def HasG {n : ℕ} (f : Space n → ℝ) (v : ℝ) : Prop :=
  Integrable (fun x => f x * wt x) ∧ ∫ x, f x * wt x = v

theorem HasG.add {n : ℕ} {f g : Space n → ℝ} {v w : ℝ} (hf : HasG f v) (hg : HasG g w) :
    HasG (fun x => f x + g x) (v + w) := by
  refine ⟨(hf.1.add hg.1).congr (Filter.Eventually.of_forall fun x => ?_), ?_⟩
  · simp [add_mul]
  · rw [← hf.2, ← hg.2, ← integral_add hf.1 hg.1]
    simp only [add_mul]

theorem HasG.const_mul {n : ℕ} {f : Space n → ℝ} {v : ℝ} (a : ℝ) (hf : HasG f v) :
    HasG (fun x => a * f x) (a * v) := by
  refine ⟨(hf.1.const_mul a).congr (Filter.Eventually.of_forall fun x => ?_), ?_⟩
  · simp [mul_assoc]
  · rw [← hf.2, ← integral_const_mul]
    simp only [mul_assoc]

theorem HasG.congr {n : ℕ} {f g : Space n → ℝ} {v w : ℝ} (hf : HasG f v) (h : ∀ x, g x = f x)
    (hv : w = v) : HasG g w := by
  have : g = f := funext h
  rw [this, hv]
  exact hf

theorem wt_eq {n : ℕ} (x : Space n) : wt x = ∏ i, exp (-(x i) ^ 2) := by
  rw [wt, ← exp_sum, EuclideanSpace.norm_sq_eq]
  simp

theorem hasG_mono (i j k : ℕ) :
    HasG (fun x : Space 3 => x 0 ^ i * x 1 ^ j * x 2 ^ k) (mom i * mom j * mom k) := by
  let e : Fin 3 → ℕ := ![i, j, k]
  let F : (Fin 3 → ℝ) → ℝ := fun y => ∏ l, (y l ^ e l * exp (-(y l) ^ 2))
  have hF : ∀ x : Space 3, x 0 ^ i * x 1 ^ j * x 2 ^ k * wt x = F x.ofLp := fun x => by
    rw [wt_eq]
    simp only [F, Fin.prod_univ_three, e]
    simp
    ring
  have hint : Integrable F := by
    have := Integrable.fintype_prod (f := fun l (t : ℝ) => t ^ e l * exp (-t ^ 2))
      (μ := fun _ => volume) (fun l => integrable_mom (e l))
    exact this
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Space 3 → (Fin 3 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  constructor
  · simp only [hF]
    exact (hmp.integrable_comp_emb hemb).2 hint
  · simp only [hF]
    have h1 : ∫ x : Space 3, F x.ofLp = ∫ y, F y := hmp.integral_comp hemb F
    rw [h1]
    have h2 := integral_fintype_prod_volume_eq_prod (fun l (t : ℝ) => t ^ e l * exp (-t ^ 2))
    refine h2.trans ?_
    rw [Fin.prod_univ_three]
    rfl

/-- The Gaussian integral of the square of a ternary cubic without the monomials `x₀² x₁` and
`x₀² x₂`. -/
theorem hasG_sq (u0 u1 u2 u3 u4 u5 u6 u7 : ℝ) :
    HasG (fun x : Space 3 => (u0 * x 0 ^ 3 + u1 * (x 0 * x 1 ^ 2) + u2 * (x 0 * x 2 ^ 2) +
      u3 * (x 0 * x 1 * x 2) + u4 * x 1 ^ 3 + u5 * (x 1 * x 2 ^ 2) + u6 * (x 1 ^ 2 * x 2) +
      u7 * x 2 ^ 3) ^ 2)
      (mom 0 ^ 3 / 8 * (15 * u0 ^ 2 + 3 * u1 ^ 2 + 3 * u2 ^ 2 + u3 ^ 2 + 15 * u4 ^ 2 + 3 * u5 ^ 2 +
        3 * u6 ^ 2 + 15 * u7 ^ 2 + 6 * u0 * u1 + 6 * u0 * u2 + 2 * u1 * u2 + 6 * u4 * u5 +
        6 * u6 * u7)) := by
  have t0 := (hasG_mono 6 0 0).const_mul (u0 ^ 2)
  have t1 := (hasG_mono 4 2 0).const_mul (2 * u0 * u1)
  have t2 := (hasG_mono 4 1 1).const_mul (2 * u0 * u3)
  have t3 := (hasG_mono 4 0 2).const_mul (2 * u0 * u2)
  have t4 := (hasG_mono 3 3 0).const_mul (2 * u0 * u4)
  have t5 := (hasG_mono 3 2 1).const_mul (2 * u0 * u6)
  have t6 := (hasG_mono 3 1 2).const_mul (2 * u0 * u5)
  have t7 := (hasG_mono 3 0 3).const_mul (2 * u0 * u7)
  have t8 := (hasG_mono 2 4 0).const_mul (u1 ^ 2)
  have t9 := (hasG_mono 2 3 1).const_mul (2 * u1 * u3)
  have t10 := (hasG_mono 2 2 2).const_mul (2 * u1 * u2 + u3 ^ 2)
  have t11 := (hasG_mono 2 1 3).const_mul (2 * u2 * u3)
  have t12 := (hasG_mono 2 0 4).const_mul (u2 ^ 2)
  have t13 := (hasG_mono 1 5 0).const_mul (2 * u1 * u4)
  have t14 := (hasG_mono 1 4 1).const_mul (2 * u1 * u6 + 2 * u3 * u4)
  have t15 := (hasG_mono 1 3 2).const_mul (2 * u1 * u5 + 2 * u2 * u4 + 2 * u3 * u6)
  have t16 := (hasG_mono 1 2 3).const_mul (2 * u1 * u7 + 2 * u2 * u6 + 2 * u3 * u5)
  have t17 := (hasG_mono 1 1 4).const_mul (2 * u2 * u5 + 2 * u3 * u7)
  have t18 := (hasG_mono 1 0 5).const_mul (2 * u2 * u7)
  have t19 := (hasG_mono 0 6 0).const_mul (u4 ^ 2)
  have t20 := (hasG_mono 0 5 1).const_mul (2 * u4 * u6)
  have t21 := (hasG_mono 0 4 2).const_mul (2 * u4 * u5 + u6 ^ 2)
  have t22 := (hasG_mono 0 3 3).const_mul (2 * u4 * u7 + 2 * u5 * u6)
  have t23 := (hasG_mono 0 2 4).const_mul (u5 ^ 2 + 2 * u6 * u7)
  have t24 := (hasG_mono 0 1 5).const_mul (2 * u5 * u7)
  have t25 := (hasG_mono 0 0 6).const_mul (u7 ^ 2)
  have s1 := t0.add t1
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
  refine s25.congr (fun x => by ring) ?_
  rw [mom_one, mom_two, mom_three, mom_four, mom_five, mom_six]
  ring

/-- Polar coordinates for a function that is homogeneous of degree six. -/
theorem polar {n : ℕ} [NeZero n] {f : Space n → ℝ}
    (hf : ∀ (r : ℝ) (x : Space n), f (r • x) = r ^ 6 * f x) :
    ∫ x, f x * wt x = (∫ s : Metric.sphere (0 : Space n) 1, f s ∂(volume : Measure _).toSphere) *
      ∫ t : Ioi (0 : ℝ), (t : ℝ) ^ 6 * exp (-(t : ℝ) ^ 2)
        ∂(Measure.volumeIoiPow (finrank ℝ (Space n) - 1)) := by
  let g : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) → ℝ := fun z =>
    f z.1 * ((z.2 : ℝ) ^ 6 * exp (-(z.2 : ℝ) ^ 2))
  have h1 : ∫ x, f x * wt x = ∫ x : ({(0 : Space n)}ᶜ : Set (Space n)), f x * wt (x : Space n)
      ∂((volume : Measure (Space n)).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun x : Space n => f x * wt x,
      restrict_compl_singleton]
  have h2 : ∀ x : ({(0 : Space n)}ᶜ : Set (Space n)),
      f x * wt (x : Space n) = g (homeomorphUnitSphereProd (Space n) x) := by
    intro x
    have hx : ‖(x : Space n)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [g, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [hf, wt]
    field_simp
  rw [h1]
  simp only [h2]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space n))
  rw [hmp.integral_comp (Homeomorph.measurableEmbedding _) g]
  exact integral_prod_mul (fun s : Metric.sphere (0 : Space n) 1 => f s)
    (fun t : Ioi (0 : ℝ) => (t : ℝ) ^ 6 * exp (-(t : ℝ) ^ 2))

/-- The mean over the sphere of a function that is homogeneous of degree six, as a quotient of
Gaussian integrals. -/
theorem mean_eq {n : ℕ} [NeZero n] {f : Space n → ℝ}
    (hf : ∀ (r : ℝ) (x : Space n), f (r • x) = r ^ 6 * f x) :
    (⨍ s : Metric.sphere (0 : Space n) 1, f s ∂(volume : Measure (Space n)).toSphere) *
      ∫ x : Space n, ‖x‖ ^ 6 * wt x = ∫ x, f x * wt x := by
  have h0 := polar (f := fun x : Space n => ‖x‖ ^ 6) fun r x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (Even.pow_nonneg ⟨3, rfl⟩ r)]
  have h1 := polar hf
  have hσ : (volume : Measure (Space n)).toSphere.real univ ≠ 0 := by
    rw [measureReal_ne_zero_iff]
    simpa using ⟨NeZero.ne n, (Metric.measure_ball_pos volume (0 : Space n) one_pos).ne'⟩
  have hsph : ∫ s : Metric.sphere (0 : Space n) 1, ‖(s : Space n)‖ ^ 6
      ∂(volume : Measure (Space n)).toSphere = (volume : Measure (Space n)).toSphere.real univ := by
    simp
  rw [h0, h1, hsph, average_eq, smul_eq_mul]
  field_simp

end HarmonicCubicFour
