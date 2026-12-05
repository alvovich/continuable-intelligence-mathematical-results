import HarmonicCubicFour.Extremal
import HarmonicCubicFour.Invariance3

set_option autoImplicit false

/-!
# Dimension three
-/

namespace HarmonicCubicFour

open MeasureTheory MvPolynomial Real

/-- A binary cubic that is bounded by `1` on the circle and equal to `1` at `(1, 0)` has no
monomial `x² y`. -/
theorem crit {u v w : ℝ} (H : ∀ x s : ℝ, x ^ 2 + s ^ 2 = 1 →
    x ^ 3 + u * (x ^ 2 * s) + v * (x * s ^ 2) + w * s ^ 3 ≤ 1) : u = 0 := by
  let g : ℝ → ℝ := fun θ => cos θ ^ 3 + u * (cos θ ^ 2 * sin θ) + v * (cos θ * sin θ ^ 2) +
    w * sin θ ^ 3
  have hc := hasDerivAt_cos 0
  have hs := hasDerivAt_sin 0
  have hd : HasDerivAt g u 0 := by
    have h := (((hc.pow 3).add (((hc.pow 2).mul hs).const_mul u)).add
      ((hc.mul (hs.pow 2)).const_mul v)).add ((hs.pow 3).const_mul w)
    refine h.congr_deriv ?_
    simp
  have hmax : IsLocalMax g 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have := H (cos θ) (sin θ) (by rw [add_comm]; exact sin_sq_add_cos_sq θ)
    simpa [g] using this
  exact hmax.hasDerivAt_eq_zero hd

/-- A linear isometry that maps the first basis vector to a given unit vector. -/
theorem exists_isometry {n : ℕ} [NeZero n] {e : Space n} (he : ‖e‖ = 1) :
    ∃ A : Space n ≃ₗᵢ[ℝ] Space n, A (EuclideanSpace.single 0 1) = e := by
  have hv : Orthonormal ℝ (({0} : Set (Fin n)).domRestrict fun _ : Fin n => e) := by
    constructor
    · intro i
      simpa using he
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, ?_⟩
  have := b.repr_symm_single 0
  rw [this]
  exact hb 0 rfl

/-- The normal form: a harmonic cubic with maximum `1` of its absolute value attained at the first
basis vector, with value `1`. -/
theorem normal_form {a : Fin 10 → ℝ} (hlap : laplacian (cubic a) = 0) (h0 : a 0 = 1)
    (H : ∀ x : Space 3, ‖x‖ = 1 → |val (cubic a) x| ≤ 1) :
    ∃ b κ c β : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = -(3 / 2) - 3 * (b * cos κ) ∧
      a 5 = -(3 / 2) + 3 * (b * cos κ) ∧ a 4 = -(6 * (b * sin κ)) ∧ a 6 = c * cos β ∧
      a 8 = -(3 * (c * cos β)) ∧ a 7 = 3 * (c * sin β) ∧ a 9 = -(c * sin β) ∧
      3 * b ^ 2 + 2 * c ^ 2 ≤ 1 ∧ (3 * b ^ 2 + 2 * c ^ 2 = 1 → b = 0 ∧ c ^ 2 = 1 / 2) := by
  -- the three linear relations
  rw [laplacian_cubic] at hlap
  have l0 : 6 * a 0 + 2 * a 3 + 2 * a 5 = 0 := by
    have := congrArg (eval ![1, 0, 0]) hlap
    simpa using this
  have l1 : 2 * a 1 + 6 * a 6 + 2 * a 8 = 0 := by
    have := congrArg (eval ![0, 1, 0]) hlap
    simpa using this
  have l2 : 2 * a 2 + 2 * a 7 + 6 * a 9 = 0 := by
    have := congrArg (eval ![0, 0, 1]) hlap
    simpa using this
  -- the bound in coordinates
  have B : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      a 0 * x ^ 3 + a 1 * (x ^ 2 * y) + a 2 * (x ^ 2 * z) + a 3 * (x * y ^ 2) +
        a 4 * (x * y * z) + a 5 * (x * z ^ 2) + a 6 * y ^ 3 + a 7 * (y ^ 2 * z) +
        a 8 * (y * z ^ 2) + a 9 * z ^ 3 ≤ 1 := by
    intro x y z hxyz
    have hn : ‖(WithLp.toLp 2 ![x, y, z] : Space 3)‖ = 1 := by
      have h := norm_sq_three (WithLp.toLp 2 ![x, y, z] : Space 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      rw [hxyz] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    have h := (abs_le.1 (H _ hn)).2
    rw [val_cubic] at h
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
  have a1 : a 1 = 0 := crit (v := a 3) (w := a 6) fun x s hxs => by
    have := B x s 0 (by linarith)
    rw [h0] at this
    linarith
  have a2 : a 2 = 0 := crit (v := a 5) (w := a 9) fun x s hxs => by
    have := B x 0 s (by linarith)
    rw [h0] at this
    linarith
  -- polar coordinates of the two forms on the equator
  let z : ℂ := ⟨-(a 3 + 3 / 2) / 3, -(a 4) / 6⟩
  let w : ℂ := ⟨a 6, -(a 9)⟩
  have zc : ‖z‖ * cos z.arg = -(a 3 + 3 / 2) / 3 := Complex.norm_mul_cos_arg z
  have zs : ‖z‖ * sin z.arg = -(a 4) / 6 := Complex.norm_mul_sin_arg z
  have wc : ‖w‖ * cos w.arg = a 6 := Complex.norm_mul_cos_arg w
  have ws : ‖w‖ * sin w.arg = -(a 9) := Complex.norm_mul_sin_arg w
  generalize hb : ‖z‖ = b at *
  generalize hκ : z.arg = κ at *
  generalize hc : ‖w‖ = c at *
  generalize hβ : w.arg = β at *
  have hb0 : 0 ≤ b := by rw [← hb]; exact norm_nonneg z
  have hc0 : 0 ≤ c := by rw [← hc]; exact norm_nonneg w
  have e3 : a 3 = -(3 / 2) - 3 * (b * cos κ) := by rw [zc]; ring
  have e4 : a 4 = -(6 * (b * sin κ)) := by rw [zs]; ring
  have e5 : a 5 = -(3 / 2) + 3 * (b * cos κ) := by rw [zc]; linarith
  have e6 : a 6 = c * cos β := wc.symm
  have e9 : a 9 = -(c * sin β) := by rw [ws]; ring
  have e8 : a 8 = -(3 * (c * cos β)) := by linarith
  have e7 : a 7 = 3 * (c * sin β) := by linarith
  -- the meridians
  have mer : ∀ φ x s : ℝ, x ^ 2 + s ^ 2 = 1 →
      x ^ 3 - 3 * (1 / 2 + b * cos (2 * φ - κ)) * x * s ^ 2 + c * cos (3 * φ - β) * s ^ 3 ≤ 1 := by
    intro φ x s hxs
    have hcs := sin_sq_add_cos_sq φ
    have h := B x (s * cos φ) (s * sin φ) (by linear_combination hxs + s ^ 2 * hcs)
    refine le_trans (le_of_eq ?_) h
    rw [h0, a1, a2, e3, e4, e5, e6, e7, e8, e9, cos_sub, cos_sub, cos_two_mul, sin_two_mul,
      cos_three_mul, sin_three_mul]
    linear_combination (3 / 2 * x * s ^ 2 - 3 * x * s ^ 2 * (b * cos κ) +
      3 * cos φ * s ^ 3 * (c * cos β) - 3 * sin φ * s ^ 3 * (c * sin β)) * hcs
  have hb2 : b ≤ 1 / 2 := by
    have h3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
    have h := mer (κ / 2) (-(1 / 2)) (√3 / 2) (by linear_combination h3 / 4)
    have h' := mer (κ / 2) (-(1 / 2)) (-(√3 / 2)) (by linear_combination h3 / 4)
    rw [show 2 * (κ / 2) - κ = 0 by ring, cos_zero] at h h'
    have e1 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, h3]; norm_num
    have e2 : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, e1]
    have e3' : (-(√3 / 2)) ^ 3 = -(√3 / 2) ^ 3 := by ring
    rw [e1] at h
    rw [e2, e3'] at h'
    linarith
  obtain ⟨r1, r2⟩ := extremal (κ := κ) (β := β) (c := c) hb0 hb2 fun φ => by
    have hq : -(1 / 2) < 1 / 2 + b * cos (2 * φ - κ) := by
      nlinarith [neg_one_le_cos (2 * φ - κ)]
    exact meridian hq (mer φ)
  exact ⟨b, κ, c, β, hb0, hc0, a1, a2, e3, e5, e4, e6, e8, e7, e9, r1, r2⟩

/-- The mean of the square of a normal form. -/
theorem meanSq_normal {a : Fin 10 → ℝ} {b κ c β : ℝ} (h0 : a 0 = 1) (h1 : a 1 = 0) (h2 : a 2 = 0)
    (h3 : a 3 = -(3 / 2) - 3 * (b * cos κ)) (h5 : a 5 = -(3 / 2) + 3 * (b * cos κ))
    (h4 : a 4 = -(6 * (b * sin κ))) (h6 : a 6 = c * cos β) (h8 : a 8 = -(3 * (c * cos β)))
    (h7 : a 7 = 3 * (c * sin β)) (h9 : a 9 = -(c * sin β)) (hp : (cubic a).IsHomogeneous 3) :
    meanSq (cubic a) = (15 + 36 * b ^ 2 + 24 * c ^ 2) / 105 := by
  refine meanSq_of_hasG hp ?_
  refine (hasG_sq (a 0) (a 3) (a 5) (a 4) (a 6) (a 8) (a 7) (a 9)).congr (fun x => ?_) ?_
  · rw [val_cubic, h1, h2]; ring
  · rw [h0, h3, h5, h4, h6, h8, h7, h9]
    have hκ := sin_sq_add_cos_sq κ
    have hβ := sin_sq_add_cos_sq β
    linear_combination (-(36 * b ^ 2)) * (mom 0 ^ 3 / 8) * hκ -
      24 * c ^ 2 * (mom 0 ^ 3 / 8) * hβ

/-- Every nonzero harmonic cubic is, up to a factor and a rotation, a normal form. -/
theorem exists_normal {p : MvPolynomial (Fin 3) ℝ} (hp0 : p ≠ 0) (hp : IsHarmonicCubic p) :
    ∃ (m : ℝ) (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (a : Fin 10 → ℝ), m ≠ 0 ∧
      (∀ x, val p (A x) = m * val (cubic a) x) ∧ IsHarmonicCubic (cubic a) ∧ a 0 = 1 ∧
      ∀ x : Space 3, ‖x‖ = 1 → |val (cubic a) x| ≤ 1 := by
  obtain ⟨e, he, hm⟩ := exists_eq_supNorm p
  have hm0 : val p e ≠ 0 := by
    intro h
    rw [h, abs_zero] at hm
    refine hp0 (eq_zero_of_val fun x => ?_)
    rcases eq_or_ne x 0 with rfl | hx
    · have := val_smul hp.1 0 (0 : Space 3)
      simpa using this
    · have hu : ‖(‖x‖⁻¹ • x)‖ = 1 := norm_smul_inv_norm hx
      have h1 := le_supNorm p hu
      rw [← hm] at h1
      have h2 : val p (‖x‖⁻¹ • x) = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
      rw [val_smul hp.1] at h2
      exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  obtain ⟨A, hA⟩ := exists_isometry he
  have hq := isHarmonicCubic_change A hp
  obtain ⟨a, ha⟩ := exists_cubic hq.1
  have hval : ∀ x, val p (A x) = val (cubic a) x := fun x => by rw [← val_change, ha]
  have ha0 : a 0 = val p e := by
    have := hval (EuclideanSpace.single 0 1)
    rw [hA, val_cubic] at this
    simpa using this.symm
  have hscale : ∀ x, val (cubic (fun i => (val p e)⁻¹ * a i)) x =
      (val p e)⁻¹ * val (cubic a) x := fun x => by
    rw [val_cubic, val_cubic]; ring
  have hcub : cubic (fun i => (val p e)⁻¹ * a i) = C (val p e)⁻¹ * cubic a := by
    simp only [cubic, C_mul]; ring
  refine ⟨val p e, A, fun i => (val p e)⁻¹ * a i, hm0, fun x => ?_, ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
  · rw [hscale, hval, mul_inv_cancel_left₀ hm0]
  · rw [hcub, ← ha]
    simpa using (isHomogeneous_C (Fin 3) (val p e)⁻¹).mul hq.1
  · have : laplacian (cubic a) = 0 := by rw [← ha]; exact hq.2
    rw [laplacian_cubic] at this
    rw [laplacian_cubic]
    have h2 := congrArg (fun q => C (val p e)⁻¹ * q) this
    simp only [mul_zero] at h2
    rw [← h2]
    simp only [C_add, C_mul]
    ring
  · change (val p e)⁻¹ * a 0 = 1
    rw [ha0, inv_mul_cancel₀ hm0]
  · rw [hscale, ← hval, abs_mul, abs_inv]
    have h1 := le_supNorm p (x := A x) (by rw [A.norm_map, hx])
    rw [← hm] at h1
    rw [inv_mul_le_one₀ (abs_pos.2 hm0)]
    exact h1

/-- The sup norm of a normal form. -/
theorem supNorm_normal {a : Fin 10 → ℝ} (h0 : a 0 = 1)
    (H : ∀ x : Space 3, ‖x‖ = 1 → |val (cubic a) x| ≤ 1) : supNorm (cubic a) = 1 := by
  refine le_antisymm (supNorm_le H) ?_
  have h := le_supNorm (cubic a) (x := EuclideanSpace.single 0 1) (by simp)
  have h1 : val (cubic a) (EuclideanSpace.single 0 1) = 1 := by
    rw [val_cubic, h0]
    simp
  rwa [h1, abs_one] at h

/-- The form with the threefold axis is the product of three linear forms along an orthonormal
basis. -/
theorem exists_product (β : ℝ) : ∃ B : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ x : Space 3,
    x 0 ^ 3 - 3 / 2 * x 0 * (x 1 ^ 2 + x 2 ^ 2) + √2 / 2 * (cos β * (x 1 ^ 3 - 3 * x 1 * x 2 ^ 2) +
      sin β * (3 * x 1 ^ 2 * x 2 - x 2 ^ 3)) = 3 * √3 * val prodForm (B x) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  set C := cos (β / 3) with hC
  set S := sin (β / 3) with hS
  have hcs : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
  have hcβ : cos β = 4 * C ^ 3 - 3 * C := by rw [hC, ← cos_three_mul]; congr 1; ring
  have hsβ : sin β = 3 * S - 4 * S ^ 3 := by rw [hS, ← sin_three_mul]; congr 1; ring
  let w : Fin 3 → Space 3 := ![WithLp.toLp 2 ![1 / √3, √2 / √3 * C, √2 / √3 * S],
    WithLp.toLp 2 ![1 / √3, √2 / √3 * (-C / 2 - √3 / 2 * S), √2 / √3 * (-S / 2 + √3 / 2 * C)],
    WithLp.toLp 2 ![1 / √3, √2 / √3 * (-C / 2 + √3 / 2 * S), √2 / √3 * (-S / 2 - √3 / 2 * C)]]
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hi : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, h3]; norm_num
    have hj : (√2 / √3) ^ 2 = 2 / 3 := by rw [div_pow, h3, h2]
    fin_cases i <;> fin_cases j <;>
      simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, RCLike.inner_apply,
        conj_trivial, if_true, Fin.isValue, reduceIte, Fin.reduceEq]
    · linear_combination hi + (C ^ 2 + S ^ 2) * hj + 2 / 3 * hcs
    · linear_combination hi - 1 / 2 * (C ^ 2 + S ^ 2) * hj - 1 / 3 * hcs
    · linear_combination hi - 1 / 2 * (C ^ 2 + S ^ 2) * hj - 1 / 3 * hcs
    · linear_combination hi - 1 / 2 * (C ^ 2 + S ^ 2) * hj - 1 / 3 * hcs
    · linear_combination hi + 1 / 4 * (1 + √3 ^ 2) * (C ^ 2 + S ^ 2) * hj +
        1 / 6 * (1 + √3 ^ 2) * hcs + 1 / 6 * h3
    · linear_combination hi + 1 / 4 * (1 - √3 ^ 2) * (C ^ 2 + S ^ 2) * hj +
        1 / 6 * (1 - √3 ^ 2) * hcs - 1 / 6 * h3
    · linear_combination hi - 1 / 2 * (C ^ 2 + S ^ 2) * hj - 1 / 3 * hcs
    · linear_combination hi + 1 / 4 * (1 - √3 ^ 2) * (C ^ 2 + S ^ 2) * hj +
        1 / 6 * (1 - √3 ^ 2) * hcs - 1 / 6 * h3
    · linear_combination hi + 1 / 4 * (1 + √3 ^ 2) * (C ^ 2 + S ^ 2) * hj +
        1 / 6 * (1 + √3 ^ 2) * hcs + 1 / 6 * h3
  have hv : Orthonormal ℝ ((Set.univ : Set (Fin 3)).domRestrict w) :=
    hw.comp (fun i : (Set.univ : Set (Fin 3)) => (i : Fin 3)) Subtype.val_injective
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbw : ∀ i, b i = w i := fun i => hb i (Set.mem_univ i)
  refine ⟨b.repr, fun x => ?_⟩
  have hr : ∀ i, b.repr x i = w i 0 * x 0 + w i 1 * x 1 + w i 2 * x 2 := fun i => by
    rw [b.repr_apply_apply, hbw, PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  rw [val_prodForm, hr, hr, hr, hcβ, hsβ]
  simp only [w, Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hu : √2 / √3 = √2 * (1 / √3) := by ring
  have hi3 : 3 * √3 * (1 / √3) ^ 3 = 1 := by
    have : 3 * √3 * (1 / √3) ^ 3 = 3 / √3 ^ 2 := by field_simp
    rw [this, h3]; norm_num
  rw [hu]
  generalize 1 / √3 = u at *
  generalize x 0 = p at *
  generalize x 1 = q at *
  generalize x 2 = r at *
  have e1 : (p + √2 * (C * q + S * r)) * (p + √2 * ((-C / 2 - √3 / 2 * S) * q +
        (-S / 2 + √3 / 2 * C) * r)) * (p + √2 * ((-C / 2 + √3 / 2 * S) * q +
        (-S / 2 - √3 / 2 * C) * r)) =
      p ^ 3 - 3 / 4 * p * ((√2 * (C * q + S * r)) ^ 2 + (√2 * (-S * q + C * r)) ^ 2) +
        1 / 4 * ((√2 * (C * q + S * r)) ^ 3 -
          3 * (√2 * (C * q + S * r)) * (√2 * (-S * q + C * r)) ^ 2) := by
    linear_combination (-(p + √2 * (C * q + S * r)) * (√2 * (-S * q + C * r)) ^ 2 / 4) * h3
  have e3 : (√2 * (C * q + S * r)) ^ 2 + (√2 * (-S * q + C * r)) ^ 2 = 2 * (q ^ 2 + r ^ 2) := by
    linear_combination (C ^ 2 + S ^ 2) * (q ^ 2 + r ^ 2) * h2 + 2 * (q ^ 2 + r ^ 2) * hcs
  have e4 : (√2 * (C * q + S * r)) ^ 3 - 3 * (√2 * (C * q + S * r)) * (√2 * (-S * q + C * r)) ^ 2 =
      2 * √2 * ((4 * C ^ 3 - 3 * C) * (q ^ 3 - 3 * q * r ^ 2) +
        (3 * S - 4 * S ^ 3) * (3 * q ^ 2 * r - r ^ 3)) := by
    linear_combination √2 * ((C ^ 3 - 3 * C * S ^ 2) * (q ^ 3 - 3 * q * r ^ 2) +
      (3 * C ^ 2 * S - S ^ 3) * (3 * q ^ 2 * r - r ^ 3)) * h2 +
      2 * √2 * (-(3 * C) * (q ^ 3 - 3 * q * r ^ 2) + 3 * S * (3 * q ^ 2 * r - r ^ 3)) * hcs
  rw [e3, e4] at e1
  linear_combination (-1 : ℝ) * e1 - (p + √2 * (C * q + S * r)) * (p + √2 * ((-C / 2 - √3 / 2 * S) *
    q + (-S / 2 + √3 / 2 * C) * r)) * (p + √2 * ((-C / 2 + √3 / 2 * S) * q +
    (-S / 2 - √3 / 2 * C) * r)) * hi3

/-- In dimension three the smallest Chebyshev ratio of a harmonic cubic form is `35 / 9`, attained
exactly on the orbit of `x₁ x₂ x₃`. -/
theorem three : IsSmallestRatio 3 (35 / 9) (X 0 * X 1 * X 2) := by
  have bound : ∀ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 → IsHarmonicCubic p → 35 / 9 ≤ ratio p ∧
      (ratio p = 35 / 9 → ∃ c : ℝ, c ≠ 0 ∧ ∃ A : Space 3 ≃ₗᵢ[ℝ] Space 3,
        ∀ x, val p x = c * val prodForm (A x)) := by
    intro p hp0 hp
    obtain ⟨m, A, a, hm, hval, ha, h0, H⟩ := exists_normal hp0 hp
    obtain ⟨b, κ, c, β, hb, hc, h1, h2, h3, h5, h4, h6, h8, h7, h9, hle, heq⟩ :=
      normal_form ha.2 h0 H
    have hval' : ∀ x, val p x = m * val (cubic a) (A.symm x) := fun x => by
      rw [← hval, A.apply_symm_apply]
    have hr : ratio p = 1 / ((15 + 36 * b ^ 2 + 24 * c ^ 2) / 105) := by
      rw [ratio_of_val hp.1 ha.1 hm A.symm hval', ratio, supNorm_normal h0 H,
        meanSq_normal h0 h1 h2 h3 h5 h4 h6 h8 h7 h9 ha.1, one_pow]
    have hpos : 0 < (15 + 36 * b ^ 2 + 24 * c ^ 2) / 105 := by positivity
    rw [hr]
    refine ⟨?_, fun h => ?_⟩
    · rw [le_div_iff₀ hpos]
      linarith
    · rw [div_eq_iff hpos.ne'] at h
      obtain ⟨hb0, hc2⟩ := heq (by linarith)
      have hcv : c = √2 / 2 := by
        have h22 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
        have : c ^ 2 = (√2 / 2) ^ 2 := by rw [hc2, div_pow, h22]; norm_num
        exact (pow_left_inj₀ hc (by positivity) two_ne_zero).1 this
      obtain ⟨B, hB⟩ := exists_product β
      refine ⟨m * (3 * √3), by positivity, A.symm.trans B, fun x => ?_⟩
      rw [hval', LinearIsometryEquiv.trans_apply, mul_assoc, ← hB]
      rw [val_cubic, h0, h1, h2, h3, h5, h4, h6, h8, h7, h9, hb0, hcv]
      ring
  refine ⟨⟨⟨prodForm, prodForm_ne_zero, isHarmonicCubic_prodForm, ratio_prodForm⟩, ?_⟩,
    fun p hp0 hp => ⟨(bound p hp0 hp).2, ?_⟩⟩
  · rintro R ⟨p, hp0, hp, rfl⟩
    exact (bound p hp0 hp).1
  · rintro ⟨c, hc, A, h⟩
    rw [ratio_of_val hp.1 isHarmonicCubic_prodForm.1 hc A h, ratio_prodForm]

end HarmonicCubicFour
