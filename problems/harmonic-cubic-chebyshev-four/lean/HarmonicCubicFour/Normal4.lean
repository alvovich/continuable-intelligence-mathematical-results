import HarmonicCubicFour.Capture

set_option autoImplicit false

/-!
# The normal form at a maximum of the overlap
-/

namespace HarmonicCubicFour

open MvPolynomial Real

theorem ent_columns {n : ℕ} (B : Space n ≃ₗᵢ[ℝ] Space n) (i j : Fin n) :
    ∑ k, ent B k i * ent B k j = if i = j then 1 else 0 := by
  have h := B.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply] at h
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by simp [ent, mul_comm]

/-- The overlap has a maximum over the orthogonal group. -/
theorem exists_max (p : MvPolynomial (Fin 4) ℝ) : ∃ A, ∀ B, ovp p B ≤ ovp p A := by
  let K : Set (Fin 4 → Fin 4 → ℝ) :=
    {M | ∀ i j, ∑ k, M i k * M j k = if i = j then (1 : ℝ) else 0}
  let f : (Fin 4 → Fin 4 → ℝ) → ℝ := fun M =>
    ov fun v => val p (WithLp.toLp 2 fun k => ∑ i, ptx v i * M i k)
  have hclosed : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) continuous_const
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → Fin 4 → ℝ)) (r := 1)).subset ?_
    intro M hM
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have h1 := hM i i
    rw [if_pos rfl] at h1
    have h2 := Finset.single_le_sum (f := fun k => M i k * M i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [h1] at h2
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, pow_two]
    exact h2
  have hcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : K.Nonempty := ⟨fun i k => if i = k then 1 else 0, fun i j => by
    simp⟩
  have hcont : Continuous f := by
    have hv := continuous_val p
    simp only [f, ov]
    refine Continuous.div_const (continuous_finsetSum _ fun j _ => hv.comp ?_) _
    refine (PiLp.continuous_toLp 2 _).comp ?_
    fun_prop
  obtain ⟨M, hM, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨A, hA⟩ := exists_iso M hM
  refine ⟨A, fun B => ?_⟩
  have h1 : ovp p A = f M := by
    rw [ovp]
    congr 1
    ext v
    congr 1
    ext k
    exact hA _ _
  have h2 : ovp p B = f fun i k => ent B k i := by
    rw [ovp]
    congr 1
    ext v
    congr 1
    ext k
    rw [apply_eq_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]
  exact hmax (ent_columns B)

/-- The coordinates of the planes. -/
noncomputable def coordE : Space 4 ≃ₗ[ℝ] ℂ × ℂ where
  toFun x := (zc x, oc x)
  invFun := ptx
  left_inv := ptx_coords
  right_inv v := Prod.ext (zc_ptx v) (oc_ptx v)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · simp only [zc, PiLp.add_apply, Complex.ofReal_add, Prod.mk_add_mk]
      ring
    · simp only [oc, PiLp.add_apply, Complex.ofReal_add, Prod.mk_add_mk]
      ring
  map_smul' r x := by
    refine Prod.ext ?_ ?_
    · simp only [zc, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Prod.smul_mk,
        Complex.real_smul, RingHom.id_apply]
      ring
    · simp only [oc, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Prod.smul_mk,
        Complex.real_smul, RingHom.id_apply]
      ring

/-- The isometry of the Euclidean space given by an isometry of the pairs. -/
theorem exists_of_isom {f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ} (hf : Isom f) :
    ∃ B : Space 4 ≃ₗᵢ[ℝ] Space 4, ∀ v, B (ptx v) = ptx (f v) := by
  let L : Space 4 →ₗ[ℝ] Space 4 := (coordE.symm.toLinearMap.comp f).comp coordE.toLinearMap
  have hL : ∀ x, L x = ptx (f (zc x, oc x)) := fun x => rfl
  have hn : ∀ x, ‖L x‖ = ‖x‖ := fun x => by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hL, norm_ptx, hf]
    conv_rhs => rw [← ptx_coords x]
    rw [norm_ptx]
  refine ⟨(⟨L, hn⟩ : Space 4 →ₗᵢ[ℝ] Space 4).toLinearIsometryEquiv rfl, fun v => ?_⟩
  change L (ptx v) = _
  rw [hL, zc_ptx, oc_ptx]

/-- The derivative of a cubic along a curve. -/
def dqv (b : Fin 20 → ℝ) (x y z u x' y' z' u' : ℝ) : ℝ :=
  b 0 * (3 * x ^ 2 * x') + b 1 * (2 * x * y * x' + x ^ 2 * y') +
    b 2 * (2 * x * z * x' + x ^ 2 * z') + b 3 * (2 * x * u * x' + x ^ 2 * u') +
    b 4 * (y ^ 2 * x' + 2 * x * y * y') + b 5 * (y * z * x' + x * z * y' + x * y * z') +
    b 6 * (y * u * x' + x * u * y' + x * y * u') + b 7 * (z ^ 2 * x' + 2 * x * z * z') +
    b 8 * (z * u * x' + x * u * z' + x * z * u') + b 9 * (u ^ 2 * x' + 2 * x * u * u') +
    b 10 * (3 * y ^ 2 * y') + b 11 * (2 * y * z * y' + y ^ 2 * z') +
    b 12 * (2 * y * u * y' + y ^ 2 * u') + b 13 * (z ^ 2 * y' + 2 * y * z * z') +
    b 14 * (z * u * y' + y * u * z' + y * z * u') + b 15 * (u ^ 2 * y' + 2 * y * u * u') +
    b 16 * (3 * z ^ 2 * z') + b 17 * (2 * z * u * z' + z ^ 2 * u') +
    b 18 * (u ^ 2 * z' + 2 * z * u * u') + b 19 * (3 * u ^ 2 * u')

theorem hasDerivAt_qv (b : Fin 20 → ℝ) {x y z u : ℝ → ℝ} {x' y' z' u' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t)
    (hu : HasDerivAt u u' t) : HasDerivAt (fun s => qv b (x s) (y s) (z s) (u s))
      (dqv b (x t) (y t) (z t) (u t) x' y' z' u') t := by
  have t0 := (hx.fun_pow 3).const_mul (b 0)
  have t1 := ((hx.fun_pow 2).fun_mul hy).const_mul (b 1)
  have t2 := ((hx.fun_pow 2).fun_mul hz).const_mul (b 2)
  have t3 := ((hx.fun_pow 2).fun_mul hu).const_mul (b 3)
  have t4 := (hx.fun_mul (hy.fun_pow 2)).const_mul (b 4)
  have t5 := ((hx.fun_mul hy).fun_mul hz).const_mul (b 5)
  have t6 := ((hx.fun_mul hy).fun_mul hu).const_mul (b 6)
  have t7 := (hx.fun_mul (hz.fun_pow 2)).const_mul (b 7)
  have t8 := ((hx.fun_mul hz).fun_mul hu).const_mul (b 8)
  have t9 := (hx.fun_mul (hu.fun_pow 2)).const_mul (b 9)
  have t10 := (hy.fun_pow 3).const_mul (b 10)
  have t11 := ((hy.fun_pow 2).fun_mul hz).const_mul (b 11)
  have t12 := ((hy.fun_pow 2).fun_mul hu).const_mul (b 12)
  have t13 := (hy.fun_mul (hz.fun_pow 2)).const_mul (b 13)
  have t14 := ((hy.fun_mul hz).fun_mul hu).const_mul (b 14)
  have t15 := (hy.fun_mul (hu.fun_pow 2)).const_mul (b 15)
  have t16 := (hz.fun_pow 3).const_mul (b 16)
  have t17 := ((hz.fun_pow 2).fun_mul hu).const_mul (b 17)
  have t18 := (hz.fun_mul (hu.fun_pow 2)).const_mul (b 18)
  have t19 := (hu.fun_pow 3).const_mul (b 19)
  have s0 := t0
  have s1 := s0.fun_add t1
  have s2 := s1.fun_add t2
  have s3 := s2.fun_add t3
  have s4 := s3.fun_add t4
  have s5 := s4.fun_add t5
  have s6 := s5.fun_add t6
  have s7 := s6.fun_add t7
  have s8 := s7.fun_add t8
  have s9 := s8.fun_add t9
  have s10 := s9.fun_add t10
  have s11 := s10.fun_add t11
  have s12 := s11.fun_add t12
  have s13 := s12.fun_add t13
  have s14 := s13.fun_add t14
  have s15 := s14.fun_add t15
  have s16 := s15.fun_add t16
  have s17 := s16.fun_add t17
  have s18 := s17.fun_add t18
  have s19 := s18.fun_add t19
  refine s19.congr_deriv ?_
  simp only [dqv, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The overlap is maximal at the identity. -/
def MaxAt (b : Fin 20 → ℝ) : Prop := ∀ f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ, Isom f →
  ov (fun v => qv b (f v).1.re (f v).1.im (f v).2.re (f v).2.im) ≤
    ov fun v => qv b v.1.re v.1.im v.2.re v.2.im

/-- The derivative of the overlap along a one-parameter family of isometries. -/
theorem MaxAt.crit {b : Fin 20 → ℝ} (hb : MaxAt b) (P N Z : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
    (h1 : ∀ v, P v + Z v = v)
    (hI : ∀ c s : ℝ, s ^ 2 + c ^ 2 = 1 → Isom (c • P + s • N + Z)) :
    ov (fun v => dqv b v.1.re v.1.im v.2.re v.2.im (N v).1.re (N v).1.im (N v).2.re (N v).2.im) =
      0 := by
  let g : ℝ → ℝ := fun θ => ov fun v => qv b
    (cos θ * (P v).1.re + sin θ * (N v).1.re + (Z v).1.re)
    (cos θ * (P v).1.im + sin θ * (N v).1.im + (Z v).1.im)
    (cos θ * (P v).2.re + sin θ * (N v).2.re + (Z v).2.re)
    (cos θ * (P v).2.im + sin θ * (N v).2.im + (Z v).2.im)
  have e1 : ∀ v, (P v).1.re + (Z v).1.re = v.1.re := fun v =>
    congrArg (fun w : ℂ × ℂ => w.1.re) (h1 v)
  have e2 : ∀ v, (P v).1.im + (Z v).1.im = v.1.im := fun v =>
    congrArg (fun w : ℂ × ℂ => w.1.im) (h1 v)
  have e3 : ∀ v, (P v).2.re + (Z v).2.re = v.2.re := fun v =>
    congrArg (fun w : ℂ × ℂ => w.2.re) (h1 v)
  have e4 : ∀ v, (P v).2.im + (Z v).2.im = v.2.im := fun v =>
    congrArg (fun w : ℂ × ℂ => w.2.im) (h1 v)
  have hd : ∀ p n z : ℝ, HasDerivAt (fun θ => cos θ * p + sin θ * n + z) n 0 := fun p n z => by
    have h := (((hasDerivAt_cos 0).mul_const p).fun_add
      ((hasDerivAt_sin 0).mul_const n)).add_const z
    refine h.congr_deriv ?_
    simp
  have hder : HasDerivAt g (ov fun v => dqv b v.1.re v.1.im v.2.re v.2.im (N v).1.re (N v).1.im
      (N v).2.re (N v).2.im) 0 := by
    refine HasDerivAt.div_const (HasDerivAt.fun_sum fun j _ => ?_) _
    have h := hasDerivAt_qv b (hd (P (pt j)).1.re (N (pt j)).1.re (Z (pt j)).1.re)
      (hd (P (pt j)).1.im (N (pt j)).1.im (Z (pt j)).1.im)
      (hd (P (pt j)).2.re (N (pt j)).2.re (Z (pt j)).2.re)
      (hd (P (pt j)).2.im (N (pt j)).2.im (Z (pt j)).2.im)
    simpa only [cos_zero, sin_zero, one_mul, zero_mul, add_zero, e1, e2, e3, e4] using h
  have hmax : IsLocalMax g 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have h := hb _ (hI (cos θ) (sin θ) (sin_sq_add_cos_sq θ))
    simp only [g, cos_zero, sin_zero, one_mul, zero_mul, add_zero, e1, e2, e3, e4]
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
  exact hmax.hasDerivAt_eq_zero hder

/-- A linear map in coordinates. -/
noncomputable def lin4 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ where
  toFun v := (⟨M 0 0 * v.1.re + M 0 1 * v.1.im + M 0 2 * v.2.re + M 0 3 * v.2.im,
      M 1 0 * v.1.re + M 1 1 * v.1.im + M 1 2 * v.2.re + M 1 3 * v.2.im⟩,
    ⟨M 2 0 * v.1.re + M 2 1 * v.1.im + M 2 2 * v.2.re + M 2 3 * v.2.im,
      M 3 0 * v.1.re + M 3 1 * v.1.im + M 3 2 * v.2.re + M 3 3 * v.2.im⟩)
  map_add' v w := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im] <;> ring
  map_smul' r v := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        RingHom.id_apply] <;> ring

theorem MaxAt.rel01 {b : Fin 20 → ℝ} (hb : MaxAt b) : b 3 + b 5 - b 12 = 0 := by
  have hq := hh_sq
  have H := hb.crit (lin4 !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0])
    (lin4 !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0])
    (lin4 !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
    (fun v => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lin4])
    (fun c s hcs v => by
      simp only [lin4, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      linear_combination (2 * v.1.re ^ 2 + 2 * v.1.im ^ 2) * hcs)
  simp only [ov_sum, lin4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, dqv] at H
  linear_combination 2 * H - (2 * b 3 - 2 * b 12) * hq

theorem MaxAt.rel02 {b : Fin 20 → ℝ} (hb : MaxAt b) : -3 * b 0 + b 4 + 4 * b 7 - 2 * b 14 = 0 := by
  have hq := hh_sq
  have H := hb.crit (lin4 !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0])
    (lin4 !![0, 0, -hh, 0; 0, 0, 0, 0; 2 * hh, 0, 0, 0; 0, 0, 0, 0])
    (lin4 !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1])
    (fun v => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lin4])
    (fun c s hcs v => by
      simp only [lin4, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      linear_combination (2 * v.1.re ^ 2 + v.2.re ^ 2) * hcs + (4 * s ^ 2 * v.1.re ^ 2 + 2 *
          s ^ 2 * v.2.re ^ 2) * hq)
  simp only [ov_sum, lin4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, dqv] at H
  linear_combination 8 * hh * H - (-6 * b 0 - 8 * b 14 * hh ^ 2 - 4 * b 14 + 2 * b 4 + 8 * b 7) * hq

theorem MaxAt.rel03 {b : Fin 20 → ℝ} (hb : MaxAt b) : b 1 + b 8 - 2 * b 15 = 0 := by
  have hq := hh_sq
  have H := hb.crit (lin4 !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1])
    (lin4 !![0, 0, 0, -hh; 0, 0, 0, 0; 0, 0, 0, 0; 2 * hh, 0, 0, 0])
    (lin4 !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0])
    (fun v => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lin4])
    (fun c s hcs v => by
      simp only [lin4, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      linear_combination (2 * v.1.re ^ 2 + v.2.im ^ 2) * hcs + (4 * s ^ 2 * v.1.re ^ 2 + 2 *
          s ^ 2 * v.2.im ^ 2) * hq)
  simp only [ov_sum, lin4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, dqv] at H
  linear_combination 4 * hh * H - (4 * b 1 * hh ^ 2 + 2 * b 1 - 8 * b 15 * hh ^ 2 - 4 * b 15 +
      2 * b 8) * hq

theorem MaxAt.rel12 {b : Fin 20 → ℝ} (hb : MaxAt b) : -b 1 - 2 * b 8 + 3 * b 10 - 4 * b 13 = 0 := by
  have hq := hh_sq
  have H := hb.crit (lin4 !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0])
    (lin4 !![0, 0, 0, 0; 0, 0, -hh, 0; 0, 2 * hh, 0, 0; 0, 0, 0, 0])
    (lin4 !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1])
    (fun v => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lin4])
    (fun c s hcs v => by
      simp only [lin4, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      linear_combination (2 * v.1.im ^ 2 + v.2.re ^ 2) * hcs + (4 * s ^ 2 * v.1.im ^ 2 + 2 *
          s ^ 2 * v.2.re ^ 2) * hq)
  simp only [ov_sum, lin4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, dqv] at H
  linear_combination 8 * hh * H - (-2 * b 1 + 6 * b 10 - 8 * b 13 - 8 * b 8 * hh ^ 2 - 4 * b 8) * hq

theorem MaxAt.rel13 {b : Fin 20 → ℝ} (hb : MaxAt b) : b 4 - 2 * b 9 - b 14 = 0 := by
  have hq := hh_sq
  have H := hb.crit (lin4 !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1])
    (lin4 !![0, 0, 0, 0; 0, 0, 0, -hh; 0, 0, 0, 0; 0, 2 * hh, 0, 0])
    (lin4 !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0])
    (fun v => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lin4])
    (fun c s hcs v => by
      simp only [lin4, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      linear_combination (2 * v.1.im ^ 2 + v.2.im ^ 2) * hcs + (4 * s ^ 2 * v.1.im ^ 2 + 2 *
          s ^ 2 * v.2.im ^ 2) * hq)
  simp only [ov_sum, lin4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, dqv] at H
  linear_combination 4 * hh * H - (-2 * b 14 + 4 * b 4 * hh ^ 2 + 2 * b 4 - 8 * b 9 * hh ^ 2 -
      4 * b 9) * hq

/-- The coefficients of the normal form. -/
noncomputable def cubCoef (w : ℝ) (c : ℕ → ℂ) : Fin 20 → ℝ :=
  ![4 / 7 * (c 3).re, -(12 / 7) * (c 3).im, 4 / 3 * (c 2).re + (c 4).re + w,
    4 / 3 * (c 2).im + (c 4).im, -(12 / 7) * (c 3).re, -2 * (c 4).im, 2 * (c 4).re - 2 * w,
    3 / 7 * (c 3).re + (c 5).re, 6 / 7 * (c 3).im + 2 * (c 5).im, -(3 / 7) * (c 3).re - (c 5).re,
    4 / 7 * (c 3).im, 4 / 3 * (c 2).re - (c 4).re - w, 4 / 3 * (c 2).im - (c 4).im,
    3 / 7 * (c 3).im - (c 5).im, -(6 / 7) * (c 3).re + 2 * (c 5).re,
    -(3 / 7) * (c 3).im + (c 5).im, -(1 / 3) * (c 2).re + (c 6).re,
    -(1 / 3) * (c 2).im + 3 * (c 6).im, -(1 / 3) * (c 2).re - 3 * (c 6).re,
    -(1 / 3) * (c 2).im - (c 6).im]

theorem cub_eq_qv (w : ℝ) (c : ℕ → ℂ) (z o : ℂ) :
    cub w c z o = qv (cubCoef w c) z.re z.im o.re o.im := by
  simp only [cub, qv, cubCoef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, pow_succ, pow_zero,
    one_mul]
  ring

/-- The coefficients in the orthonormal coordinates. -/
noncomputable def scl (b : Fin 20 → ℝ) : Fin 20 → ℝ :=
  ![b 0 * sz ^ 3, b 1 * sz ^ 3, b 2 * sz ^ 2 * so, b 3 * sz ^ 2 * so, b 4 * sz ^ 3,
    b 5 * sz ^ 2 * so, b 6 * sz ^ 2 * so, b 7 * sz * so ^ 2, b 8 * sz * so ^ 2, b 9 * sz * so ^ 2,
    b 10 * sz ^ 3, b 11 * sz ^ 2 * so, b 12 * sz ^ 2 * so, b 13 * sz * so ^ 2, b 14 * sz * so ^ 2,
    b 15 * sz * so ^ 2, b 16 * so ^ 3, b 17 * so ^ 3, b 18 * so ^ 3, b 19 * so ^ 3]

theorem val_scl (b : Fin 20 → ℝ) (x : Space 4) :
    val (quart (scl b)) x = qv b (zc x).re (zc x).im (oc x).re (oc x).im := by
  rw [val_quart, zc_re, zc_im, oc_re, oc_im]
  simp only [qv, scl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-- A part of the mean square. -/
def msqA (b : Fin 20 → ℝ) : ℝ :=
  15 * b 0 ^ 2 + 6 * b 0 * b 4 + 3 * b 1 ^ 2 + 6 * b 1 * b 10 + 15 * b 10 ^ 2 + 3 * b 4 ^ 2

/-- A part of the mean square. -/
def msqB (b : Fin 20 → ℝ) : ℝ :=
  6 * b 0 * b 7 + 6 * b 0 * b 9 + 2 * b 1 * b 13 + 2 * b 1 * b 15 + 6 * b 10 * b 13 +
    6 * b 10 * b 15 + 3 * b 11 ^ 2 + 2 * b 11 * b 2 + 3 * b 12 ^ 2 + 2 * b 12 * b 3 +
    3 * b 2 ^ 2 + 3 * b 3 ^ 2 + 2 * b 4 * b 7 + 2 * b 4 * b 9 + b 5 ^ 2 + b 6 ^ 2

/-- A part of the mean square. -/
def msqC (b : Fin 20 → ℝ) : ℝ :=
  6 * b 11 * b 16 + 2 * b 11 * b 18 + 2 * b 12 * b 17 + 6 * b 12 * b 19 + 3 * b 13 ^ 2 +
    2 * b 13 * b 15 + b 14 ^ 2 + 3 * b 15 ^ 2 + 6 * b 16 * b 2 + 2 * b 17 * b 3 + 2 * b 18 * b 2 +
    6 * b 19 * b 3 + 3 * b 7 ^ 2 + 2 * b 7 * b 9 + b 8 ^ 2 + 3 * b 9 ^ 2

/-- A part of the mean square. -/
def msqD (b : Fin 20 → ℝ) : ℝ :=
  15 * b 16 ^ 2 + 6 * b 16 * b 18 + 3 * b 17 ^ 2 + 6 * b 17 * b 19 + 3 * b 18 ^ 2 + 15 * b 19 ^ 2

theorem msq_scl (b : Fin 20 → ℝ) :
    msq (scl b) = 27 / 8 * msqA b + 27 / 4 * msqB b + 27 / 2 * msqC b + 27 * msqD b := by
  have h6 : sz ^ 6 = 27 / 8 := by rw [show sz ^ 6 = (sz ^ 2) ^ 3 by ring, sz_sq]; norm_num
  have h4 : sz ^ 4 * so ^ 2 = 27 / 4 := by
    rw [show sz ^ 4 = (sz ^ 2) ^ 2 by ring, sz_sq, so_sq]; norm_num
  have h2 : sz ^ 2 * so ^ 4 = 27 / 2 := by
    rw [show so ^ 4 = (so ^ 2) ^ 2 by ring, sz_sq, so_sq]; norm_num
  have h0 : so ^ 6 = 27 := by rw [show so ^ 6 = (so ^ 2) ^ 3 by ring, so_sq]; norm_num
  simp only [msq, scl, msqA, msqB, msqC, msqD, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  linear_combination (15 * b 0 ^ 2 + 6 * b 0 * b 4 + 3 * b 1 ^ 2 + 6 * b 1 * b 10 + 15 *
      b 10 ^ 2 + 3 * b 4 ^ 2) * h6 +
    (6 * b 0 * b 7 + 6 * b 0 * b 9 + 2 * b 1 * b 13 + 2 * b 1 * b 15 + 6 * b 10 * b 13 +
      6 * b 10 * b 15 + 3 * b 11 ^ 2 + 2 * b 11 * b 2 + 3 * b 12 ^ 2 + 2 * b 12 * b 3 +
      3 * b 2 ^ 2 + 3 * b 3 ^ 2 + 2 * b 4 * b 7 + 2 * b 4 * b 9 + b 5 ^ 2 + b 6 ^ 2) * h4 +
    (6 * b 11 * b 16 + 2 * b 11 * b 18 + 2 * b 12 * b 17 + 6 * b 12 * b 19 + 3 * b 13 ^ 2 +
      2 * b 13 * b 15 + b 14 ^ 2 + 3 * b 15 ^ 2 + 6 * b 16 * b 2 + 2 * b 17 * b 3 +
      2 * b 18 * b 2 + 6 * b 19 * b 3 + 3 * b 7 ^ 2 + 2 * b 7 * b 9 + b 8 ^ 2 + 3 * b 9 ^ 2) * h2 +
    (15 * b 16 ^ 2 + 6 * b 16 * b 18 + 3 * b 17 ^ 2 + 6 * b 17 * b 19 + 3 * b 18 ^ 2 + 15 *
      b 19 ^ 2) * h0

theorem msq_cubCoef (w : ℝ) (c : ℕ → ℂ) : msq (scl (cubCoef w c)) = 6 * vform w c := by
  rw [msq_scl]
  simp only [msqA, msqB, msqC, msqD, cubCoef, vform, Complex.normSq_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-- The normal form: the linear relations of harmonicity and of the critical point. -/
theorem MaxAt.normal {b : Fin 20 → ℝ} (hb : MaxAt b) (l0 : 6 * b 0 + 2 * b 4 + 4 * b 7 + 4 *
    b 9 = 0)
    (l1 : 2 * b 1 + 6 * b 10 + 4 * b 13 + 4 * b 15 = 0)
    (l2 : 2 * b 2 + 2 * b 11 + 12 * b 16 + 4 * b 18 = 0)
    (l3 : 2 * b 3 + 2 * b 12 + 4 * b 17 + 12 * b 19 = 0) : ∃ (w : ℝ) (c : ℕ → ℂ),
      b = cubCoef w c ∧ w = ov fun v => qv b v.1.re v.1.im v.2.re v.2.im := by
  have r1 := hb.rel01
  have r2 := hb.rel02
  have r3 := hb.rel03
  have r4 := hb.rel12
  have r5 := hb.rel13
  let c : ℕ → ℂ := fun k => match k with
    | 2 => ⟨3 / 8 * (b 2 + b 11), 3 / 8 * (b 3 + b 12)⟩
    | 3 => ⟨7 / 4 * b 0, 7 / 4 * b 10⟩
    | 4 => ⟨(b 2 - b 11) / 4 + b 6 / 4, (b 3 - b 12) / 2⟩
    | 5 => ⟨b 7 - 3 / 4 * b 0, 3 / 4 * b 10 - b 13⟩
    | 6 => ⟨b 16 + (b 2 + b 11) / 8, -b 19 - (b 3 + b 12) / 8⟩
    | _ => 0
  refine ⟨(b 2 - b 11 - b 6) / 4, c, ?_, ?_⟩
  · ext i
    fin_cases i
    · change b 0 = 4 / 7 * (7 / 4 * b 0)
      linarith
    · change b 1 = -(12 / 7) * (7 / 4 * b 10)
      linarith
    · change b 2 = 4 / 3 * (3 / 8 * (b 2 + b 11)) + ((b 2 - b 11) / 4 + b 6 / 4) + ((b 2 - b 11 -
        b 6) / 4)
      linarith
    · change b 3 = 4 / 3 * (3 / 8 * (b 3 + b 12)) + ((b 3 - b 12) / 2)
      linarith
    · change b 4 = -(12 / 7) * (7 / 4 * b 0)
      linarith
    · change b 5 = -2 * ((b 3 - b 12) / 2)
      linarith
    · change b 6 = 2 * ((b 2 - b 11) / 4 + b 6 / 4) - 2 * ((b 2 - b 11 - b 6) / 4)
      linarith
    · change b 7 = 3 / 7 * (7 / 4 * b 0) + (b 7 - 3 / 4 * b 0)
      linarith
    · change b 8 = 6 / 7 * (7 / 4 * b 10) + 2 * (3 / 4 * b 10 - b 13)
      linarith
    · change b 9 = -(3 / 7) * (7 / 4 * b 0) - (b 7 - 3 / 4 * b 0)
      linarith
    · change b 10 = 4 / 7 * (7 / 4 * b 10)
      linarith
    · change b 11 = 4 / 3 * (3 / 8 * (b 2 + b 11)) - ((b 2 - b 11) / 4 + b 6 / 4) - ((b 2 -
        b 11 - b 6) / 4)
      linarith
    · change b 12 = 4 / 3 * (3 / 8 * (b 3 + b 12)) - ((b 3 - b 12) / 2)
      linarith
    · change b 13 = 3 / 7 * (7 / 4 * b 10) - (3 / 4 * b 10 - b 13)
      linarith
    · change b 14 = -(6 / 7) * (7 / 4 * b 0) + 2 * (b 7 - 3 / 4 * b 0)
      linarith
    · change b 15 = -(3 / 7) * (7 / 4 * b 10) + (3 / 4 * b 10 - b 13)
      linarith
    · change b 16 = -(1 / 3) * (3 / 8 * (b 2 + b 11)) + (b 16 + (b 2 + b 11) / 8)
      linarith
    · change b 17 = -(1 / 3) * (3 / 8 * (b 3 + b 12)) + 3 * (-b 19 - (b 3 + b 12) / 8)
      linarith
    · change b 18 = -(1 / 3) * (3 / 8 * (b 2 + b 11)) - 3 * (b 16 + (b 2 + b 11) / 8)
      linarith
    · change b 19 = -(1 / 3) * (3 / 8 * (b 3 + b 12)) - (-b 19 - (b 3 + b 12) / 8)
      linarith
  · have hq := hh_sq
    rw [ov_sum]
    simp only [qv]
    ring_nf
    simp only [hq]
    ring

end HarmonicCubicFour
