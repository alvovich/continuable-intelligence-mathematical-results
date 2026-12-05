import HarmonicCubicFour.Mean3
import HarmonicCubicFour.Iso4

set_option autoImplicit false

/-!
# The normal form at a maximum point in dimension four
-/

namespace HarmonicCubicFour

open MeasureTheory MvPolynomial Real

/-- The vector of the last three coordinates. -/
noncomputable def tl (x : Space 4) : Space 3 := WithLp.toLp 2 ![x 1, x 2, x 3]

/-- An isometry of the last three coordinates. -/
theorem exists_extend (B : Space 3 ≃ₗᵢ[ℝ] Space 3) : ∃ A : Space 4 ≃ₗᵢ[ℝ] Space 4,
    ∀ x, A x 0 = x 0 ∧ tl (A x) = B (tl x) := by
  have ho := ent_orthogonal B.symm
  have hs : ∀ i j, ent B.symm i j = ent B j i := fun i j => by
    have h := B.inner_map_map (B.symm (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa [ent, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h.symm
  simp only [hs] at ho
  obtain ⟨A, hA⟩ := exists_iso (n := 4) (fun i k => Fin.cases (Fin.cases 1 (fun _ => 0) k)
    (fun i' => Fin.cases 0 (fun k' => ent B k' i') k) i) fun i j => by
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp [(Fin.succ_ne_zero _).symm]
      · simp
      · simpa using ho i' j'
  refine ⟨A, fun x => ⟨?_, ?_⟩⟩
  · rw [hA, Fin.sum_univ_succ]
    simp
  · ext k
    have hk : tl (A x) k = A x k.succ := by fin_cases k <;> rfl
    have hx : ∀ i : Fin 3, tl x i = x i.succ := fun i => by fin_cases i <;> rfl
    rw [hk, hA, Fin.sum_univ_succ, apply_eq_sum]
    simp [hx, mul_comm]

/-- The diagonalization of a quadratic form in three variables. -/
theorem exists_diag (a b c d e f : ℝ) : ∃ (B : Space 3 ≃ₗᵢ[ℝ] Space 3) (q : Fin 3 → ℝ),
    q 1 ≤ q 0 ∧ q 2 ≤ q 1 ∧ ∀ y : Space 3, a * B y 0 ^ 2 + b * (B y 0 * B y 1) +
      c * (B y 0 * B y 2) + d * B y 1 ^ 2 + e * (B y 1 * B y 2) + f * B y 2 ^ 2 =
      q 0 * y 0 ^ 2 + q 1 * y 1 ^ 2 + q 2 * y 2 ^ 2 := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![a, b / 2, c / 2; b / 2, d, e / 2; c / 2, e / 2, f]
  have hS : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hT : (Matrix.toEuclideanLin S).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hS
  have hn : Module.finrank ℝ (Space 3) = 3 := by simp
  have hanti := hT.eigenvalues_antitone hn
  refine ⟨(hT.eigenvectorBasis hn).repr.symm, hT.eigenvalues hn, hanti (by decide),
    hanti (by decide), fun y => ?_⟩
  set B := (hT.eigenvectorBasis hn).repr with hB
  have h1 := B.inner_map_map (B.symm y) (Matrix.toEuclideanLin S (B.symm y))
  have h2 : ∀ i, B (Matrix.toEuclideanLin S (B.symm y)) i = hT.eigenvalues hn i * y i := fun i => by
    have := hT.eigenvectorBasis_apply_self_apply hn (B.symm y) i
    rw [← hB, LinearIsometryEquiv.apply_symm_apply] at this
    simpa using this
  rw [LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three] at h1
  simp only [h2, RCLike.inner_apply, conj_trivial] at h1
  generalize B.symm y = z at *
  have h3 : ∀ i, Matrix.toEuclideanLin S z i = S i 0 * z 0 + S i 1 * z 1 + S i 2 * z 2 :=
    fun i => by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  simp only [h3, S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue] at h1
  linear_combination -h1

/-- A point of the sphere with given coordinates. -/
theorem norm_four {x y z u : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z, u] : Space 4)‖ = 1 := by
  have h1 := norm_sq_four (WithLp.toLp 2 ![x, y, z, u] : Space 4)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  rw [h] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- A bound on the sphere in coordinates. -/
theorem qv_le {a : Fin 20 → ℝ} (H : ∀ x : Space 4, ‖x‖ = 1 → |val (quart a) x| ≤ 1) {x y z u : ℝ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 = 1) : |qv a x y z u| ≤ 1 := by
  have h1 := H _ (norm_four h)
  rw [val_quart] at h1
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h1

/-- The critical point: the monomials with the square of the first variable vanish. -/
theorem crit4 {a : Fin 20 → ℝ} (H : ∀ x : Space 4, ‖x‖ = 1 → |val (quart a) x| ≤ 1)
    (h0 : a 0 = 1) : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
  refine ⟨crit (v := a 4) (w := a 10) fun x s hxs => ?_,
    crit (v := a 7) (w := a 16) fun x s hxs => ?_, crit (v := a 9) (w := a 19) fun x s hxs => ?_⟩
  · have := (abs_le.1 (qv_le H (x := x) (y := s) (z := 0) (u := 0) (by linarith))).2
    rw [qv, h0] at this
    linarith
  · have := (abs_le.1 (qv_le H (x := x) (y := 0) (z := s) (u := 0) (by linarith))).2
    rw [qv, h0] at this
    linarith
  · have := (abs_le.1 (qv_le H (x := x) (y := 0) (z := 0) (u := s) (by linarith))).2
    rw [qv, h0] at this
    linarith

/-- The upper bound along a meridian. -/
theorem meridian_upper {c r : ℝ}
    (H : ∀ x s : ℝ, x ^ 2 + s ^ 2 = 1 → x ^ 3 + c * x * s ^ 2 + r * s ^ 3 ≤ 1) :
    -3 ≤ c ∧ c ≤ 3 / 2 := by
  constructor
  · have h3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
    have h := H (-(1 / 2)) (√3 / 2) (by linear_combination h3 / 4)
    have h' := H (-(1 / 2)) (-(√3 / 2)) (by linear_combination h3 / 4)
    have e1 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, h3]; norm_num
    have e2 : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, e1]
    have e3 : (-(√3 / 2)) ^ 3 = -(√3 / 2) ^ 3 := by ring
    rw [e1] at h
    rw [e2, e3] at h'
    linarith
  · by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ : ∃ m, m = 1 / (2 * c - 2) := ⟨_, rfl⟩
    have hd : 0 < 2 * c - 2 := by linarith
    have hm1 : m * (2 * c - 2) = 1 := by rw [hm, one_div, inv_mul_cancel₀ hd.ne']
    have hm0 : 0 < m := by rw [hm]; positivity
    have hlt : m < 1 := by nlinarith
    obtain ⟨x, hx⟩ : ∃ x, x = (2 + m) / 3 := ⟨_, rfl⟩
    have hx0 : 0 < x := by linarith
    have hx1 : x < 1 := by linarith
    have hs : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt (by nlinarith)
    have h := H x (√(1 - x ^ 2)) (by rw [hs]; ring)
    have h' := H x (-√(1 - x ^ 2)) (by rw [neg_sq, hs]; ring)
    have e3 : (-√(1 - x ^ 2)) ^ 3 = -√(1 - x ^ 2) ^ 3 := by ring
    rw [neg_sq, e3] at h'
    rw [hs] at h h'
    have h2 : (1 - x) * (c * (x + x ^ 2)) ≤ (1 - x) * (1 + x + x ^ 2) := by linarith
    have h4 := le_of_mul_le_mul_left h2 (by linarith)
    have h5 : x + x ^ 2 ≤ 2 * m := by nlinarith
    rw [hx] at h5
    nlinarith

/-- The normal form at a maximum point. -/
theorem exists_pole {p : MvPolynomial (Fin 4) ℝ} (hp : IsHarmonicCubic p) (hsup : supNorm p = 1) :
    ∃ (A : Space 4 ≃ₗᵢ[ℝ] Space 4) (a : Fin 20 → ℝ), (∀ x, val p (A x) = val (quart a) x) ∧
      IsHarmonicCubic (quart a) ∧ (∀ x : Space 4, ‖x‖ = 1 → |val (quart a) x| ≤ 1) ∧
      a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 8 = 0 ∧
      a 4 ≤ a 7 ∧ a 7 ≤ a 9 ∧ -3 ≤ a 4 ∧ a 9 ≤ 3 / 2 := by
  have hle : ∀ x : Space 4, ‖x‖ = 1 → |val p x| ≤ 1 := fun x hx => by
    rw [← hsup]; exact le_supNorm p hx
  obtain ⟨e, he, hev⟩ : ∃ e : Space 4, ‖e‖ = 1 ∧ val p e = 1 := by
    obtain ⟨e, he, hm⟩ := exists_eq_supNorm p
    rw [hsup] at hm
    rcases (abs_eq one_pos.le).1 hm with h | h
    · exact ⟨e, he, h⟩
    · refine ⟨(-1 : ℝ) • e, by rw [norm_smul, he]; norm_num, ?_⟩
      rw [val_smul hp.1, h]
      norm_num
  obtain ⟨A, hA⟩ := exists_isometry he
  have hq := isHarmonicCubic_change A hp
  obtain ⟨a, ha⟩ := exists_quart hq.1
  have hval : ∀ x, val p (A x) = val (quart a) x := fun x => by rw [← val_change, ha]
  obtain ⟨B, q, hq1, hq2, hB⟩ := exists_diag (-a 4) (-a 5) (-a 6) (-a 7) (-a 8) (-a 9)
  obtain ⟨D, hD⟩ := exists_extend B
  have hq' := isHarmonicCubic_change (D.trans A) hp
  obtain ⟨a', ha'⟩ := exists_quart hq'.1
  have hval' : ∀ x, val p (D.trans A x) = val (quart a') x := fun x => by rw [← val_change, ha']
  have hmid : ∀ x, val (quart a') x = val (quart a) (D x) := fun x => by
    rw [← hval', ← hval]; rfl
  have H' : ∀ x : Space 4, ‖x‖ = 1 → |val (quart a') x| ≤ 1 := fun x hx => by
    rw [← hval']
    exact hle _ (by rw [LinearIsometryEquiv.norm_map, hx])
  have hcoord : ∀ x y z u : ℝ, qv a' x y z u = qv a x (B (WithLp.toLp 2 ![y, z, u]) 0)
      (B (WithLp.toLp 2 ![y, z, u]) 1) (B (WithLp.toLp 2 ![y, z, u]) 2) := fun x y z u => by
    have h1 := hmid (WithLp.toLp 2 ![x, y, z, u])
    obtain ⟨h2, h3⟩ := hD (WithLp.toLp 2 ![x, y, z, u])
    rw [val_quart, val_quart, h2] at h1
    have h4 : tl (WithLp.toLp 2 ![x, y, z, u]) = WithLp.toLp 2 ![y, z, u] := rfl
    rw [h4] at h3
    rw [← h3]
    exact h1
  have ha0 : a 0 = 1 := by
    have h1 := hval (EuclideanSpace.single 0 1)
    rw [hA, hev, val_quart] at h1
    simpa [qv] using h1.symm
  have ha0' : a' 0 = 1 := by
    have h1 := hcoord 1 0 0 0
    have h2 : (WithLp.toLp 2 ![0, 0, 0] : Space 3) = 0 := by ext i; fin_cases i <;> rfl
    rw [h2, map_zero] at h1
    simpa [qv, ha0] using h1
  obtain ⟨h1', h2', h3'⟩ := crit4 H' ha0'
  have hform : ∀ y z u : ℝ, a' 4 * y ^ 2 + a' 5 * (y * z) + a' 6 * (y * u) + a' 7 * z ^ 2 +
      a' 8 * (z * u) + a' 9 * u ^ 2 = -(q 0 * y ^ 2 + q 1 * z ^ 2 + q 2 * u ^ 2) := fun y z u => by
    have k1 := hcoord 1 y z u
    have k2 := hcoord (-1) y z u
    have k3 := hB (WithLp.toLp 2 ![y, z, u])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k3
    rw [qv, qv, ha0, ha0'] at k1 k2
    linear_combination k1 / 2 - k2 / 2 - k3
  have e4 : a' 4 = -q 0 := by linear_combination hform 1 0 0
  have e7 : a' 7 = -q 1 := by linear_combination hform 0 1 0
  have e9 : a' 9 = -q 2 := by linear_combination hform 0 0 1
  have e5 : a' 5 = 0 := by linear_combination hform 1 1 0 - e4 - e7
  have e6 : a' 6 = 0 := by linear_combination hform 1 0 1 - e4 - e9
  have e8 : a' 8 = 0 := by linear_combination hform 0 1 1 - e7 - e9
  have m4 := meridian_upper (c := a' 4) (r := a' 10) fun x s hxs => by
    have := (abs_le.1 (qv_le H' (x := x) (y := s) (z := 0) (u := 0) (by linarith))).2
    rw [qv, ha0', h1'] at this
    linarith
  have m9 := meridian_upper (c := a' 9) (r := a' 19) fun x s hxs => by
    have := (abs_le.1 (qv_le H' (x := x) (y := 0) (z := 0) (u := s) (by linarith))).2
    rw [qv, ha0', h3'] at this
    linarith
  exact ⟨D.trans A, a', hval', ha' ▸ hq', H', ha0', h1', h2', h3', e5, e6, e8, by linarith,
    by linarith, m4.1, m9.2⟩

/-- The fork: either the mean of the square is small, or the quadratic form is large. -/
theorem fork {a : Fin 20 → ℝ} (ha : IsHarmonicCubic (quart a))
    (H : ∀ x : Space 4, ‖x‖ = 1 → |val (quart a) x| ≤ 1) (h0 : a 0 = 1) (h1 : a 1 = 0)
    (h2 : a 2 = 0) (h3 : a 3 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0) (h8 : a 8 = 0) :
    32 * meanSq (quart a) ≤ 11 / 2 + (a 4 ^ 2 + a 7 ^ 2 + a 9 ^ 2) / 3 := by
  obtain ⟨l0, l1, l2, l3⟩ := relations ha.2
  let r : Fin 10 → ℝ := ![a 10, a 11, a 12, a 13, a 14, a 15, a 16, a 17, a 18, a 19]
  have hr : IsHarmonicCubic (cubic r) := by
    constructor
    · have h : ∀ i j k : Fin 3, ((X i : MvPolynomial (Fin 3) ℝ) * X j * X k).IsHomogeneous 3 :=
        fun i j k => ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)).mul (isHomogeneous_X ℝ k)
      have hc : ∀ (c : ℝ) (q : MvPolynomial (Fin 3) ℝ), q.IsHomogeneous 3 →
          (C c * q).IsHomogeneous 3 := fun c q hq => by
        simpa using (isHomogeneous_C (Fin 3) c).mul hq
      have e : cubic r = C (r 0) * (X 0 * X 0 * X 0) + C (r 1) * (X 0 * X 0 * X 1) +
          C (r 2) * (X 0 * X 0 * X 2) + C (r 3) * (X 0 * X 1 * X 1) +
          C (r 4) * (X 0 * X 1 * X 2) + C (r 5) * (X 0 * X 2 * X 2) +
          C (r 6) * (X 1 * X 1 * X 1) + C (r 7) * (X 1 * X 1 * X 2) +
          C (r 8) * (X 1 * X 2 * X 2) + C (r 9) * (X 2 * X 2 * X 2) := by
        rw [cubic]
        ring
      rw [e]
      repeat refine IsHomogeneous.add ?_ ?_
      all_goals exact hc _ _ (h _ _ _)
    · rw [laplacian_cubic]
      have k1 : 6 * r 0 + 2 * r 3 + 2 * r 5 = 0 := by
        change 6 * a 10 + 2 * a 13 + 2 * a 15 = 0
        linarith
      have k2 : 2 * r 1 + 6 * r 6 + 2 * r 8 = 0 := by
        change 2 * a 11 + 6 * a 16 + 2 * a 18 = 0
        linarith
      have k3 : 2 * r 2 + 2 * r 7 + 6 * r 9 = 0 := by
        change 2 * a 12 + 2 * a 17 + 6 * a 19 = 0
        linarith
      rw [k1, k2, k3]
      simp
  have hb : msq3 r ≤ 27 := msq3_le hr fun x hx => by
    have hn := norm_sq_three x
    rw [hx] at hn
    have h := qv_le H (x := 0) (y := x 0) (z := x 1) (u := x 2) (by linarith)
    refine le_trans (le_of_eq ?_) h
    rw [val_cubic, qv]
    congr 1
    change a 10 * x 0 ^ 3 + a 11 * (x 0 ^ 2 * x 1) + a 12 * (x 0 ^ 2 * x 2) +
      a 13 * (x 0 * x 1 ^ 2) + a 14 * (x 0 * x 1 * x 2) + a 15 * (x 0 * x 2 ^ 2) +
      a 16 * x 1 ^ 3 + a 17 * (x 1 ^ 2 * x 2) + a 18 * (x 1 * x 2 ^ 2) + a 19 * x 2 ^ 3 = _
    ring
  rw [meanSq_quart ha.1]
  have e : msq a = 6 + 2 * (a 4 ^ 2 + a 7 ^ 2 + a 9 ^ 2) + msq3 r := by
    change _ = 6 + 2 * (a 4 ^ 2 + a 7 ^ 2 + a 9 ^ 2) + msq3 ![a 10, a 11, a 12, a 13, a 14,
      a 15, a 16, a 17, a 18, a 19]
    simp only [msq, msq3, h0, h1, h2, h3, h5, h6, h8, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    have l : a 9 = -3 - a 4 - a 7 := by linarith
    rw [l]
    ring
  rw [e]
  linarith

end HarmonicCubicFour
