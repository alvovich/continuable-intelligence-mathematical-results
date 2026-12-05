import HarmonicCubicFour.Gauss3
import HarmonicCubicFour.Form

set_option autoImplicit false

/-!
# The two norms under orthogonal changes of variables, and the form `x₁ x₂ x₃`
-/

namespace HarmonicCubicFour

open MeasureTheory MvPolynomial

section Sup

variable {n : ℕ}

theorem bddAbove_val (p : MvPolynomial (Fin n) ℝ) :
    BddAbove (Set.range fun x : Metric.sphere (0 : Space n) 1 => |val p x|) := by
  have hc : IsCompact (Set.range fun x : Metric.sphere (0 : Space n) 1 => |val p x|) :=
    isCompact_range (by have := continuous_val p; fun_prop)
  exact hc.bddAbove

theorem le_supNorm (p : MvPolynomial (Fin n) ℝ) {x : Space n} (hx : ‖x‖ = 1) :
    |val p x| ≤ supNorm p :=
  le_ciSup (bddAbove_val p) ⟨x, by simpa using hx⟩

theorem exists_eq_supNorm [NeZero n] (p : MvPolynomial (Fin n) ℝ) :
    ∃ x : Space n, ‖x‖ = 1 ∧ |val p x| = supNorm p := by
  have hne : Nonempty (Metric.sphere (0 : Space n) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hc : Continuous fun x : Metric.sphere (0 : Space n) 1 => |val p x| := by
    have := continuous_val p
    fun_prop
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨x, by simp, le_antisymm (le_supNorm p (by simp)) ?_⟩
  exact ciSup_le fun y => hx (Set.mem_univ y)

theorem supNorm_le [NeZero n] {p : MvPolynomial (Fin n) ℝ} {M : ℝ}
    (h : ∀ x : Space n, ‖x‖ = 1 → |val p x| ≤ M) : supNorm p ≤ M := by
  have hne : Nonempty (Metric.sphere (0 : Space n) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ciSup_le fun x => h x (by simp)

theorem supNorm_of_val [NeZero n] {p q : MvPolynomial (Fin n) ℝ} {c : ℝ}
    (A : Space n ≃ₗᵢ[ℝ] Space n)
    (h : ∀ x, val p x = c * val q (A x)) : supNorm p = |c| * supNorm q := by
  refine le_antisymm (supNorm_le fun x hx => ?_) ?_
  · rw [h, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_supNorm q (by rw [A.norm_map, hx])) (abs_nonneg c)
  · obtain ⟨y, hy, hm⟩ := exists_eq_supNorm q
    have := le_supNorm p (x := A.symm y) (by rw [A.symm.norm_map, hy])
    rwa [h, A.apply_symm_apply, abs_mul, hm] at this

end Sup

/-- The Gaussian integral of `‖x‖ ^ 6`. -/
theorem hasG_norm : ∫ x : Space 3, ‖x‖ ^ 6 * wt x = 105 / 8 * mom 0 ^ 3 := by
  have h0 := hasG_mono 6 0 0
  have h1 := hasG_mono 0 6 0
  have h2 := hasG_mono 0 0 6
  have h3 := (hasG_mono 4 2 0).const_mul 3
  have h4 := (hasG_mono 4 0 2).const_mul 3
  have h5 := (hasG_mono 2 4 0).const_mul 3
  have h6 := (hasG_mono 0 4 2).const_mul 3
  have h7 := (hasG_mono 2 0 4).const_mul 3
  have h8 := (hasG_mono 0 2 4).const_mul 3
  have h9 := (hasG_mono 2 2 2).const_mul 6
  have h := (((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9)
  have h' : HasG (fun x : Space 3 => ‖x‖ ^ 6) (105 / 8 * mom 0 ^ 3) := by
    refine h.congr (fun x => ?_) ?_
    · have : ‖x‖ ^ 6 = (‖x‖ ^ 2) ^ 3 := by ring
      rw [this, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    · rw [mom_two, mom_four, mom_six]
      ring
  exact h'.2

/-- The mean of the square through the Gaussian integral. -/
theorem meanSq_mul {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 3) :
    meanSq p * (105 / 8 * mom 0 ^ 3) = ∫ x, val p x ^ 2 * wt x := by
  rw [← hasG_norm]
  exact mean_eq (f := fun x => val p x ^ 2) fun r x => by rw [val_smul hp]; ring

theorem meanSq_of_hasG {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 3) {v : ℝ}
    (h : HasG (fun x => val p x ^ 2) (mom 0 ^ 3 / 8 * v)) : meanSq p = v / 105 := by
  have h1 := meanSq_mul hp
  rw [h.2] at h1
  have hm := mom_zero_pos
  have h2 : (105 / 8 * mom 0 ^ 3) ≠ 0 := by positivity
  have h3 : meanSq p * (105 / 8 * mom 0 ^ 3) = v / 105 * (105 / 8 * mom 0 ^ 3) := by
    rw [h1]; ring
  exact mul_right_cancel₀ h2 h3

theorem meanSq_of_val {p q : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 3)
    (hq : q.IsHomogeneous 3) {c : ℝ} (A : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (h : ∀ x, val p x = c * val q (A x)) : meanSq p = c ^ 2 * meanSq q := by
  have hm := mom_zero_pos
  have h2 : (105 / 8 * mom 0 ^ 3) ≠ 0 := by positivity
  refine mul_right_cancel₀ h2 ?_
  rw [meanSq_mul hp, mul_assoc, meanSq_mul hq, ← integral_const_mul]
  have hinv := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (fun x => c ^ 2 * (val q x ^ 2 * wt x))
  rw [← hinv]
  congr 1
  ext x
  rw [h, wt, wt, A.norm_map]
  ring

theorem ratio_of_val {p q : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 3)
    (hq : q.IsHomogeneous 3) {c : ℝ} (hc : c ≠ 0) (A : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (h : ∀ x, val p x = c * val q (A x)) : ratio p = ratio q := by
  rw [ratio, ratio, supNorm_of_val A h, meanSq_of_val hp hq A h, mul_pow, sq_abs,
    mul_div_mul_left _ _ (by positivity)]

/-- The form `x₁ x₂ x₃`. -/
noncomputable def prodForm : MvPolynomial (Fin 3) ℝ := X 0 * X 1 * X 2

theorem val_prodForm (x : Space 3) : val prodForm x = x 0 * x 1 * x 2 := by
  simp [val, prodForm]

theorem prodForm_eq_cubic : prodForm = cubic (Pi.single 4 1) := by
  rw [cubic_single]
  simp [prodForm]

theorem isHarmonicCubic_prodForm : IsHarmonicCubic prodForm := by
  constructor
  · exact ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)).mul (isHomogeneous_X ℝ 2)
  · rw [prodForm_eq_cubic, laplacian_cubic]
    simp

theorem prodForm_ne_zero : prodForm ≠ 0 := by
  intro h
  have := val_prodForm (WithLp.toLp 2 ![1, 1, 1])
  rw [h] at this
  simp [val] at this

theorem norm_sq_three (x : Space 3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem supNorm_prodForm : supNorm prodForm ^ 2 = 1 / 27 := by
  obtain ⟨x, hx, hm⟩ := exists_eq_supNorm prodForm
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √3 := by positivity
  rw [← hm, sq_abs, val_prodForm]
  have hn := norm_sq_three x
  rw [hx] at hn
  refine le_antisymm ?_ ?_
  · have a0 := sq_nonneg (x 0)
    have a1 := sq_nonneg (x 1)
    have a2 := sq_nonneg (x 2)
    have e : (x 0 * x 1 * x 2) ^ 2 = x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by ring
    rw [e]
    generalize x 0 ^ 2 = a at *
    generalize x 1 ^ 2 = b at *
    generalize x 2 ^ 2 = c at *
    have hs : 0 ≤ a + b + c := by linarith
    have key : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
      nlinarith [mul_nonneg a0 (sq_nonneg (b - c)), mul_nonneg a1 (sq_nonneg (a - c)),
        mul_nonneg a2 (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)),
        mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (a - c))]
    rw [← hn] at key
    linarith
  · have hy : ‖(WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] : Space 3)‖ = 1 := by
      have := norm_sq_three (WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] : Space 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
      rw [div_pow, h3] at this
      have h1 : ‖(WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] : Space 3)‖ ^ 2 = 1 := by
        rw [this]; norm_num
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have hle := le_supNorm prodForm hy
    rw [← hm, val_prodForm, val_prodForm] at hle
    have := sq_le_sq.2 hle
    refine le_trans (le_of_eq ?_) this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (1 / √3 * (1 / √3) * (1 / √3)) ^ 2 = 1 / (√3 ^ 2) ^ 3 by ring, h3]
    norm_num

theorem meanSq_prodForm : meanSq prodForm = 1 / 105 := by
  refine meanSq_of_hasG isHarmonicCubic_prodForm.1 ?_
  refine (hasG_mono 2 2 2).congr (fun x => ?_) ?_
  · rw [val_prodForm]; ring
  · rw [mom_two]; ring

theorem ratio_prodForm : ratio prodForm = 35 / 9 := by
  rw [ratio, supNorm_prodForm, meanSq_prodForm]
  norm_num

end HarmonicCubicFour
