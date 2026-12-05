import PentablockDilation.Boundary
import PentablockDilation.Calculus

/-!
# A nilpotent triple which is a pentablock contraction

The triple is `A = E₁₂`, `S = 2 E₁₃`, `P = 0` on `ℂ³`. All pairwise products vanish, so the value
of a function at the triple depends on its value and its first derivatives at the origin. These are
controlled by the Schwarz-Pick lemma along the discs `z ↦ π(z M)`, where `M` is a unitary matrix
with equal diagonal entries.
-/

set_option autoImplicit false

open Set Metric
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace PentablockDilation

/-- The Schwarz-Pick inequality at the centre of the disc. -/
theorem schwarz_pick {g : ℂ → ℂ} {C : ℝ} {g' : ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < C) (hd : HasDerivAt g g' 0) :
    C * ‖g'‖ ≤ C ^ 2 - ‖g 0‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC0 : 0 < C := (norm_nonneg _).trans_lt (hC 0 h0)
  have hpos : 0 < C ^ 2 - ‖g 0‖ ^ 2 := by nlinarith [hC 0 h0, norm_nonneg (g 0)]
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (C : ℂ) ^ 2 - conj (g 0) * g z ≠ 0 := by
    intro z hz h
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_pow, Complex.norm_real, norm_mul, Complex.norm_conj, Real.norm_eq_abs, sq_abs] at h1
    nlinarith [hC 0 h0, hC z hz, norm_nonneg (g 0), norm_nonneg (g z)]
  let h : ℂ → ℂ := fun z => (C : ℂ) * (g z - g 0) / ((C : ℂ) ^ 2 - conj (g 0) * g z)
  have hh0 : h 0 = 0 := by simp [h]
  have hdiff : DifferentiableOn ℂ h (ball 0 1) :=
    ((hg.sub_const _).const_mul _).div ((hg.const_mul _).const_sub _) hden
  have hmaps : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by
    intro z hz
    rw [hh0, mem_closedBall_zero_iff]
    change ‖(C : ℂ) * (g z - g 0) / ((C : ℂ) ^ 2 - conj (g 0) * g z)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden z hz))]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have e : ‖(C : ℂ) ^ 2 - conj (g 0) * g z‖ ^ 2 - ‖(C : ℂ) * (g z - g 0)‖ ^ 2 =
        (C ^ 2 - ‖g 0‖ ^ 2) * (C ^ 2 - ‖g z‖ ^ 2) := by
      simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have : 0 ≤ (C ^ 2 - ‖g 0‖ ^ 2) * (C ^ 2 - ‖g z‖ ^ 2) :=
      mul_nonneg hpos.le (by nlinarith [hC z hz, norm_nonneg (g z)])
    linarith
  have hder := ((hd.sub_const (g 0)).const_mul (C : ℂ)).div
    ((hd.const_mul (conj (g 0))).const_sub ((C : ℂ) ^ 2)) (hden 0 h0)
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hdiff hmaps one_pos
  have hval : deriv h 0 = (C : ℂ) * g' / ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
    have hc : (C : ℂ) ^ 2 - conj (g 0) * g 0 = ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hne : ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have h2 : deriv h 0 = _ := hder.deriv
    rw [h2, hc, sub_self, mul_zero, zero_mul, sub_zero]
    field_simp
  rw [hval, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hC0.le,
    Real.norm_of_nonneg hpos.le, div_le_one hpos] at hle
  exact hle

/-! ## Discs through the origin -/

/-- The disc `z ↦ (z α, 2 z β, z² δ)`. -/
def disc (a b d : ℂ) (z : ℂ) : Fin 3 → ℂ := ![z * a, z * (2 * b), z ^ 2 * d]

/-- A complex number is a unimodular multiple of its conjugate. -/
theorem exists_unimodular (b : ℂ) : ∃ u : ℂ, conj u * u = 1 ∧ u * conj b = b := by
  by_cases hb : b = 0
  · exact ⟨1, by simp, by simp [hb]⟩
  · have hc : conj b ≠ 0 := (map_ne_zero _).2 hb
    refine ⟨b / conj b, ?_, div_mul_cancel₀ _ hc⟩
    rw [map_div₀, Complex.conj_conj]
    field_simp

/-- Every unit vector `(α, β)` is the direction of a disc in the closed pentablock. -/
theorem exists_disc_mem {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ d : ℂ, ∀ z ∈ ball (0 : ℂ) 1, disc a b d z ∈ closure pentablock := by
  obtain ⟨u, hu, hub⟩ := exists_unimodular b
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![b, -(conj a * u); a, b]
  have hab : conj a * a + conj b * b = 1 := by
    rw [Complex.conj_mul', Complex.conj_mul']; exact_mod_cast h
  have hM : M.conjTranspose * M = 1 := by
    have hub' : conj u * b = conj b := by
      have := congrArg conj hub
      simpa using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · linear_combination hab
    · linear_combination (-conj a) * hub
    · linear_combination (-a) * hub'
    · linear_combination (conj a * a) * hu + hab
  refine ⟨M.det, fun z hz => subset_closure ?_⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have := scale_mem_pentablock (z := pentaMap M) ⟨M, norm_le_one_of_unitary hM, rfl⟩ hzn
  convert this using 1
  funext i
  fin_cases i
  · simp [disc, scale, pentaMap, M]
  · simp [disc, scale, pentaMap, M, Matrix.trace_fin_two, two_mul]
  · simp [disc, scale, pentaMap]

theorem hasDerivAt_disc (a b d : ℂ) (z : ℂ) :
    HasDerivAt (disc a b d) ![a, 2 * b, 2 * z * d] z := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [disc] using (hasDerivAt_id z).mul_const a
  · simpa [disc] using (hasDerivAt_id z).mul_const (2 * b)
  · simpa [disc] using (hasDerivAt_pow 2 z).mul_const d

/-- A polynomial along a curve, with the derivative written through the partial derivatives. -/
theorem hasDerivAt_eval {n : ℕ} {γ : ℂ → Fin n → ℂ} {γ' : Fin n → ℂ} {z : ℂ}
    (hγ : HasDerivAt γ γ' z) (p : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (γ w) p)
      (∑ i, γ' i * MvPolynomial.eval (γ z) (MvPolynomial.pderiv i p)) z := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const z c
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    have h := hp.mul (hasDerivAt_pi.1 hγ k)
    simp only [map_mul, MvPolynomial.eval_X]
    refine h.congr_deriv ?_
    have e : ∀ i, MvPolynomial.eval (γ z) (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
        MvPolynomial.eval (γ z) (MvPolynomial.pderiv i p) * γ z k +
          if i = k then MvPolynomial.eval (γ z) p else 0 := by
      intro i
      rw [Derivation.leibniz]
      by_cases hi : i = k
      · subst hi; simp [mul_comm, add_comm]
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi), hi, mul_comm]
    simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

/-- The derivative at the origin of the rational function `p / q` in the coordinate `i`. -/
noncomputable def quotDeriv (i : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  (MvPolynomial.eval 0 (MvPolynomial.pderiv i p) * MvPolynomial.eval 0 q -
    MvPolynomial.eval 0 p * MvPolynomial.eval 0 (MvPolynomial.pderiv i q)) /
      MvPolynomial.eval 0 q ^ 2

/-- The first derivatives at the origin of a rational function bounded on the closed pentablock. -/
theorem derivative_bound {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closure pentablock, MvPolynomial.eval z q ≠ 0)
    (hC : ∀ z ∈ closure pentablock, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    C * ‖a * quotDeriv 0 p q + 2 * b * quotDeriv 1 p q‖ ≤
      C ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2 := by
  obtain ⟨d, hd⟩ := exists_disc_mem hab
  have hz0 : disc a b d 0 = 0 := by funext i; fin_cases i <;> simp [disc]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hP := fun z => hasDerivAt_eval (hasDerivAt_disc a b d z) p
  have hQ := fun z => hasDerivAt_eval (hasDerivAt_disc a b d z) q
  have hdiff : DifferentiableOn ℂ (fun z => MvPolynomial.eval (disc a b d z) p /
      MvPolynomial.eval (disc a b d z) q) (ball 0 1) := fun z hz =>
    ((hP z).div (hQ z) (hq _ (hd z hz))).differentiableAt.differentiableWithinAt
  have hq0 := hq _ (hd 0 h0)
  have key := schwarz_pick hdiff (fun z hz => hC _ (hd z hz)) ((hP 0).div (hQ 0) hq0)
  rw [hz0] at key hq0
  convert key using 3
  simp only [quotDeriv, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
    zero_mul, add_zero]
  ring

/-! ## The triple -/

/-- The space `ℂ³`. -/
abbrev E3 : Type := EuclideanSpace ℂ (Fin 3)

/-- The matrix `c E₁₁ + c E₂₂ + c E₃₃ + x E₁₂ + y E₁₃`. -/
def model (c x y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![c, x, y; 0, c, 0; 0, 0, c]

theorem model_mul (c x y c' x' y' : ℂ) :
    model c x y * model c' x' y' = model (c * c') (c * x' + x * c') (c * y' + y * c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model, Matrix.mul_apply, Fin.sum_univ_three]

theorem model_one : model 1 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model]

/-- The operator of the matrix `model c x y`. -/
noncomputable def modelOp (c x y : ℂ) : E3 →L[ℂ] E3 :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (model c x y)

theorem modelOp_mul (c x y c' x' y' : ℂ) :
    modelOp c x y * modelOp c' x' y' = modelOp (c * c') (c * x' + x * c') (c * y' + y * c') := by
  rw [modelOp, modelOp, ← map_mul, model_mul, modelOp]

theorem modelOp_one : modelOp 1 0 0 = 1 := by rw [modelOp, model_one, map_one]

theorem modelOp_add (c x y c' x' y' : ℂ) :
    modelOp c x y + modelOp c' x' y' = modelOp (c + c') (x + x') (y + y') := by
  rw [modelOp, modelOp, ← map_add, modelOp]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model]

theorem modelOp_smul (k c x y : ℂ) : k • modelOp c x y = modelOp (k * c) (k * x) (k * y) := by
  rw [modelOp, ← map_smul, modelOp]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model]

/-- The triple `(E₁₂, 2 E₁₃, 0)`. -/
noncomputable def triple : Fin 3 → (E3 →L[ℂ] E3) :=
  ![modelOp 0 1 0, modelOp 0 0 2, modelOp 0 0 0]

theorem triple_commute (i j : Fin 3) : Commute (triple i) (triple j) := by
  fin_cases i <;> fin_cases j <;> simp [triple, Commute, SemiconjBy, modelOp_mul]

/-- The calculus at the triple sees the value and the first derivatives at the origin. -/
theorem polyEval_triple (p : MvPolynomial (Fin 3) ℂ) :
    polyEval triple p = modelOp (MvPolynomial.eval 0 p)
      (MvPolynomial.eval 0 (MvPolynomial.pderiv 0 p))
      (2 * MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [polyEval_C, ← modelOp_one, modelOp_smul]; simp
  | add p q hp hq =>
    rw [polyEval_add _ triple_commute, hp, hq, modelOp_add]
    simp only [map_add, mul_add]
  | mul_X p k hp =>
    rw [polyEval_mul _ triple_commute, hp, polyEval_X]
    fin_cases k
    · simp [triple, modelOp_mul, Derivation.leibniz, MvPolynomial.pderiv_X]
    · simp [triple, modelOp_mul, Derivation.leibniz, MvPolynomial.pderiv_X, mul_comm]
    · simp [triple, modelOp_mul, Derivation.leibniz, MvPolynomial.pderiv_X]

/-- The norm of `model c x y`. -/
theorem norm_modelOp_le {c x y : ℂ} {C : ℝ} (hC : 0 < C)
    (h : ∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 → C * ‖a * x + b * y‖ ≤ C ^ 2 - ‖c‖ ^ 2) :
    ‖modelOp c x y‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hv : modelOp c x y v =
      !₂[c * v 0 + (v 1 * x + v 2 * y), c * v 1, c * v 2] := by
    ext i
    rw [modelOp, Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;>
      simp [model, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]
  rw [hv, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_mul,
    mul_pow]
  let t : ℝ := Real.sqrt (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hk : C * ‖v 1 * x + v 2 * y‖ ≤ (C ^ 2 - ‖c‖ ^ 2) * t := by
    by_cases htz : t = 0
    · have h1 : v 1 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        nlinarith [sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
      have h2 : v 2 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        nlinarith [sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
      simp [h1, h2, htz]
    · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htz
      have h1 := h (v 1 / t) (v 2 / t) (by
        rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0, div_pow, div_pow,
          ← add_div, ← ht2, div_self (pow_ne_zero 2 htz)])
      have e : v 1 / t * x + v 2 / t * y = (v 1 * x + v 2 * y) / t := by ring
      rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0, ← mul_div_assoc,
        div_le_iff₀ (lt_of_le_of_ne ht0 (Ne.symm htz))] at h1
      exact h1
  have hn : ‖c * v 0 + (v 1 * x + v 2 * y)‖ ≤ ‖c‖ * ‖v 0‖ + ‖v 1 * x + v 2 * y‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_mul])
  have hn0 : 0 ≤ ‖c * v 0 + (v 1 * x + v 2 * y)‖ := norm_nonneg _
  have hm0 : 0 ≤ ‖v 1 * x + v 2 * y‖ := norm_nonneg _
  have hK : 0 ≤ C ^ 2 - ‖c‖ ^ 2 := by
    have h1 := h 1 0 (by simp)
    exact (by positivity : 0 ≤ C * ‖1 * x + 0 * y‖).trans h1
  generalize ‖c * v 0 + (v 1 * x + v 2 * y)‖ = n at hn hn0 ⊢
  generalize ‖v 1 * x + v 2 * y‖ = m at hn hk hm0
  have hX : 0 ≤ ‖v 0‖ := norm_nonneg _
  have hc : 0 ≤ ‖c‖ := norm_nonneg _
  have e : C ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) - (‖c‖ ^ 2 * ‖v 1‖ ^ 2 +
      ‖c‖ ^ 2 * ‖v 2‖ ^ 2) = C ^ 2 * ‖v 0‖ ^ 2 + (C ^ 2 - ‖c‖ ^ 2) * t ^ 2 := by rw [ht2]; ring
  suffices hs : n ^ 2 ≤ C ^ 2 * ‖v 0‖ ^ 2 + (C ^ 2 - ‖c‖ ^ 2) * t ^ 2 by linarith
  have h1 : C * n ≤ C * (‖c‖ * ‖v 0‖) + (C ^ 2 - ‖c‖ ^ 2) * t := by
    have := mul_le_mul_of_nonneg_left hn hC.le
    rw [mul_add] at this
    exact this.trans (by gcongr)
  have h2 : (C * n) ^ 2 ≤ (C * (‖c‖ * ‖v 0‖) + (C ^ 2 - ‖c‖ ^ 2) * t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 0 ≤ (C ^ 2 - ‖c‖ ^ 2) * (C * ‖v 0‖ - ‖c‖ * t) ^ 2 := mul_nonneg hK (sq_nonneg _)
  have h4 : C ^ 2 * n ^ 2 ≤ C ^ 2 * (C ^ 2 * ‖v 0‖ ^ 2 + (C ^ 2 - ‖c‖ ^ 2) * t ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem zero_mem_closure_pentablock : (0 : Fin 3 → ℂ) ∈ closure pentablock :=
  subset_closure ⟨0, (norm_zero.trans_lt one_pos : ‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ < 1), by
    funext i; fin_cases i <;> simp [pentaMap]⟩

theorem isUnit_modelOp {c x y : ℂ} (hc : c ≠ 0) : IsUnit (modelOp c x y) := by
  refine ⟨⟨modelOp c x y, modelOp c⁻¹ (-(x / c ^ 2)) (-(y / c ^ 2)), ?_, ?_⟩, rfl⟩
  · rw [modelOp_mul, ← modelOp_one]
    congr 1 <;> field_simp <;> ring
  · rw [modelOp_mul, ← modelOp_one]
    congr 1 <;> field_simp <;> ring

/-- The closed pentablock is a spectral set for the triple, with respect to all rational functions
with poles off it. -/
theorem isRationalSpectralSet_triple : IsRationalSpectralSet (closure pentablock) triple := by
  intro p q hq
  have hq0 : MvPolynomial.eval 0 q ≠ 0 := hq 0 zero_mem_closure_pentablock
  have hu : IsUnit (polyEval triple q) := by
    rw [polyEval_triple]; exact isUnit_modelOp hq0
  refine ⟨hu, fun C hC => ?_⟩
  have hval : polyEval triple p * Ring.inverse (polyEval triple q) =
      modelOp (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q) (quotDeriv 0 p q)
        (2 * quotDeriv 1 p q) := by
    have h : modelOp (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q) (quotDeriv 0 p q)
        (2 * quotDeriv 1 p q) * polyEval triple q = polyEval triple p := by
      rw [polyEval_triple, polyEval_triple, modelOp_mul]
      simp only [quotDeriv]
      congr 1 <;> field_simp <;> ring
    rw [← h, Ring.mul_inverse_cancel_right _ _ hu]
  rw [hval]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ z ∈ closure pentablock,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C + ε := fun z hz =>
    (hC z hz).trans_lt (lt_add_of_pos_right C hε)
  refine norm_modelOp_le ((norm_nonneg _).trans_lt (hlt 0 zero_mem_closure_pentablock))
    fun a b hab => ?_
  have := derivative_bound hq hlt hab
  rwa [mul_assoc 2 b, mul_left_comm 2 b] at this

end PentablockDilation
