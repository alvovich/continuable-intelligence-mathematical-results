import CopositiveHierarchy.CompactConic

/-!
# Sums of squares of a fixed degree form a closed cone
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial Filter

/-- A univariate polynomial bounded by `c * t ^ (2 * d)` is a monomial of degree `d`. -/
theorem coeff_of_sq_le (d : ℕ) : ∀ (p : Polynomial ℝ) (c : ℝ),
    (∀ t, p.eval t ^ 2 ≤ c * t ^ (2 * d)) → ∀ k, k ≠ d → p.coeff k = 0 := by
  induction d with
  | zero =>
    intro p c h k hk
    have hb : IsBoundedUnder (· ≤ ·) atTop fun x => |p.eval x| :=
      ⟨Real.sqrt c, eventually_map.mpr (Eventually.of_forall fun t =>
        Real.abs_le_sqrt (by simpa using h t))⟩
    have hd := Polynomial.isBoundedUnder_abs_atTop_iff p |>.1 hb
    rw [Polynomial.eq_C_of_degree_le_zero hd, Polynomial.coeff_C, if_neg hk]
  | succ d ih =>
    intro p c h k hk
    have h0 : p.eval 0 = 0 := by
      have := h 0
      rw [zero_pow (by omega), mul_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    obtain ⟨q, rfl⟩ : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, h0]
    have hq : ∀ t, q.eval t ^ 2 ≤ c * t ^ (2 * d) := by
      have hcl : IsClosed {t : ℝ | q.eval t ^ 2 ≤ c * t ^ (2 * d)} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hsub : ({0}ᶜ : Set ℝ) ⊆ {t : ℝ | q.eval t ^ 2 ≤ c * t ^ (2 * d)} := by
        intro t ht
        have ht' : t ≠ 0 := ht
        have := h t
        simp only [Polynomial.eval_mul, Polynomial.eval_X] at this
        have h2 : 0 < t ^ 2 := by positivity
        refine le_of_mul_le_mul_left ?_ h2
        calc t ^ 2 * q.eval t ^ 2 = (t * q.eval t) ^ 2 := by ring
          _ ≤ c * t ^ (2 * (d + 1)) := this
          _ = t ^ 2 * (c * t ^ (2 * d)) := by ring
      intro t
      have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
      exact hcl.closure_subset_iff.2 hsub (hd t)
    cases k with
    | zero => simp
    | succ k => rw [Polynomial.coeff_X_mul]; exact ih q c hq k (by omega)

/-- Restriction to the line through `x`; its coefficients are the homogeneous components. -/
theorem coeff_line {n : ℕ} (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) f).coeff k =
      eval x (homogeneousComponent k f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]
  | monomial m a =>
    have h1 : (aeval (fun i => Polynomial.C (x i) * Polynomial.X) (monomial m a) : Polynomial ℝ) =
        Polynomial.C (a * ∏ i, x i ^ m i) * Polynomial.X ^ (∑ i, m i) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Polynomial.algebraMap_eq]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
        map_pow]
      ring
    have h2 : m.degree = ∑ i, m i := Finsupp.degree_eq_sum m
    have h3 : (monomial m a : MvPolynomial (Fin n) ℝ).IsHomogeneous (∑ i, m i) :=
      isHomogeneous_monomial a h2
    rw [h1, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = ∑ i, m i
    · rw [if_pos hk, homogeneousComponent_eq_self (hk ▸ h3), eval_monomial,
        Finsupp.prod_fintype _ _ (by simp)]
    · rw [if_neg hk, homogeneousComponent_of_mem (m := k) (n := ∑ i, m i) h3, if_neg hk, map_zero]

theorem eval_line {n : ℕ} (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) f).eval t = eval (fun i => x i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A polynomial whose square is below a form of degree `2d` is a form of degree `d`. -/
theorem isHomogeneous_of_sq_le {n d : ℕ} {f G : MvPolynomial (Fin n) ℝ}
    (hG : G.IsHomogeneous (2 * d)) (h : ∀ x, eval x f ^ 2 ≤ eval x G) : f.IsHomogeneous d := by
  have hk : ∀ k, k ≠ d → homogeneousComponent k f = 0 := by
    intro k hk
    refine MvPolynomial.funext fun x => ?_
    rw [← coeff_line, map_zero]
    refine coeff_of_sq_le d _ (eval x G) (fun t => ?_) k hk
    rw [eval_line]
    refine (h _).trans (le_of_eq ?_)
    rw [← eval_line]
    have : (aeval (fun i => Polynomial.C (x i) * Polynomial.X) G : Polynomial ℝ) =
        Polynomial.C (eval x G) * Polynomial.X ^ (2 * d) := by
      ext j
      rw [coeff_line, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = 2 * d
      · rw [if_pos hj, hj, homogeneousComponent_eq_self hG]
      · rw [if_neg hj, homogeneousComponent_of_mem (m := j) (n := 2 * d) hG, if_neg hj, map_zero]
    simp [this]
  have hf : f = homogeneousComponent d f := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem d hd fun k _ hkd => hk k hkd
    · rw [Finset.sum_eq_zero fun k hkm => hk k fun hkd => hd (hkd ▸ hkm)]
      rw [homogeneousComponent_eq_zero]
      simpa using hd
  rw [hf]; exact homogeneousComponent_isHomogeneous d f

/-! ### The closed cone, in values on a grid -/

section Cone

variable (n d : ℕ)

/-- The exponents of degree `d`. -/
abbrev Exponent := {m : Fin n →₀ ℕ // m ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d}

/-- The grid `{0, …, 2d}ⁿ`. -/
abbrev Grid := Fin n → Fin (2 * d + 1)

variable {n d}

/-- The form with given coefficients. -/
noncomputable def form (v : Exponent n d → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ m, monomial m.1 (v m)

theorem isHomogeneous_form (v : Exponent n d → ℝ) : (form v).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ ?_
  have := (Finset.mem_finsuppAntidiag.1 m.2).1
  rw [Finsupp.degree_eq_sum]
  exact this

theorem coeff_form (v : Exponent n d → ℝ) (m : Exponent n d) : (form v).coeff m.1 = v m := by
  classical
  simp only [form, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (Subtype.ext h)]
  · simp

theorem exists_form {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    ∃ v : Exponent n d → ℝ, form v = f := by
  classical
  refine ⟨fun m => f.coeff m.1, ?_⟩
  ext m
  by_cases hm : m ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d
  · exact coeff_form _ ⟨m, hm⟩
  · have hd : m.degree ≠ d := by
      rw [Finsupp.degree_eq_sum]
      intro h
      exact hm (Finset.mem_finsuppAntidiag.2 ⟨h, Finset.subset_univ _⟩)
    rw [(isHomogeneous_form _).coeff_eq_zero hd, hf.coeff_eq_zero hd]

/-- Values on the grid. -/
noncomputable def values (d : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (Grid n d → ℝ) where
  toFun f p := eval (fun i => ((p i : ℕ) : ℝ)) f
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

theorem values_apply (f : MvPolynomial (Fin n) ℝ) (p : Grid n d) :
    values d f p = eval (fun i => ((p i : ℕ) : ℝ)) f := rfl

theorem eq_zero_of_values {f : MvPolynomial (Fin n) ℝ} {e : ℕ} (hf : f.IsHomogeneous e)
    (he : e ≤ 2 * d) (h : values d f = 0) : f = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (2 * d + 1)).image fun k : ℕ => (k : ℝ)) (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f i).trans (hf.totalDegree_le.trans he))
  · simp only [Finset.mem_image, Finset.mem_range] at hx
    choose k hk hkx using hx
    have := congrFun h fun i => ⟨k i, hk i⟩
    rw [values_apply] at this
    simpa [hkx] using this

/-- The normalising functional. -/
noncomputable def total (n d : ℕ) : (Grid n d → ℝ) →L[ℝ] ℝ :=
  ∑ p, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid n d => ℝ) p

theorem total_apply (e : Grid n d → ℝ) : total n d e = ∑ p, e p := by
  simp [total]

theorem total_form_pos {v : Exponent n d → ℝ} (hv : v ≠ 0) :
    0 < total n d (values d (form v * form v)) := by
  rw [total_apply]
  have hnn : ∀ p : Grid n d, 0 ≤ values d (form v * form v) p := fun p => by
    rw [values_apply, map_mul]; exact mul_self_nonneg _
  refine (Finset.sum_nonneg fun p _ => hnn p).lt_of_ne fun h0 => hv ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hnn p).1 h0.symm
  have hf : form v = 0 := by
    refine eq_zero_of_values (d := d) (isHomogeneous_form v) (by omega) ?_
    ext p
    have := hz p (Finset.mem_univ p)
    rw [values_apply, map_mul] at this
    exact mul_self_eq_zero.1 this
  ext m
  rw [← coeff_form v m, hf]; simp

theorem continuous_values : Continuous fun v : Exponent n d → ℝ => values d (form v * form v) := by
  refine continuous_pi fun p => ?_
  simp only [values_apply, map_mul, form, map_sum, eval_monomial]
  fun_prop

/-- The normalised squares. -/
def squares (n d : ℕ) : Set (Grid n d → ℝ) :=
  (fun v : Exponent n d → ℝ =>
    (total n d (values d (form v * form v)))⁻¹ • values d (form v * form v)) ''
    Metric.sphere 0 1

theorem isCompact_squares : IsCompact (squares n d) := by
  refine (isCompact_sphere _ _).image_of_continuousOn ?_
  refine ContinuousOn.smul (ContinuousOn.inv₀
    (((total n d).continuous.comp continuous_values).continuousOn) fun v hv => ?_)
    continuous_values.continuousOn
  refine (total_form_pos fun h => ?_).ne'
  simp [h] at hv

theorem values_sq_mem (v : Exponent n d → ℝ) :
    values d (form v * form v) ∈ PointedCone.hull ℝ (squares n d) := by
  by_cases hv : v = 0
  · have : form v = 0 := by simp [hv, form]
    rw [this]; simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Exponent n d → ℝ) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hn]
    have hf : form v = ‖v‖ • form (‖v‖⁻¹ • v) := by
      ext m
      simp only [form, coeff_smul, coeff_sum, coeff_monomial, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [mul_inv_cancel_left₀ hn]
      · simp
    set w := ‖v‖⁻¹ • v with hwdef
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hw; simp at hw
    have hp := total_form_pos hw0
    have hm := PointedCone.subset_hull (R := ℝ) (Set.mem_image_of_mem (fun v : Exponent n d → ℝ =>
      (total n d (values d (form v * form v)))⁻¹ • values d (form v * form v)) hw)
    have h2 := (PointedCone.hull ℝ (squares n d)).smul_mem
      (mul_nonneg (sq_nonneg ‖v‖) hp.le) hm
    convert h2 using 1
    simp only [smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one, hf, smul_mul_smul_comm, map_smul, pow_two]

theorem isClosed_hull : IsClosed (PointedCone.hull ℝ (squares n d) : Set (Grid n d → ℝ)) := by
  by_cases hne : (squares n d).Nonempty
  · refine isClosed_hull_of_compact_normalized _ isCompact_squares hne (total n d) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := by
      intro h; simp [h] at hv
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (total_form_pos hv0).ne']
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    simp

theorem values_mem_of_isSumSq {F G : MvPolynomial (Fin n) ℝ} (hG : G.IsHomogeneous (2 * d))
    (hF : IsSumSq F) (hFG : ∀ x, eval x F ≤ eval x G) :
    values d F ∈ PointedCone.hull ℝ (squares n d) := by
  induction hF with
  | zero => simp
  | @sq_add a s hs ih =>
    have hs0 : ∀ x, 0 ≤ eval x s := fun x => by
      clear ih hFG
      induction hs with
      | zero => simp
      | sq_add b _ ih => simpa using add_nonneg (mul_self_nonneg (eval x b)) ih
    have ha : a.IsHomogeneous d := isHomogeneous_of_sq_le hG fun x => by
      have := hFG x
      rw [map_add, map_mul] at this
      nlinarith [hs0 x]
    obtain ⟨v, rfl⟩ := exists_form ha
    rw [map_add]
    refine add_mem (values_sq_mem v) (ih fun x => ?_)
    have := hFG x
    rw [map_add, map_mul] at this
    nlinarith [mul_self_nonneg (eval x (form v))]

theorem exists_of_mem_hull {e : Grid n d → ℝ} (he : e ∈ PointedCone.hull ℝ (squares n d)) :
    ∃ F : MvPolynomial (Fin n) ℝ, IsSumSq F ∧ F.IsHomogeneous (2 * d) ∧ values d F = e := by
  have hC : ∀ {c : ℝ}, 0 ≤ c → IsSumSq (C c : MvPolynomial (Fin n) ℝ) := fun {c} hc => by
    have h : (C c : MvPolynomial (Fin n) ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
      rw [← C_mul, Real.mul_self_sqrt hc]
    rw [h]; exact IsSumSq.mul_self _
  have hscale : ∀ {c : ℝ} {F : MvPolynomial (Fin n) ℝ}, 0 ≤ c → IsSumSq F →
      F.IsHomogeneous (2 * d) → IsSumSq (c • F) ∧ (c • F).IsHomogeneous (2 * d) :=
    fun {c F} hc h1 h2 => by
      rw [smul_eq_C_mul]
      exact ⟨(hC hc).mul h1, h2.C_mul c⟩
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have hv0 : v ≠ 0 := by
      intro h; simp [h] at hv
    have := hscale (inv_nonneg.2 (total_form_pos hv0).le) (IsSumSq.mul_self (form v))
      (by rw [two_mul]; exact (isHomogeneous_form v).mul (isHomogeneous_form v))
    exact ⟨_, this.1, this.2, map_smul _ _ _⟩
  | zero => exact ⟨0, IsSumSq.zero, isHomogeneous_zero _ _ _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, h1, h2, rfl⟩ := hx
    obtain ⟨G, h3, h4, rfl⟩ := hy
    exact ⟨F + G, h1.add h3, h2.add h4, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨F, h1, h2, rfl⟩ := hx
    have := hscale c.2 h1 h2
    exact ⟨_, this.1, this.2, map_smul _ _ _⟩

/-- A form of degree `2d` is a sum of squares exactly when its values lie in the closed cone. -/
theorem isSumSq_iff {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous (2 * d)) :
    IsSumSq F ↔ values d F ∈ PointedCone.hull ℝ (squares n d) := by
  refine ⟨fun h => values_mem_of_isSumSq hF h fun _ => le_rfl, fun h => ?_⟩
  obtain ⟨G, h1, h2, h3⟩ := exists_of_mem_hull h
  have : F - G = 0 := eq_zero_of_values (hF.sub h2) le_rfl (by rw [map_sub, h3, sub_self])
  rw [sub_eq_zero.1 this]; exact h1

/-- A continuous family of forms of degree `2d` with parameter space `T` is a sum of squares on a
closed set of parameters. -/
theorem isClosed_isSumSq {T : Type*} [TopologicalSpace T] (F : T → MvPolynomial (Fin n) ℝ)
    (hF : ∀ t, (F t).IsHomogeneous (2 * d)) (hc : ∀ x, Continuous fun t => eval x (F t)) :
    IsClosed {t | IsSumSq (F t)} := by
  have : {t | IsSumSq (F t)} = (fun t => values d (F t)) ⁻¹'
      (PointedCone.hull ℝ (squares n d) : Set (Grid n d → ℝ)) := by
    ext t; exact isSumSq_iff (hF t)
  rw [this]
  exact isClosed_hull.preimage (continuous_pi fun p => hc _)

end Cone

end CopositiveHierarchy
