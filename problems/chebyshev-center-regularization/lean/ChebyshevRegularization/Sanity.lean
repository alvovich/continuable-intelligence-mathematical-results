import ChebyshevRegularization.Main

set_option autoImplicit false

/-!
# Sanity checks and an explicit example

Uniqueness of the center and of the regularizers, two other forms of `IsScaledProjection`, the form
of the negative half with equal tolerances, an example in the plane, and witnesses that the
statements quantify over nonempty families.
-/

namespace ChebyshevRegularization

open Metric Module RealInnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A nonempty feasible set of maps without a common kernel has exactly one Chebyshev center. -/
theorem existsUnique_center {P : H →ₗ[ℝ] E} {Λ : H →ₗ[ℝ] F}
    (hker : LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥) {y : F} {ε η : ℝ}
    (hne : (feasible P Λ y ε η).Nonempty) : ∃! c, IsChebyshevCenter (feasible P Λ y ε η) c := by
  obtain ⟨c, hc⟩ := exists_isChebyshevCenter hne (feasible_isBounded hker y ε η)
  exact ⟨c, hc, fun c' hc' => hc'.eq hne hc⟩

private theorem midpoint_normSq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a b : G) : ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 = ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 2 - ‖a - b‖ ^ 2 / 4 := by
  have hp := parallelogram_law_with_norm ℝ a b
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- For maps without a common kernel and `0 < τ < 1` the minimizer is unique. -/
theorem regularizer_unique {P : H →ₗ[ℝ] E} {Λ : H →ₗ[ℝ] F}
    (hker : LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥) {y : F} {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
    {c d : H} (hc : ∀ f, objective P Λ y τ c ≤ objective P Λ y τ f)
    (hd : ∀ f, objective P Λ y τ d ≤ objective P Λ y τ f) : c = d := by
  have hcd : objective P Λ y τ c = objective P Λ y τ d := le_antisymm (hc d) (hd c)
  have hmid := hc ((1 / 2 : ℝ) • (c + d))
  have eP : ‖P ((1 / 2 : ℝ) • (c + d))‖ ^ 2 =
      ‖P c‖ ^ 2 / 2 + ‖P d‖ ^ 2 / 2 - ‖P (c - d)‖ ^ 2 / 4 := by
    rw [map_smul, map_add, map_sub, midpoint_normSq]
  have eΛ : ‖y - Λ ((1 / 2 : ℝ) • (c + d))‖ ^ 2 =
      ‖y - Λ c‖ ^ 2 / 2 + ‖y - Λ d‖ ^ 2 / 2 - ‖Λ (c - d)‖ ^ 2 / 4 := by
    have : y - Λ ((1 / 2 : ℝ) • (c + d)) = (1 / 2 : ℝ) • ((y - Λ c) + (y - Λ d)) := by
      rw [map_smul, map_add]; module
    rw [this, midpoint_normSq, map_sub]
    have : y - Λ c - (y - Λ d) = -(Λ c - Λ d) := by abel
    rw [this, norm_neg]
  simp only [objective] at hmid hcd
  rw [eP, eΛ] at hmid
  have hP : 0 ≤ (1 - τ) * ‖P (c - d)‖ ^ 2 := mul_nonneg (sub_pos.2 h1).le (sq_nonneg _)
  have hL : 0 ≤ τ * ‖Λ (c - d)‖ ^ 2 := mul_nonneg h0.le (sq_nonneg _)
  have hPz : (1 - τ) * ‖P (c - d)‖ ^ 2 = 0 := by linarith
  have hLz : τ * ‖Λ (c - d)‖ ^ 2 = 0 := by linarith
  have hP0 : P (c - d) = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hPz).resolve_left (sub_pos.2 h1).ne')
  have hL0 : Λ (c - d) = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hLz).resolve_left h0.ne')
  have hmem : c - d ∈ LinearMap.ker P ⊓ LinearMap.ker Λ := ⟨hP0, hL0⟩
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.1 hmem

/-- `T` is a scaled projection when `‖T f‖²` is a multiple of `‖Π f‖²` for an orthogonal projection
`Π`. -/
theorem isScaledProjection_iff_normSq {T : H →ₗ[ℝ] E} :
    IsScaledProjection T ↔
      ∃ (α : ℝ) (V : Submodule ℝ H), ∀ f, ‖T f‖ ^ 2 = α * ‖V.starProjection f‖ ^ 2 := by
  constructor
  · rintro ⟨α, V, h⟩
    exact ⟨α, V, normSq_of_adjoint h⟩
  · rintro ⟨α, V, h⟩
    refine ⟨α, V, ?_⟩
    have hsym : (LinearMap.adjoint T ∘ₗ T - α • (V.starProjection : H →ₗ[ℝ] H)).IsSymmetric := by
      intro x y
      change ⟪LinearMap.adjoint T (T x) - α • V.starProjection x, y⟫ =
        ⟪x, LinearMap.adjoint T (T y) - α • V.starProjection y⟫
      rw [inner_sub_left, inner_sub_right, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right, real_inner_smul_left, real_inner_smul_right,
        Submodule.inner_starProjection_left_eq_right]
    refine sub_eq_zero.1 (hsym.inner_map_self_eq_zero.1 fun x => ?_)
    change ⟪LinearMap.adjoint T (T x) - α • V.starProjection x, x⟫ = 0
    have hx : ⟪V.starProjection x, x⟫ = ‖V.starProjection x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← Submodule.inner_starProjection_left_eq_right V
        (V.starProjection x) x, Submodule.starProjection_eq_self_iff.2
        (Submodule.starProjection_apply_mem V x)]
    rw [inner_sub_left, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, h,
      real_inner_smul_left, hx, sub_self]

/-- A surjective map `Λ` is a scaled projection exactly when `Λ Λ*` is a multiple of the
identity. -/
theorem isScaledProjection_iff_comp_adjoint {Λ : H →ₗ[ℝ] F} (hs : Function.Surjective Λ) :
    IsScaledProjection Λ ↔ ∃ β : ℝ, Λ ∘ₗ LinearMap.adjoint Λ = β • LinearMap.id := by
  constructor
  · intro h
    obtain ⟨β, U, hβ, hU⟩ := h.exists_pos
    refine ⟨β, LinearMap.ext fun x => ?_⟩
    obtain ⟨f, rfl⟩ := hs x
    change Λ (LinearMap.adjoint Λ (Λ f)) = β • Λ f
    have h1 : LinearMap.adjoint Λ (Λ f) = β • U.starProjection f := LinearMap.congr_fun hU f
    rw [h1, map_smul]
    have h2 : Λ (f - U.starProjection f) = 0 := by
      have h3 := normSq_of_adjoint hU (f - U.starProjection f)
      have h4 : U.starProjection (f - U.starProjection f) = 0 := by
        rw [map_sub, Submodule.starProjection_eq_self_iff.2
          (Submodule.starProjection_apply_mem U f), sub_self]
      rw [h4, norm_zero] at h3
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [h3]; ring)
    rw [map_sub, sub_eq_zero] at h2
    rw [← h2]
  · rintro ⟨β, h⟩
    exact isScaledProjection_of_comp_adjoint h

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A positive multiple of the model map has the same regularizers. -/
theorem regularizers_smul_subset {P : H →ₗ[ℝ] E} {Λ : H →ₗ[ℝ] F} {y : F} {t : ℝ} (ht : 0 < t) :
    regularizers (t • P) Λ y ⊆ regularizers P Λ y := by
  rintro c ⟨τ, h0, h1, hmin⟩
  have hden : 0 < (1 - τ) * t ^ 2 + τ := by
    have := mul_pos (sub_pos.2 h1) (pow_pos ht 2)
    linarith
  have key : ∀ f, objective P Λ y (τ / ((1 - τ) * t ^ 2 + τ)) f =
      ((1 - τ) * t ^ 2 + τ)⁻¹ * objective (t • P) Λ y τ f := by
    intro f
    rw [objective, objective, LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  refine ⟨τ / ((1 - τ) * t ^ 2 + τ), by positivity, ?_, fun f => ?_⟩
  · rw [div_lt_one hden]
    have := mul_pos (sub_pos.2 h1) (pow_pos ht 2)
    linarith
  · rw [key, key]
    exact mul_le_mul_of_nonneg_left (hmin f) (by positivity)

/-- The negative half with equal tolerances: a multiple of `P` may be taken. -/
theorem exists_observation_equal {P : H →ₗ[ℝ] E} (hP : ¬ IsScaledProjection P) :
    ∃ (t : ℝ) (m : ℕ) (Λ : H →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m))
      (c : H),
      0 < t ∧ Λ ∘ₗ LinearMap.adjoint Λ = LinearMap.id ∧
        LinearMap.ker (t • P) ⊓ LinearMap.ker Λ = ⊥ ∧ (feasible (t • P) Λ y 1 1).Nonempty ∧
          IsChebyshevCenter (feasible (t • P) Λ y 1 1) c ∧
            c ∉ closure (regularizers (t • P) Λ y) := by
  obtain ⟨m, Λ, y, ε, c, hΛ, hker, hε, hne, hc, hcl⟩ := exists_observation hP
  have hset : feasible (ε⁻¹ • P) Λ y 1 1 = feasible P Λ y ε 1 := by
    ext f
    refine and_congr ?_ Iff.rfl
    rw [LinearMap.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_one₀ hε]
  refine ⟨ε⁻¹, m, Λ, y, c, inv_pos.2 hε, hΛ, ?_, hset ▸ hne, hset ▸ hc, fun h =>
    hcl (closure_mono (regularizers_smul_subset (inv_pos.2 hε)) h)⟩
  rw [LinearMap.ker_smul _ _ (inv_pos.2 hε).ne', hker]

end

section Example

/-- The model map of the example. -/
noncomputable def planeP : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin !![3 / 10, 0; -3 / 10, 3 / 10]

/-- The observation map of the example: the first coordinate. -/
noncomputable def planeΛ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  Matrix.toEuclideanLin !![1, 0]

/-- The point `(a, b)`. -/
noncomputable def planePoint (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- The datum `y = 1` of the example. -/
noncomputable def planeDatum : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

@[simp] theorem planePoint_zero (a b : ℝ) : planePoint a b 0 = a := rfl

@[simp] theorem planePoint_one (a b : ℝ) : planePoint a b 1 = b := rfl

theorem norm_planeP (f : EuclideanSpace ℝ (Fin 2)) :
    ‖planeP f‖ ^ 2 = 9 / 100 * (f 0 ^ 2 + (f 1 - f 0) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [planeP, Matrix.toLpLin_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  ring

theorem norm_planeΛ (f : EuclideanSpace ℝ (Fin 2)) :
    ‖planeDatum - planeΛ f‖ ^ 2 = (1 - f 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [planeΛ, planeDatum, Matrix.toLpLin_apply, Matrix.vecHead]

theorem mem_plane (f : EuclideanSpace ℝ (Fin 2)) :
    f ∈ feasible planeP planeΛ planeDatum 1 1 ↔
      f 0 ^ 2 + (f 1 - f 0) ^ 2 ≤ 100 / 9 ∧ (1 - f 0) ^ 2 ≤ 1 := by
  change (‖planeP f‖ ≤ 1 ∧ ‖planeDatum - planeΛ f‖ ≤ 1) ↔ _
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg _), norm_planeP,
    norm_planeΛ]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl <;> linarith

/-- The feasible set of the example has the Chebyshev center `(1, 2/3)`. -/
theorem plane_center :
    IsChebyshevCenter (feasible planeP planeΛ planeDatum 1 1) (planePoint 1 (2 / 3)) := by
  have hd : ∀ f g : EuclideanSpace ℝ (Fin 2),
      ‖f - g‖ ^ 2 = (f 0 - g 0) ^ 2 + (f 1 - g 1) ^ 2 := by
    intro f g
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  refine isChebyshevCenter_of_diameter (a := planePoint 2 (14 / 3))
    (b := planePoint 0 (-(10 / 3))) (r := √17) ?_ ?_ (fun f hf => ?_) ?_
  · rw [mem_plane]; norm_num
  · rw [mem_plane]; norm_num
  · rw [mem_plane] at hf
    obtain ⟨h1, h2⟩ := hf
    rw [mem_closedBall, dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hd]
    have h3 : -1 ≤ 1 - f 0 ∧ 1 - f 0 ≤ 1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)
    have hs0 : 0 ≤ f 0 := by linarith [h3.2]
    have hs2 : f 0 ≤ 2 := by linarith [h3.1]
    have hlow : -(10 / 3) ≤ f 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hup : f 1 ≤ 14 / 3 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have e0 : planePoint 1 (2 / 3) 0 = 1 := rfl
    have e1 : planePoint 1 (2 / 3) 1 = 2 / 3 := rfl
    rw [e0, e1]
    nlinarith
  · have h := hd (planePoint 2 (14 / 3)) (planePoint 0 (-(10 / 3)))
    have h4 : ‖planePoint 2 (14 / 3) - (planePoint 0 (-(10 / 3)))‖ ^ 2 =
        (2 * √17) ^ 2 := by
      rw [h, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_eq ((sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 h4.symm)

/-- The regularizers of the example are the points `(τ, τ)`. -/
theorem plane_regularizers : regularizers planeP planeΛ planeDatum =
    {f | f 0 = f 1 ∧ 0 < f 0 ∧ f 0 < 1} := by
  have hobj : ∀ τ f, objective planeP planeΛ planeDatum τ f =
      (1 - τ) * (9 / 100 * (f 0 ^ 2 + (f 1 - f 0) ^ 2)) + τ * (1 - f 0) ^ 2 := fun τ f => by
    rw [objective, norm_planeP, norm_planeΛ]
  ext f
  constructor
  · rintro ⟨τ, h0, h1, hmin⟩
    have hden : 0 < (1 - τ) * (9 / 100) + τ := by nlinarith
    have hm := hmin (planePoint (τ / ((1 - τ) * (9 / 100) + τ)) (τ / ((1 - τ) * (9 / 100) + τ)))
    have e0 : ∀ x : ℝ, planePoint x x 0 = x := fun _ => rfl
    have e1 : ∀ x : ℝ, planePoint x x 1 = x := fun _ => rfl
    rw [hobj, hobj, e0, e1, sub_self] at hm
    set D : ℝ := (1 - τ) * (9 / 100) + τ with hD
    set x : ℝ := τ / D with hx
    have hxD : x * D = τ := by rw [hx]; field_simp
    have hid : (1 - τ) * (9 / 100 * (f 0 ^ 2 + (f 1 - f 0) ^ 2)) + τ * (1 - f 0) ^ 2 -
        ((1 - τ) * (9 / 100 * (x ^ 2 + 0 ^ 2)) + τ * (1 - x) ^ 2) =
        D * (f 0 - x) ^ 2 + (1 - τ) * (9 / 100) * (f 1 - f 0) ^ 2 := by
      rw [hD] at hxD ⊢
      linear_combination (2 * (f 0 - x)) * hxD
    have hA : 0 ≤ D * (f 0 - x) ^ 2 := by positivity
    have hB : 0 ≤ (1 - τ) * (9 / 100) * (f 1 - f 0) ^ 2 := by
      have : 0 < 1 - τ := by linarith
      positivity
    have hA0 : D * (f 0 - x) ^ 2 = 0 := by linarith
    have hB0 : (1 - τ) * (9 / 100) * (f 1 - f 0) ^ 2 = 0 := by linarith
    have hfx : f 0 = x := by
      have := (mul_eq_zero.1 hA0).resolve_left hden.ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hff : f 1 = f 0 := by
      have hne : (1 - τ) * (9 / 100) ≠ 0 := by
        have : 0 < 1 - τ := by linarith
        positivity
      have := (mul_eq_zero.1 hB0).resolve_left hne
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    refine ⟨hff.symm, ?_, ?_⟩
    · rw [hfx, hx]; positivity
    · rw [hfx, hx, div_lt_one hden, hD]; nlinarith
  · rintro ⟨hff, h0, h1⟩
    set x : ℝ := f 0 with hx
    have hden : 0 < (1 - x) + 9 / 100 * x := by nlinarith
    -- `τ / ((1 - τ) * (9/100) + τ) = x` is solved by `τ = (9/100) x / (1 - x + (9/100) x)`
    set τ : ℝ := 9 / 100 * x / ((1 - x) + 9 / 100 * x) with hτ
    have hτD : τ * ((1 - x) + 9 / 100 * x) = 9 / 100 * x := div_mul_cancel₀ _ hden.ne'
    have hτ0 : 0 < τ := by rw [hτ]; positivity
    have hτ1 : τ < 1 := by rw [hτ, div_lt_one hden]; linarith
    refine ⟨τ, hτ0, hτ1, fun g => ?_⟩
    rw [hobj, hobj, ← hff, sub_self, ← hx]
    have hbal : x * ((1 - τ) * (9 / 100) + τ) = τ := by linear_combination -hτD
    have hid : (1 - τ) * (9 / 100 * (g 0 ^ 2 + (g 1 - g 0) ^ 2)) + τ * (1 - g 0) ^ 2 -
        ((1 - τ) * (9 / 100 * (x ^ 2 + 0 ^ 2)) + τ * (1 - x) ^ 2) =
        ((1 - τ) * (9 / 100) + τ) * (g 0 - x) ^ 2 + (1 - τ) * (9 / 100) * (g 1 - g 0) ^ 2 := by
      linear_combination (2 * (g 0 - x)) * hbal
    have h2 : 0 < 1 - τ := by linarith
    have hA : 0 ≤ ((1 - τ) * (9 / 100) + τ) * (g 0 - x) ^ 2 := by positivity
    have hB : 0 ≤ (1 - τ) * (9 / 100) * (g 1 - g 0) ^ 2 := by positivity
    linarith

/-- In the example the Chebyshev center is not a limit of regularizers. -/
theorem plane_not_mem :
    planePoint 1 (2 / 3) ∉
      closure (regularizers planeP planeΛ planeDatum) := by
  intro h
  have hclosed : IsClosed {f : EuclideanSpace ℝ (Fin 2) | f 0 = f 1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have := closure_minimal (fun f hf => (plane_regularizers ▸ hf).1) hclosed h
  have e0 : planePoint 1 (2 / 3) 0 = 1 := rfl
  have e1 : planePoint 1 (2 / 3) 1 = 2 / 3 := rfl
  rw [Set.mem_ofPred_eq, e0, e1] at this
  norm_num at this

/-- In the example `Λ Λ* = id`. -/
theorem planeΛ_comp_adjoint : planeΛ ∘ₗ LinearMap.adjoint planeΛ = LinearMap.id := by
  have hadj : (Matrix.toEuclideanLin !![(1 : ℝ); 0] :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = LinearMap.adjoint planeΛ := by
    rw [LinearMap.eq_adjoint_iff]
    intro x f
    simp [planeΛ, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two, Matrix.vecHead]
  rw [← hadj]
  refine LinearMap.ext fun x => ?_
  ext i
  fin_cases i
  simp [planeΛ, Matrix.toLpLin_apply, Matrix.vecHead]

/-- In the example the two maps have no common kernel. -/
theorem plane_ker : LinearMap.ker planeP ⊓ LinearMap.ker planeΛ = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hf, -⟩
  have h := norm_planeP f
  rw [LinearMap.mem_ker.1 hf, norm_zero] at h
  have h0 : f 0 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1 - f 0)]
  have h1 : f 1 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1 - f 0)]
  rw [Submodule.mem_bot]
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The model map of the example is not a scaled projection. -/
theorem plane_not_scaled : ¬ IsScaledProjection planeP := by
  intro h
  obtain ⟨c, hcl, hc⟩ := (main _ _ planeP).2 h 1 planeΛ planeΛ_comp_adjoint plane_ker planeDatum 1 1
    one_pos one_pos ⟨planePoint 0 0, by rw [mem_plane]; norm_num⟩
  have hne : (feasible planeP planeΛ planeDatum 1 1).Nonempty :=
    ⟨planePoint 0 0, by rw [mem_plane]; norm_num⟩
  exact plane_not_mem (hc.eq hne plane_center ▸ hcl)

end Example

section Endpoint

/-- The line. -/
abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The datum of the endpoint example. -/
noncomputable def lineDatum : Line := EuclideanSpace.single 0 1

theorem norm_lineDatum : ‖lineDatum‖ = 1 := by simp [lineDatum]

/-- With `P = Λ = id`, `‖y‖ = 1`, `ε = 1` and `η = 2` the feasible set is the unit ball. -/
theorem line_feasible : feasible (LinearMap.id : Line →ₗ[ℝ] Line)
    (LinearMap.id : Line →ₗ[ℝ] Line) lineDatum 1 2 = closedBall 0 1 := by
  ext f
  simp only [feasible, Set.mem_ofPred_eq, LinearMap.id_apply, mem_closedBall_zero_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  calc ‖lineDatum - f‖ ≤ ‖lineDatum‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_lineDatum]; linarith

/-- Its Chebyshev center is `0`. -/
theorem line_center : IsChebyshevCenter (feasible (LinearMap.id : Line →ₗ[ℝ] Line)
    (LinearMap.id : Line →ₗ[ℝ] Line) lineDatum 1 2) 0 := by
  rw [line_feasible]
  refine isChebyshevCenter_of_diameter (a := lineDatum) (b := -lineDatum) (r := 1) ?_ ?_
    (fun f hf => hf) ?_
  · simp [norm_lineDatum]
  · simp [norm_lineDatum]
  · have : lineDatum - -lineDatum = (2 : ℝ) • lineDatum := by module
    rw [this, norm_smul, norm_lineDatum]; norm_num

/-- The center `0` is not a minimizer for any `0 < τ < 1`: for two scaled projections the closure of
the regularizers cannot be replaced by the regularizers. -/
theorem line_not_regularizer : (0 : Line) ∉ regularizers (LinearMap.id : Line →ₗ[ℝ] Line)
    (LinearMap.id : Line →ₗ[ℝ] Line) lineDatum := by
  rintro ⟨τ, h0, h1, h⟩
  have := h (τ • lineDatum)
  have e : lineDatum - τ • lineDatum = (1 - τ) • lineDatum := by module
  simp only [objective, LinearMap.id_apply, norm_zero, sub_zero, e, norm_smul, norm_lineDatum,
    Real.norm_eq_abs, mul_one, sq_abs] at this
  nlinarith

/-- In this example `Λ Λ* = id`. -/
theorem line_comp_adjoint : (LinearMap.id : Line →ₗ[ℝ] Line) ∘ₗ
    LinearMap.adjoint (LinearMap.id : Line →ₗ[ℝ] Line) = LinearMap.id := by
  rw [LinearMap.adjoint_id]; rfl

/-- In this example `P` is the orthogonal projection onto the whole space. -/
theorem line_projection : ((⊤ : Submodule ℝ Line).starProjection : Line →ₗ[ℝ] Line) =
    LinearMap.id :=
  LinearMap.ext fun _ => Submodule.starProjection_eq_self_iff.2 Submodule.mem_top

end Endpoint

/-- A nonempty bounded feasible set forces the condition on the kernels. -/
theorem ker_eq_bot_of_isBounded {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : H →ₗ[ℝ] E} {Λ : H →ₗ[ℝ] F} {y : F} {ε η : ℝ} (hne : (feasible P Λ y ε η).Nonempty)
    (hb : Bornology.IsBounded (feasible P Λ y ε η)) :
    LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥ := by
  obtain ⟨f, hf⟩ := hne
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  rw [eq_bot_iff]
  rintro v ⟨hP, hL⟩
  rw [Submodule.mem_bot]
  by_contra hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ∀ t : ℝ, f + t • v ∈ feasible P Λ y ε η := fun t => by
    have a : P v = 0 := hP
    have b : Λ v = 0 := hL
    simpa [feasible, a, b] using hf
  have h1 := hR _ (hmem ((R + ‖f‖ + 1) / ‖v‖))
  have hR0 : 0 ≤ R := (norm_nonneg f).trans (hR f hf)
  have h2 : ‖((R + ‖f‖ + 1) / ‖v‖) • v‖ = R + ‖f‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h3 : ‖((R + ‖f‖ + 1) / ‖v‖) • v‖ ≤ ‖f + ((R + ‖f‖ + 1) / ‖v‖) • v‖ + ‖f‖ := by
    have := norm_sub_le (f + ((R + ‖f‖ + 1) / ‖v‖) • v) f
    simpa using this
  linarith

/-- The first statement has models. -/
theorem statement_witness : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : FiniteDimensional ℝ H) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : H →ₗ[ℝ] E), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance,
    0, trivial⟩

/-- The second statement has models. -/
theorem observation_witness : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : FiniteDimensional ℝ H) (m : ℕ) (_ : H →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, 0, 0, trivial⟩

/-- The families in the two statements are nonempty: an observation map with `Λ Λ* = id`, a model
map, data and tolerances with a nonempty feasible set. -/
theorem hypotheses_witness : ∃ (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Λ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
    Λ ∘ₗ LinearMap.adjoint Λ = LinearMap.id ∧ LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥ ∧
      (feasible P Λ y 1 1).Nonempty :=
  ⟨planeP, planeΛ, planeDatum, planeΛ_comp_adjoint, plane_ker, ⟨planePoint 0 0, by
    rw [mem_plane]; norm_num⟩⟩

/-- The identity is a scaled projection: the second condition of `ObservationStatement` and the
first one of `Statement` hold for it. -/
theorem isScaledProjection_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : IsScaledProjection (LinearMap.id : H →ₗ[ℝ] H) :=
  isScaledProjection_iff_normSq.2 ⟨1, ⊤, fun f => by
    rw [Submodule.starProjection_eq_self_iff.2 Submodule.mem_top, one_mul, LinearMap.id_apply]⟩

end ChebyshevRegularization
