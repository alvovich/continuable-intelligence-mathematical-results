import ChebyshevRegularization.Negative
import ChebyshevRegularization.Positive

set_option autoImplicit false

/-!
# The two characterizations
-/

namespace ChebyshevRegularization

open Metric Module RealInnerProductSpace

universe u v

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinates of the orthogonal projection onto `S` in an orthonormal basis of `S`. -/
noncomputable def coordinates (S : Submodule ℝ H) : H →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ S)) :=
  (stdOrthonormalBasis ℝ S).repr.toLinearEquiv.toLinearMap ∘ₗ
    (S.orthogonalProjectionOnto : H →ₗ[ℝ] S)

theorem norm_coordinates (S : Submodule ℝ H) (f : H) :
    ‖coordinates S f‖ = ‖S.starProjection f‖ := by
  change ‖(stdOrthonormalBasis ℝ S).repr (S.orthogonalProjectionOnto f)‖ = _
  rw [LinearIsometryEquiv.norm_map]
  rfl

theorem coordinates_comp_adjoint (S : Submodule ℝ H) :
    coordinates S ∘ₗ LinearMap.adjoint (coordinates S) = LinearMap.id := by
  have hadj : S.subtype ∘ₗ (stdOrthonormalBasis ℝ S).repr.symm.toLinearEquiv.toLinearMap =
      LinearMap.adjoint (coordinates S) := by
    rw [LinearMap.eq_adjoint_iff]
    intro x f
    change ⟪(((stdOrthonormalBasis ℝ S).repr.symm x : S) : H), f⟫ =
      ⟪x, (stdOrthonormalBasis ℝ S).repr (S.orthogonalProjectionOnto f)⟫
    rw [← LinearIsometryEquiv.inner_map_map (stdOrthonormalBasis ℝ S).repr.symm x,
      LinearIsometryEquiv.symm_apply_apply, Submodule.coe_inner]
    change _ = ⟪(((stdOrthonormalBasis ℝ S).repr.symm x : S) : H), S.starProjection f⟫
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
      ((stdOrthonormalBasis ℝ S).repr.symm x).2]
  rw [← hadj]
  refine LinearMap.ext fun x => ?_
  change (stdOrthonormalBasis ℝ S).repr
    (S.orthogonalProjectionOnto (((stdOrthonormalBasis ℝ S).repr.symm x : S) : H)) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ H] in
/-- The squared length of the projection onto the orthogonal complement of a unit vector. -/
theorem normSq_starProjection_compl {v : H} (hv : ‖v‖ = 1) (f : H) :
    ‖(ℝ ∙ v)ᗮ.starProjection f‖ ^ 2 = ‖f‖ ^ 2 - ⟪v, f⟫ ^ 2 := by
  have h := (ℝ ∙ v).norm_sq_eq_add_norm_sq_starProjection f
  rw [Submodule.starProjection_unit_singleton ℝ hv, norm_smul, hv, mul_one, Real.norm_eq_abs,
    sq_abs] at h
  linarith

omit [FiniteDimensional ℝ H] in
theorem starProjection_compl_self {v : H} : (ℝ ∙ v)ᗮ.starProjection v = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self v)

omit [FiniteDimensional ℝ H] in
/-- Along a direction in the kernel of the second map, every regularizer is stationary for the
first one. -/
theorem inner_eq_zero_of_regularizer {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {a : H → F} {S : H →ₗ[ℝ] F} {B : H → G} {p q : ℝ} (hp : 0 < p) {c v : H}
    (ha : ∀ x : ℝ, a (c + x • v) = a c + x • S v) (hB : ∀ x : ℝ, B (c + x • v) = B c)
    (hmin : ∀ f, p * ‖a c‖ ^ 2 + q * ‖B c‖ ^ 2 ≤ p * ‖a f‖ ^ 2 + q * ‖B f‖ ^ 2) :
    ⟪a c, S v⟫ = 0 := by
  have h1 : ∀ x : ℝ, 0 ≤ 2 * x * ⟪a c, S v⟫ + x ^ 2 * ‖S v‖ ^ 2 := by
    intro x
    have h := hmin (c + x • v)
    rw [ha, hB, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h
    have : 0 ≤ p * (2 * x * ⟪a c, S v⟫ + x ^ 2 * ‖S v‖ ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right this hp
  by_contra hne
  by_cases hS : S v = 0
  · exact hne (by rw [hS, inner_zero_right])
  · have hpos : 0 < ‖S v‖ ^ 2 := by positivity
    have h := h1 (-⟪a c, S v⟫ / ‖S v‖ ^ 2)
    have e : 2 * (-⟪a c, S v⟫ / ‖S v‖ ^ 2) * ⟪a c, S v⟫ +
        (-⟪a c, S v⟫ / ‖S v‖ ^ 2) ^ 2 * ‖S v‖ ^ 2 = -(⟪a c, S v⟫ ^ 2 / ‖S v‖ ^ 2) := by
      field_simp
      ring
    rw [e] at h
    have : 0 < ⟪a c, S v⟫ ^ 2 / ‖S v‖ ^ 2 := by positivity
    linarith

end

/-- The strict form of the negative half for a model map. -/
theorem exists_observation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : H →ₗ[ℝ] E} (hP : ¬ IsScaledProjection P) :
    ∃ (m : ℕ) (Λ : H →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (c : H),
      Λ ∘ₗ LinearMap.adjoint Λ = LinearMap.id ∧ LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥ ∧ 0 < ε ∧
        (feasible P Λ y ε 1).Nonempty ∧ IsChebyshevCenter (feasible P Λ y ε 1) c ∧
          c ∉ closure (regularizers P Λ y) := by
  obtain ⟨v, w, c, R, hv, hPv, hR, hne, hc, hcv⟩ := exists_slab hP
  set S : Submodule ℝ H := (ℝ ∙ v)ᗮ with hS
  have hset : feasible P (coordinates S) (coordinates S w) R 1 =
      {f : H | ‖P f‖ ≤ R ∧ ‖w - f‖ ^ 2 - ⟪v, w - f⟫ ^ 2 ≤ 1} := by
    ext f
    refine and_congr Iff.rfl ?_
    rw [← map_sub, norm_coordinates, ← normSq_starProjection_compl hv, hS,
      sq_le_one_iff₀ (norm_nonneg _)]
  have hΛv : coordinates S v = 0 := by
    rw [← norm_eq_zero, norm_coordinates, hS, starProjection_compl_self, norm_zero]
  refine ⟨_, coordinates S, coordinates S w, R, c, coordinates_comp_adjoint S, ?_, hR, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxP, hxΛ⟩
    have hx0 : S.starProjection x = 0 := by
      rw [← norm_eq_zero, ← norm_coordinates, LinearMap.mem_ker.1 hxΛ, norm_zero]
    have hxs : x ∈ ℝ ∙ v := by
      have := (Submodule.starProjection_apply_eq_zero_iff _).1 hx0
      rwa [hS, Submodule.orthogonal_orthogonal] at this
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxs
    have : t • P v = 0 := by rw [← map_smul]; exact LinearMap.mem_ker.1 hxP
    rcases smul_eq_zero.1 this with ht | ht
    · rw [ht, zero_smul]; exact Submodule.zero_mem _
    · exact absurd ht hPv
  · rw [hset]; exact hne
  · rw [hset]; exact hc
  · intro hcl
    have hclosed : IsClosed {f : H | ⟪P f, P v⟫ = 0} :=
      isClosed_eq ((P.continuous_of_finiteDimensional).inner continuous_const) continuous_const
    refine hcv (closure_minimal ?_ hclosed hcl)
    rintro f ⟨τ, -, hτ1, hmin⟩
    refine inner_eq_zero_of_regularizer (a := fun f => P f) (S := P)
      (B := fun f => coordinates S w - coordinates S f) (p := 1 - τ) (q := τ) (by linarith)
      (fun x => by rw [map_add, map_smul]) (fun x => by rw [map_add, map_smul, hΛv]; simp) hmin

/-- The strict form of the negative half for an observation map. -/
theorem exists_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Λ : H →ₗ[ℝ] F} (hΛ : ¬ IsScaledProjection Λ) :
    ∃ (V : Submodule ℝ H) (y : F) (η : ℝ) (c : H),
      LinearMap.ker (V.starProjection : H →ₗ[ℝ] H) ⊓ LinearMap.ker Λ = ⊥ ∧ 0 < η ∧
        (feasible (V.starProjection : H →ₗ[ℝ] H) Λ y 1 η).Nonempty ∧
          IsChebyshevCenter (feasible (V.starProjection : H →ₗ[ℝ] H) Λ y 1 η) c ∧
            c ∉ closure (regularizers (V.starProjection : H →ₗ[ℝ] H) Λ y) := by
  obtain ⟨v, w, c, R, hv, hΛv, hR, hne, hc, hcv⟩ := exists_slab hΛ
  set S : Submodule ℝ H := (ℝ ∙ v)ᗮ with hS
  have hmem : ∀ f, f ∈ feasible (S.starProjection : H →ₗ[ℝ] H) Λ (Λ w) 1 R ↔
      w - f ∈ {f : H | ‖Λ f‖ ≤ R ∧ ‖w - f‖ ^ 2 - ⟪v, w - f⟫ ^ 2 ≤ 1} := by
    intro f
    change (‖S.starProjection f‖ ≤ 1 ∧ ‖Λ w - Λ f‖ ≤ R) ↔
      (‖Λ (w - f)‖ ≤ R ∧ ‖w - (w - f)‖ ^ 2 - ⟪v, w - (w - f)⟫ ^ 2 ≤ 1)
    rw [sub_sub_cancel, ← map_sub, ← normSq_starProjection_compl hv,
      sq_le_one_iff₀ (norm_nonneg _)]
    exact and_comm
  have hSv : S.starProjection v = 0 := starProjection_compl_self
  refine ⟨S, Λ w, R, w - c, ?_, hR, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxP, hxΛ⟩
    have hxs : x ∈ ℝ ∙ v := by
      have := (Submodule.starProjection_apply_eq_zero_iff S).1 (LinearMap.mem_ker.1 hxP)
      rwa [hS, Submodule.orthogonal_orthogonal] at this
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxs
    have : t • Λ v = 0 := by rw [← map_smul]; exact LinearMap.mem_ker.1 hxΛ
    rcases smul_eq_zero.1 this with ht | ht
    · rw [ht, zero_smul]; exact Submodule.zero_mem _
    · exact absurd ht hΛv
  · obtain ⟨f, hf⟩ := hne
    exact ⟨w - f, (hmem _).2 (by rw [sub_sub_cancel]; exact hf)⟩
  · obtain ⟨r, hsub, hmin⟩ := hc
    refine ⟨r, fun f hf => ?_, fun c' r' h => hmin (w - c') r' fun f hf => ?_⟩
    · have := hsub ((hmem f).1 hf)
      rw [mem_closedBall, dist_eq_norm] at this ⊢
      rw [show f - (w - c) = -(w - f - c) by abel, norm_neg]
      exact this
    · have := h ((hmem (w - f)).2 (by rw [sub_sub_cancel]; exact hf))
      rw [mem_closedBall, dist_eq_norm] at this ⊢
      rw [show f - (w - c') = -(w - f - c') by abel, norm_neg]
      exact this
  · intro hcl
    have hclosed : IsClosed {f : H | ⟪Λ w - Λ f, Λ v⟫ = 0} :=
      isClosed_eq ((continuous_const.sub (Λ.continuous_of_finiteDimensional)).inner
        continuous_const) continuous_const
    have h0 : ⟪Λ w - Λ (w - c), Λ v⟫ = 0 := by
      refine closure_minimal ?_ hclosed hcl
      rintro f ⟨τ, hτ0, -, hmin⟩
      have := inner_eq_zero_of_regularizer (a := fun f => Λ w - Λ f) (S := -Λ)
        (B := fun f => S.starProjection f) (p := τ) (q := 1 - τ) (c := f) (v := v) hτ0
        (fun x => by rw [map_add, map_smul, LinearMap.neg_apply]; module)
        (fun x => by rw [map_add, map_smul, hSv, smul_zero, add_zero])
        (fun f' => by
          have := hmin f'
          simp only [objective] at this
          change τ * ‖Λ w - Λ f‖ ^ 2 + (1 - τ) * ‖(S.starProjection : H →ₗ[ℝ] H) f‖ ^ 2 ≤
            τ * ‖Λ w - Λ f'‖ ^ 2 + (1 - τ) * ‖(S.starProjection : H →ₗ[ℝ] H) f'‖ ^ 2
          linarith)
      simpa using this
    apply hcv
    rw [map_sub, sub_sub_cancel] at h0
    exact h0

/-- An observation map with `Λ Λ* = id` is a scaled projection. -/
theorem isScaledProjection_of_comp_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : H →ₗ[ℝ] F} {β : ℝ}
    (h : Λ ∘ₗ LinearMap.adjoint Λ = β • LinearMap.id) : IsScaledProjection Λ := by
  by_contra hΛ
  obtain ⟨e, g, lam, mu, he, hg, -, hlam, hmu, hAe, hAg⟩ := exists_eigenpair hΛ
  have key : ∀ (x : H) (l : ℝ), LinearMap.adjoint Λ (Λ x) = l • x → ‖x‖ = 1 → 0 < l → l = β := by
    intro x l hx hx1 hl
    have h1 : Λ (LinearMap.adjoint Λ (Λ x)) = β • Λ x := LinearMap.congr_fun h (Λ x)
    rw [hx, map_smul] at h1
    have hne : Λ x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      rcases smul_eq_zero.1 hx.symm with h2 | h2
      · exact hl.ne' h2
      · rw [h2, norm_zero] at hx1; exact zero_ne_one hx1
    have h2 : (l - β) • Λ x = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hne)
  have h1 := key e lam hAe he hlam
  have h2 := key g mu hAg hg (hlam.trans hmu)
  linarith

/-- Regularization recovers the Chebyshev center for every `Λ` with `Λ Λ* = id` exactly when
`P* P` is a multiple of an orthogonal projection. -/
theorem main : Statement.{u, v} := by
  intro H _ _ _ E _ _ _ P
  constructor
  · intro h
    by_contra hP
    obtain ⟨m, Λ, y, ε, c, hΛ, hker, hε, hne, hc, hcl⟩ := exists_observation hP
    obtain ⟨c', hc'cl, hc'⟩ := h m Λ hΛ hker y ε 1 hε one_pos hne
    exact hcl (hc.eq hne hc' ▸ hc'cl)
  · intro hP m Λ hΛ hker
    exact recovers_of_scaled hP
      (isScaledProjection_of_comp_adjoint (β := 1) (by rw [hΛ, one_smul])) hker

theorem isScaledProjection_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (V : Submodule ℝ H) :
    IsScaledProjection (V.starProjection : H →ₗ[ℝ] H) := by
  refine ⟨1, V, ?_⟩
  have hadj : LinearMap.adjoint (V.starProjection : H →ₗ[ℝ] H) =
      (V.starProjection : H →ₗ[ℝ] H) := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    exact fun x y => V.inner_starProjection_left_eq_right x y
  rw [hadj, one_smul]
  refine LinearMap.ext fun x => ?_
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem V x)

/-- Regularization recovers the Chebyshev center for every orthogonal projection `P` exactly when
`Λ* Λ` is a multiple of an orthogonal projection. -/
theorem observation_main : ObservationStatement.{u} := by
  intro H _ _ _ m Λ
  constructor
  · intro h
    by_contra hΛ
    obtain ⟨V, y, η, c, hker, hη, hne, hc, hcl⟩ := exists_projection hΛ
    obtain ⟨c', hc'cl, hc'⟩ := h V hker y 1 η one_pos hη hne
    exact hcl (hc.eq hne hc' ▸ hc'cl)
  · intro hΛ V hker
    exact recovers_of_scaled (isScaledProjection_starProjection V) hΛ hker

end ChebyshevRegularization
