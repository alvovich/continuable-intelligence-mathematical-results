import ChebyshevRegularization.Center

set_option autoImplicit false

/-!
# Two scaled projections

When `P* P` and `Λ* Λ` are multiples of the orthogonal projections onto `V` and `U`, the feasible
set is symmetric about a line which contains all regularizers.
-/

namespace ChebyshevRegularization

open Metric RealInnerProductSpace

section Symmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem normSq_add {g h : H} (s : ℝ) (hg : ⟪g, h⟫ = 0) :
    ‖s • g + h‖ ^ 2 = s ^ 2 * ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem exists_decomp (g x : H) : ∃ (s : ℝ) (h : H), ⟪g, h⟫ = 0 ∧ x = s • g + h := by
  refine ⟨⟪g, x⟫ / ‖g‖ ^ 2, x - (⟪g, x⟫ / ‖g‖ ^ 2) • g, ?_, by abel⟩
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hg : g = 0
  · simp [hg]
  · have : ‖g‖ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- A Chebyshev center of a set that is symmetric about the line `k + ℝ g` lies on this line. -/
theorem center_on_line {K : Set H} (hK : K.Nonempty) {g k c : H}
    (hsymm : ∀ (s : ℝ) (h : H), ⟪g, h⟫ = 0 → k + (s • g + h) ∈ K → k + (s • g + -h) ∈ K)
    (hc : IsChebyshevCenter K c) : ∃ s : ℝ, c = k + s • g := by
  obtain ⟨s, h, hgh, hdec⟩ := exists_decomp g (c - k)
  have hcdec : c = k + (s • g + h) := by rw [← hdec]; abel
  have hc' : IsChebyshevCenter K (k + (s • g + -h)) := by
    obtain ⟨r, hsub, hmin⟩ := hc
    refine ⟨r, fun x hx => ?_, hmin⟩
    obtain ⟨sx, hx', hgx, hxdec⟩ := exists_decomp g (x - k)
    have hxd : x = k + (sx • g + hx') := by rw [← hxdec]; abel
    have hmem := hsub (hsymm sx hx' hgx (hxd ▸ hx))
    rw [mem_closedBall, dist_eq_norm] at hmem ⊢
    have e1 : x - (k + (s • g + -h)) = (sx - s) • g + (hx' + h) := by
      rw [hxd]; module
    have e2 : k + (sx • g + -hx') - c = (sx - s) • g + -(hx' + h) := by
      rw [hcdec]; module
    have hg1 : ⟪g, hx' + h⟫ = 0 := by rw [inner_add_right, hgx, hgh, add_zero]
    have hg2 : ⟪g, -(hx' + h)⟫ = 0 := by rw [inner_neg_right, hg1, neg_zero]
    have hn : ‖x - (k + (s • g + -h))‖ ^ 2 = ‖k + (sx • g + -hx') - c‖ ^ 2 := by
      rw [e1, e2, normSq_add _ hg1, normSq_add _ hg2, norm_neg]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn]
    exact hmem
  have heq := hc.eq hK hc'
  rw [hcdec] at heq
  have hh : h = -h := add_left_cancel (add_left_cancel heq)
  have h0 : h = 0 := by
    have : (2 : ℝ) • h = 0 := by rw [two_smul]; nth_rewrite 2 [hh]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  exact ⟨s, by rw [hcdec, h0, add_zero]⟩

/-- If points with a negative coordinate along `g` may be reflected, a Chebyshev center
`k + s g` can be written with a nonnegative coordinate. -/
theorem center_coord_nonneg {K : Set H} (hK : K.Nonempty) {g k : H} {s : ℝ}
    (hneg : ∀ (t : ℝ) (h : H), ⟪g, h⟫ = 0 → t ≤ 0 → k + (t • g + h) ∈ K →
      k + ((-t) • g + h) ∈ K)
    (hc : IsChebyshevCenter K (k + s • g)) : g = 0 ∨ 0 ≤ s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hg, hs⟩ := hcon
  have hδ : 0 < ‖g‖ ^ 2 := by positivity
  obtain ⟨r, hsub, hmin⟩ := hc
  obtain ⟨x₀, hx₀⟩ := hK
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 (hsub hx₀))
  have key₀ : ∀ (t : ℝ) (h : H), ⟪g, h⟫ = 0 → 0 ≤ t → k + (t • g + h) ∈ K →
      ‖t • g + h‖ ^ 2 ≤ r ^ 2 - s ^ 2 * ‖g‖ ^ 2 := by
    intro t h hgh ht hmem
    have h1 := hsub hmem
    rw [mem_closedBall, dist_eq_norm] at h1
    have e1 : k + (t • g + h) - (k + s • g) = (t - s) • g + h := by module
    rw [e1] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [normSq_add _ hgh] at h2
    rw [normSq_add _ hgh]
    nlinarith [mul_nonneg (mul_nonneg ht (neg_nonneg.2 hs.le)) hδ.le]
  have key : ∀ x ∈ K, ‖x - k‖ ^ 2 ≤ r ^ 2 - s ^ 2 * ‖g‖ ^ 2 := by
    intro x hx
    obtain ⟨t, h, hgh, hdec⟩ := exists_decomp g (x - k)
    have hxd : x = k + (t • g + h) := by rw [← hdec]; abel
    rw [hdec]
    rcases le_total 0 t with ht | ht
    · exact key₀ t h hgh ht (hxd ▸ hx)
    · have := key₀ (-t) h hgh (neg_nonneg.2 ht) (hneg t h hgh ht (hxd ▸ hx))
      rw [normSq_add _ hgh] at this ⊢
      rwa [neg_sq] at this
  have hnn : 0 ≤ r ^ 2 - s ^ 2 * ‖g‖ ^ 2 := (sq_nonneg _).trans (key x₀ hx₀)
  have hs2 : 0 < s ^ 2 * ‖g‖ ^ 2 := mul_pos (by nlinarith) hδ
  have hle := hmin k (√(r ^ 2 - s ^ 2 * ‖g‖ ^ 2)) fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (key x hx)
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (by rintro rfl; nlinarith)
  have hlt : √(r ^ 2 - s ^ 2 * ‖g‖ ^ 2) < r := by
    rw [Real.sqrt_lt' hrpos]; linarith
  linarith

/-- The Chebyshev center of a set with the two symmetries of the feasible set. -/
theorem center_on_segment {K : Set H} (hK : K.Nonempty) {g k c : H}
    (hsymm : ∀ (s : ℝ) (h : H), ⟪g, h⟫ = 0 → k + (s • g + h) ∈ K → k + (s • g + -h) ∈ K)
    (hneg : ∀ (t : ℝ) (h : H), ⟪g, h⟫ = 0 → t ≤ 0 → k + (t • g + h) ∈ K →
      k + ((-t) • g + h) ∈ K)
    (hone : ∀ (t : ℝ) (h : H), ⟪g, h⟫ = 0 → 1 ≤ t → k + (t • g + h) ∈ K →
      k + ((2 - t) • g + h) ∈ K)
    (hc : IsChebyshevCenter K c) : ∃ s ∈ Set.Icc (0 : ℝ) 1, c = k + s • g := by
  obtain ⟨s, rfl⟩ := center_on_line hK hsymm hc
  by_cases hg : g = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hg, smul_zero, smul_zero]⟩
  have h0 : 0 ≤ s := (center_coord_nonneg hK hneg hc).resolve_left hg
  have h1 : 0 ≤ 1 - s := by
    have hc' : IsChebyshevCenter K ((k + g) + (1 - s) • -g) := by
      have : (k + g) + (1 - s) • -g = k + s • g := by module
      rw [this]; exact hc
    refine (center_coord_nonneg hK (g := -g) (k := k + g) ?_ hc').resolve_left (neg_ne_zero.2 hg)
    intro t h hgh ht hmem
    have hgh' : ⟪g, h⟫ = 0 := by rw [inner_neg_left] at hgh; linarith
    have e1 : k + g + (t • -g + h) = k + ((1 - t) • g + h) := by module
    have e2 : k + g + ((-t) • -g + h) = k + ((2 - (1 - t)) • g + h) := by module
    rw [e1] at hmem
    rw [e2]
    exact hone (1 - t) h hgh' (by linarith) hmem
  exact ⟨s, ⟨h0, by linarith⟩, rfl⟩

end Symmetry

section Projections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem normSq_of_adjoint {T : H →ₗ[ℝ] E} {α : ℝ} {V : Submodule ℝ H}
    (h : LinearMap.adjoint T ∘ₗ T = α • (V.starProjection : H →ₗ[ℝ] H)) (f : H) :
    ‖T f‖ ^ 2 = α * ‖V.starProjection f‖ ^ 2 := by
  have h1 : LinearMap.adjoint T (T f) = α • V.starProjection f := LinearMap.congr_fun h f
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, h1, real_inner_smul_left,
    ← real_inner_self_eq_norm_sq, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem V f)]

/-- The factor of a scaled projection may be taken positive. -/
theorem IsScaledProjection.exists_pos {T : H →ₗ[ℝ] E} (hT : IsScaledProjection T) :
    ∃ (α : ℝ) (V : Submodule ℝ H), 0 < α ∧
      LinearMap.adjoint T ∘ₗ T = α • (V.starProjection : H →ₗ[ℝ] H) := by
  obtain ⟨α, V, h⟩ := hT
  rcases lt_or_ge 0 α with hα | hα
  · exact ⟨α, V, hα, h⟩
  · refine ⟨1, ⊥, one_pos, ?_⟩
    ext f
    have h1 := normSq_of_adjoint h f
    have h2 : ‖T f‖ ^ 2 ≤ 0 := by
      rw [h1]; exact mul_nonpos_of_nonpos_of_nonneg hα (sq_nonneg _)
    have h3 : T f = 0 := by
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    simp [h3]

/-- The squared residual is a constant plus a multiple of a squared distance. -/
theorem exists_residual {Λ : H →ₗ[ℝ] F} {β : ℝ} {U : Submodule ℝ H} (hβ : 0 < β)
    (h : LinearMap.adjoint Λ ∘ₗ Λ = β • (U.starProjection : H →ₗ[ℝ] H)) (y : F) :
    ∃ (z : H) (κ : ℝ), ∀ f, ‖y - Λ f‖ ^ 2 = κ + β * ‖U.starProjection (f - z)‖ ^ 2 := by
  have hN : LinearMap.adjoint Λ y ∈ U := by
    rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
    intro w hw
    have h0 : Λ w = 0 := by
      have := normSq_of_adjoint h w
      rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hw, norm_zero] at this
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [this]; ring)
    rw [LinearMap.adjoint_inner_right, h0, inner_zero_left]
  set z : H := β⁻¹ • LinearMap.adjoint Λ y with hz
  have hΛz : LinearMap.adjoint Λ (Λ z) = LinearMap.adjoint Λ y := by
    have h1 : LinearMap.adjoint Λ (Λ z) = β • U.starProjection z := LinearMap.congr_fun h z
    rw [h1, hz, map_smul, Submodule.starProjection_eq_self_iff.2 hN, smul_smul,
      mul_inv_cancel₀ hβ.ne', one_smul]
  refine ⟨z, ‖y - Λ z‖ ^ 2, fun f => ?_⟩
  have e : y - Λ f = (y - Λ z) - Λ (f - z) := by rw [map_sub]; abel
  have horth : ⟪y - Λ z, Λ (f - z)⟫ = 0 := by
    rw [← LinearMap.adjoint_inner_left, map_sub, hΛz, sub_self, inner_zero_left]
  rw [e, norm_sub_sq_real, horth, normSq_of_adjoint h]
  ring

theorem exists_three_parts (V U : Submodule ℝ H) (z : H) :
    ∃ g k k' : H, g ∈ V ∧ g ∈ U ∧ k ∈ Vᗮ ∧ k' ∈ Uᗮ ∧ z = g + k + k' := by
  have hsup : Vᗮ ⊔ Uᗮ = (V ⊓ U)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal (Vᗮ ⊔ Uᗮ), ← Submodule.inf_orthogonal,
      Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal]
  have hmem : z - (V ⊓ U).starProjection z ∈ Vᗮ ⊔ Uᗮ := by
    rw [hsup]; exact Submodule.sub_starProjection_mem_orthogonal z
  obtain ⟨k, hk, k', hk', hsum⟩ := Submodule.mem_sup.1 hmem
  have hg := Submodule.starProjection_apply_mem (V ⊓ U) z
  refine ⟨_, k, k', hg.1, hg.2, hk, hk', ?_⟩
  rw [add_assoc, hsum]; abel

/-- The data of the feasible set of two scaled projections. -/
private theorem proj_normSq {W : Submodule ℝ H} {g : H} (hg : g ∈ W) (s : ℝ) {h : H}
    (hgh : ⟪g, h⟫ = 0) :
    ‖W.starProjection (s • g + h)‖ ^ 2 = s ^ 2 * ‖g‖ ^ 2 + ‖W.starProjection h‖ ^ 2 := by
  have h1 : W.starProjection g = g := Submodule.starProjection_eq_self_iff.2 hg
  have h2 : ⟪g, W.starProjection h⟫ = 0 := by
    rw [← Submodule.inner_starProjection_left_eq_right, h1, hgh]
  rw [map_add, map_smul, h1, normSq_add s h2]

private theorem proj_normSq' {W : Submodule ℝ H} {g : H} (hg : g ∈ W) (s : ℝ) (r : H) :
    ‖W.starProjection (s • g + r)‖ ^ 2 =
      s ^ 2 * ‖g‖ ^ 2 + 2 * s * ⟪g, r⟫ + ‖W.starProjection r‖ ^ 2 := by
  have h1 : W.starProjection g = g := Submodule.starProjection_eq_self_iff.2 hg
  have h2 : ⟪g, W.starProjection r⟫ = ⟪g, r⟫ := by
    rw [← Submodule.inner_starProjection_left_eq_right, h1]
  rw [map_add, map_smul, h1, norm_add_sq_real, real_inner_smul_left, h2, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The feasible set of maps without a common kernel is bounded. -/
theorem feasible_isBounded {P : H →ₗ[ℝ] E} {Λ : H →ₗ[ℝ] F}
    (hker : LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥) (y : F) (ε η : ℝ) :
    Bornology.IsBounded (feasible P Λ y ε η) := by
  have hk : LinearMap.ker (P.prod Λ) = ⊥ := by rw [LinearMap.ker_prod, hker]
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith (P.prod Λ) hk
  have himg : Bornology.IsBounded ((P.prod Λ) '' feasible P Λ y ε η) := by
    refine (isBounded_closedBall (x := (0 : E)) (r := ε)).prod
      (isBounded_closedBall (x := y) (r := η)) |>.subset ?_
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [dist_eq_norm] using hf.1
    · rw [mem_closedBall', dist_eq_norm]; exact hf.2
  exact (hC.isBounded_preimage himg).subset (Set.subset_preimage_image _ _)

/-- For two scaled projections without a common kernel, regularization recovers the Chebyshev
center. -/
theorem recovers_of_scaled {P : H →ₗ[ℝ] E} {Λ : H →ₗ[ℝ] F} (hP : IsScaledProjection P)
    (hΛ : IsScaledProjection Λ) (hker : LinearMap.ker P ⊓ LinearMap.ker Λ = ⊥) :
    RegularizationRecovers P Λ := by
  intro y ε η hε hη hne
  obtain ⟨c, hc⟩ := exists_isChebyshevCenter hne (feasible_isBounded hker y ε η)
  refine ⟨c, ?_, hc⟩
  obtain ⟨α, V, hα, hPV⟩ := hP.exists_pos
  obtain ⟨β, U, hβ, hΛU⟩ := hΛ.exists_pos
  obtain ⟨z, κ, hz⟩ := exists_residual hβ hΛU y
  obtain ⟨g, k, k', hgV, hgU, hk, hk', hzdec⟩ := exists_three_parts V U z
  have hPk : ∀ h, ‖P (k + h)‖ ^ 2 = α * ‖V.starProjection h‖ ^ 2 := fun h => by
    rw [normSq_of_adjoint hPV, map_add, (Submodule.starProjection_apply_eq_zero_iff _).2 hk,
      zero_add]
  have hΛk : ∀ h, ‖y - Λ (k + h)‖ ^ 2 = κ + β * ‖U.starProjection ((-1 : ℝ) • g + h)‖ ^ 2 :=
    fun h => by
      rw [hz]
      have : k + h - z = ((-1 : ℝ) • g + h) - k' := by rw [hzdec]; module
      rw [this, map_sub, (Submodule.starProjection_apply_eq_zero_iff _).2 hk', sub_zero]
  have hmem : ∀ h, k + h ∈ feasible P Λ y ε η ↔
      α * ‖V.starProjection h‖ ^ 2 ≤ ε ^ 2 ∧
        κ + β * ‖U.starProjection ((-1 : ℝ) • g + h)‖ ^ 2 ≤ η ^ 2 := fun h => by
    rw [← hPk, ← hΛk]
    exact and_congr (sq_le_sq₀ (norm_nonneg _) hε.le).symm (sq_le_sq₀ (norm_nonneg _) hη.le).symm
  have hcoord : ∀ (s : ℝ) (h : H), ⟪g, h⟫ = 0 → (k + (s • g + h) ∈ feasible P Λ y ε η ↔
      α * (s ^ 2 * ‖g‖ ^ 2 + ‖V.starProjection h‖ ^ 2) ≤ ε ^ 2 ∧
        κ + β * ((s - 1) ^ 2 * ‖g‖ ^ 2 + ‖U.starProjection h‖ ^ 2) ≤ η ^ 2) := by
    intro s h hgh
    have e : (-1 : ℝ) • g + (s • g + h) = (s - 1) • g + h := by module
    rw [hmem, e, proj_normSq hgV s hgh, proj_normSq hgU (s - 1) hgh]
  have hδ : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
  obtain ⟨τ, hτ, rfl⟩ := center_on_segment hne (g := g) (k := k)
    (fun s h hgh hs => by
      have hgh' : ⟪g, -h⟫ = 0 := by rw [inner_neg_right, hgh, neg_zero]
      rw [hcoord s h hgh] at hs
      rw [hcoord s (-h) hgh', map_neg, map_neg, norm_neg, norm_neg]
      exact hs)
    (fun t h hgh ht hs => by
      rw [hcoord t h hgh] at hs
      rw [hcoord (-t) h hgh]
      refine ⟨by rw [neg_sq]; exact hs.1, le_trans ?_ hs.2⟩
      have : (-t - 1) ^ 2 * ‖g‖ ^ 2 ≤ (t - 1) ^ 2 * ‖g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) hδ
      nlinarith)
    (fun t h hgh ht hs => by
      rw [hcoord t h hgh] at hs
      rw [hcoord (2 - t) h hgh]
      refine ⟨le_trans ?_ hs.1, ?_⟩
      · have : (2 - t) ^ 2 * ‖g‖ ^ 2 ≤ t ^ 2 * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hδ
        nlinarith
      · have : (2 - t - 1) ^ 2 = (t - 1) ^ 2 := by ring
        rw [this]; exact hs.2) hc
  -- the points of the open segment are regularizers
  have hreg : (fun t : ℝ => k + t • g) '' Set.Ioo 0 1 ⊆ regularizers P Λ y := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hden : 0 < (1 - t) * β + t * α := by
      have := mul_pos (sub_pos.2 ht1) hβ
      have := mul_pos ht0 hα
      linarith
    refine ⟨t * α / ((1 - t) * β + t * α), by positivity, ?_, fun f => ?_⟩
    · rw [div_lt_one hden]
      have := mul_pos (sub_pos.2 ht1) hβ
      linarith
    · obtain ⟨r, hr⟩ : ∃ r, f = k + (t • g + r) := ⟨f - k - t • g, by abel⟩
      have hobj : ∀ r, objective P Λ y (t * α / ((1 - t) * β + t * α)) (k + (t • g + r)) =
          objective P Λ y (t * α / ((1 - t) * β + t * α)) (k + t • g) +
            α * β / ((1 - t) * β + t * α) *
              ((1 - t) * ‖V.starProjection r‖ ^ 2 + t * ‖U.starProjection r‖ ^ 2) := by
        intro r
        have e0 : k + t • g = k + (t • g + (0 : H)) := by rw [add_zero]
        have e1 : ∀ r : H, (-1 : ℝ) • g + (t • g + r) = (t - 1) • g + r := fun r => by module
        rw [e0, objective, objective, hPk, hPk, hΛk, hΛk, e1, e1, proj_normSq' hgV,
          proj_normSq' hgV, proj_normSq' hgU, proj_normSq' hgU, map_zero, map_zero, norm_zero,
          inner_zero_right]
        field_simp
        ring
      rw [hr, hobj]
      have h1 : 0 ≤ (1 - t) * ‖V.starProjection r‖ ^ 2 + t * ‖U.starProjection r‖ ^ 2 := by
        have := mul_nonneg (sub_pos.2 ht1).le (sq_nonneg ‖V.starProjection r‖)
        have := mul_nonneg ht0.le (sq_nonneg ‖U.starProjection r‖)
        linarith
      have h2 : 0 ≤ α * β / ((1 - t) * β + t * α) := by positivity
      have := mul_nonneg h2 h1
      linarith
  have hcont : Continuous fun t : ℝ => k + t • g := by fun_prop
  refine closure_mono hreg ?_
  refine image_closure_subset_closure_image hcont ⟨τ, ?_, rfl⟩
  rw [closure_Ioo zero_ne_one]
  exact hτ

end Projections

end ChebyshevRegularization
