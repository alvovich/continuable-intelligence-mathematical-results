import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Moore–Penrose inverse through the kernel complement. -/

noncomputable section
open Submodule
namespace QuantumOutputControl.Pseudoinverse
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Restrict T from the kernel complement onto its range. -/
def kernelComplementRestriction (T : E →ₗ[𝕜] F) : T.kerᗮ →ₗ[𝕜] T.range :=
  T.rangeRestrict.domRestrict T.kerᗮ

/-- map starProjection ker orthogonal, used in the pseudoinverse and Schur identities. -/
lemma map_starProjection_ker_orthogonal (T : E →ₗ[𝕜] F) (x : E) :
    T (T.kerᗮ.starProjection x) = T x := by
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  have h : T (T.ker.starProjection x) = 0 :=
    T.ker.starProjection_apply_mem x
  rw [h, sub_zero]

/-- restricted bijective, used in the pseudoinverse and Schur identities. -/
lemma restricted_bijective (T : E →ₗ[𝕜] F) :
    Function.Bijective (kernelComplementRestriction T) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hker : (x : E) - y ∈ T.ker := by
      change T ((x : E) - y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hboth : (x : E) - y ∈ T.ker ⊓ T.kerᗮ :=
      ⟨hker, T.kerᗮ.sub_mem x.property y.property⟩
    simpa only [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] using hboth
  · rintro ⟨y, x, rfl⟩
    refine ⟨T.kerᗮ.orthogonalProjectionOnto x, ?_⟩
    apply Subtype.ext
    exact map_starProjection_ker_orthogonal T x

/-- The restriction of T is an isomorphism onto its range. -/
def kernelComplementEquiv (T : E →ₗ[𝕜] F) : T.kerᗮ ≃ₗ[𝕜] T.range :=
  LinearEquiv.ofBijective (kernelComplementRestriction T) (restricted_bijective T)

/-- Moore–Penrose inverse: project to the range and invert on the kernel complement. -/
def pinv (T : E →ₗ[𝕜] F) : F →ₗ[𝕜] E :=
  T.kerᗮ.subtype.comp
    ((kernelComplementEquiv T).symm.toLinearMap.comp T.range.orthogonalProjectionOnto.toLinearMap)

/-- map pinv, used in the pseudoinverse and Schur identities. -/
lemma map_pinv (T : E →ₗ[𝕜] F) (y : F) :
    T (pinv T y) = T.range.starProjection y := by
  exact congrArg Subtype.val ((kernelComplementEquiv T).apply_symm_apply
    (T.range.orthogonalProjectionOnto y))

/-- pinv mem ker orthogonal, used in the pseudoinverse and Schur identities. -/
lemma pinv_mem_ker_orthogonal (T : E →ₗ[𝕜] F) (y : F) :
    pinv T y ∈ T.kerᗮ :=
  ((kernelComplementEquiv T).symm (T.range.orthogonalProjectionOnto y)).property

open LinearMap
variable [FiniteDimensional 𝕜 F]

private theorem starProjection_congr {K K' : Submodule 𝕜 F} (h : K = K') :
    (K.starProjection : F →ₗ[𝕜] F) = K'.starProjection := by
  subst h
  rfl

/-- The adjoint Gram expression of the pseudoinverse: `T† = T* (T T*)†`. -/
theorem pinv_eq_adjoint_comp_pinv_gram (T : E →ₗ[𝕜] F) :
    pinv T = T.adjoint ∘ₗ pinv (T ∘ₗ T.adjoint) := by
  ext y
  set z := T.adjoint (pinv (T ∘ₗ T.adjoint) y)
  have hz : z ∈ (ker T)ᗮ := by
    rw [T.orthogonal_ker]
    exact mem_range_self _ _
  have hTz : T z = T (pinv T y) := by
    change (T ∘ₗ T.adjoint) (pinv (T ∘ₗ T.adjoint) y) = T (pinv T y)
    rw [map_pinv, map_pinv]
    exact LinearMap.congr_fun (starProjection_congr (range_self_comp_adjoint T)) y
  have hd : pinv T y - z ∈ ker T ⊓ (ker T)ᗮ :=
    Submodule.mem_inf.mpr ⟨by rw [mem_ker, map_sub, hTz, sub_self],
      (ker T)ᗮ.sub_mem (pinv_mem_ker_orthogonal T y) hz⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hd
  exact hd

/-- The equation `T x = y` is solvable
iff `y ∈ Ran T`. Then `T†y` solves it, lies in `(ker T)⊥`, has `‖T†y‖² = ⟪y, (T T*)† y⟫`, and
every solution satisfies `‖x‖² = ‖T†y‖² + ‖x − T†y‖²`. -/
theorem pinv_preimage (T : E →ₗ[𝕜] F) (y : F) :
    ((∃ x, T x = y) ↔ y ∈ range T) ∧
    (y ∈ range T →
      T (pinv T y) = y ∧ pinv T y ∈ (ker T)ᗮ ∧
      ‖pinv T y‖ ^ 2 = RCLike.re (inner 𝕜 y (pinv (T ∘ₗ T.adjoint) y)) ∧
      ∀ x, T x = y → ‖x‖ ^ 2 = ‖pinv T y‖ ^ 2 + ‖x - pinv T y‖ ^ 2) := by
  refine ⟨⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩, fun hy => ?_⟩
  have hsol : T (pinv T y) = y := by
    rw [map_pinv, Submodule.starProjection_eq_self_iff.mpr hy]
  refine ⟨hsol, pinv_mem_ker_orthogonal T y, ?_, ?_⟩
  · have hyg : y ∈ range (T ∘ₗ T.adjoint) := by rwa [range_self_comp_adjoint]
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), pinv_eq_adjoint_comp_pinv_gram T, comp_apply,
      adjoint_inner_left]
    change RCLike.re (inner 𝕜 (pinv (T ∘ₗ T.adjoint) y)
      ((T ∘ₗ T.adjoint) (pinv (T ∘ₗ T.adjoint) y))) = _
    rw [map_pinv, Submodule.starProjection_eq_self_iff.mpr hyg, inner_re_symm]
  · intro x hx
    have hk : x - pinv T y ∈ ker T := by rw [mem_ker, map_sub, hx, hsol, sub_self]
    have ho : inner 𝕜 (pinv T y) (x - pinv T y) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (pinv_mem_ker_orthogonal T y) _ hk
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (pinv T y) (x - pinv T y) ho
    rw [add_sub_cancel] at h
    rw [sq, sq, sq, h]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Any real coercivity level gives the corresponding lower singular bound.
The operator itself need not be self-adjoint. -/
theorem lower_norm (A : E →ₗ[𝕜] E) {a : ℝ}
    (hA : ∀ x, a * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (A x))) (x : E) :
    a * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have hi := (RCLike.re_le_norm (inner 𝕜 x (A x))).trans (norm_inner_le_norm x (A x))
  have hc := hA x
  nlinarith

end QuantumOutputControl.Pseudoinverse
