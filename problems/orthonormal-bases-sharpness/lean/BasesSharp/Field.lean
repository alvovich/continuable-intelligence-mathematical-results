import BasesSharp.Sums

set_option autoImplicit false

/-!
# The bases of dimension `q ^ 2`
-/

namespace BasesSharp

open scoped InnerProductSpace ComplexConjugate

section Bases

variable {F : Type} [Field F] [Fintype F] {𝕜 : Type} [RCLike 𝕜]

/-- The vectors of the bases. -/
noncomputable def vec (χ : AddChar F 𝕜) (t a : F) (b : F × F) : EuclideanSpace 𝕜 (F × F) :=
  WithLp.toLp 2 fun x => (Fintype.card F : 𝕜)⁻¹ * χ (a * quad t x + dot b x)

theorem inner_vec (χ : AddChar F 𝕜) (t a a' : F) (b b' : F × F) :
    ⟪vec χ t a b, vec χ t a' b'⟫_𝕜 =
      (Fintype.card F : 𝕜)⁻¹ ^ 2 * esum χ t (a' - a) (b' - b) := by
  rw [PiLp.inner_apply, esum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [vec, RCLike.inner_apply, map_mul, conj_char, map_inv₀, map_natCast]
  have : χ ((a' - a) * quad t x + dot (b' - b) x) =
      χ (a' * quad t x + dot b' x) * χ (-(a * quad t x + dot b x)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [this]
  ring

theorem card_ne_zero' : (Fintype.card F : 𝕜) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := F)).ne'

theorem orthonormal_vec {χ : AddChar F 𝕜} (hχ : χ ≠ 1) (t a : F) :
    Orthonormal 𝕜 (vec χ t a) := by
  classical
  rw [orthonormal_iff_ite]
  intro b b'
  rw [inner_vec, sub_self, esum_zero hχ]
  have hc := card_ne_zero' (F := F) (𝕜 := 𝕜)
  by_cases h : b = b'
  · subst h
    simp only [sub_self, if_true]
    field_simp
  · rw [if_neg h, if_neg (sub_ne_zero.2 (Ne.symm h)), mul_zero]

theorem exists_basis {χ : AddChar F 𝕜} (hχ : χ ≠ 1) (t a : F) :
    ∃ B : OrthonormalBasis (F × F) 𝕜 (EuclideanSpace 𝕜 (F × F)), ∀ b, B b = vec χ t a b := by
  have hv : Orthonormal 𝕜 ((Set.univ : Set (F × F)).domRestrict (vec χ t a)) :=
    (orthonormal_vec hχ t a).comp (fun i : (Set.univ : Set (F × F)) => (i : F × F))
      Subtype.val_injective
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, fun b => hB b (Set.mem_univ b)⟩

theorem norm_inner_vec {χ : AddChar F 𝕜} (hχ : χ ≠ 1) {t : F} (ht : ∀ x : F, x ^ 2 + x + t ≠ 0)
    {a a' : F} (h : a ≠ a') (b b' : F × F) :
    ‖⟪vec χ t a b, vec χ t a' b'⟫_𝕜‖ = 1 / Fintype.card F := by
  rw [inner_vec, norm_mul, norm_esum hχ ht (sub_ne_zero.2 (Ne.symm h)), norm_pow, norm_inv,
    RCLike.norm_natCast]
  have : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  field_simp

theorem norm_inner_single [DecidableEq F] (χ : AddChar F 𝕜) (t a : F) (b x : F × F) :
    ‖⟪vec χ t a b, EuclideanSpace.single x (1 : 𝕜)⟫_𝕜‖ = 1 / Fintype.card F := by
  rw [EuclideanSpace.inner_single_right]
  simp [vec]

/-- The linear dependence of `q + 1` columns. -/
theorem sum_vec [DecidableEq F] {χ : AddChar F 𝕜} (hχ : χ ≠ 1) {t : F}
    (ht : ∀ x : F, x ^ 2 + x + t ≠ 0) :
    ∑ a, vec χ t a 0 = EuclideanSpace.single (0 : F × F) (1 : 𝕜) := by
  have hc := card_ne_zero' (F := F) (𝕜 := 𝕜)
  ext x
  have h1 : (∑ a, vec χ t a 0 : EuclideanSpace 𝕜 (F × F)) x =
      ∑ a, (Fintype.card F : 𝕜)⁻¹ * χ (a * quad t x) := by
    simp [vec, dot]
  have h2 : ∑ a, χ (a * quad t x) = if quad t x = 0 then (Fintype.card F : 𝕜) else 0 := by
    rw [← sum_mul_char hχ]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  rw [h1, ← Finset.mul_sum, h2, PiLp.single_apply]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos (by simp [quad]), if_pos rfl, inv_mul_cancel₀ hc]
  · rw [if_neg fun h => hx (quad_eq_zero ht h), if_neg hx, mul_zero]

end Bases

/-- A field of two-power order has a nontrivial real additive character. -/
theorem exists_real_char (F : Type) [Field F] [CharP F 2] : ∃ χ : AddChar F ℝ, χ ≠ 1 := by
  let _ := ZMod.algebra F 2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) F, f 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).1 hcon)
  have hz : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  refine ⟨(AddChar.zmodChar 2 hz).compAddMonoidHom f.toAddMonoidHom, fun h => ?_⟩
  have h1 := DFunLike.congr_fun h (1 : F)
  have h2 : f 1 = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hf
  have h3 : AddChar.zmodChar 2 hz (f 1) = -1 := by
    rw [h2, AddChar.zmodChar_apply, ZMod.val_one]
    norm_num
  have h4 : AddChar.zmodChar 2 hz (f 1) = 1 := h1
  rw [h3] at h4
  norm_num at h4

end BasesSharp
