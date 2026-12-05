import BasesSharp.Statement

set_option autoImplicit false

/-!
# Quadratic exponential sums for an anisotropic form in two variables
-/

namespace BasesSharp

open Finset
open scoped ComplexConjugate

section Form

variable {F : Type*} [Field F]

/-- Over a finite field some polynomial `x² + x + t` has no root. -/
theorem exists_no_root [Finite F] : ∃ t : F, ∀ x : F, x ^ 2 + x + t ≠ 0 := by
  have hni : ¬ Function.Injective fun x : F => x ^ 2 + x := fun h => by
    have h1 : (0 : F) = -1 := h (by ring)
    exact one_ne_zero (neg_eq_zero.1 h1.symm)
  have hns : ¬ Function.Surjective fun x : F => x ^ 2 + x := fun h =>
    hni (Finite.injective_iff_surjective.2 h)
  rw [Function.Surjective] at hns
  push Not at hns
  obtain ⟨y, hy⟩ := hns
  exact ⟨-y, fun x h => hy x (by linear_combination h)⟩

/-- The quadratic form. -/
def quad (t : F) (x : F × F) : F := x.1 ^ 2 + x.1 * x.2 + t * x.2 ^ 2

/-- The standard bilinear form. -/
def dot (b x : F × F) : F := b.1 * x.1 + b.2 * x.2

theorem quad_eq_zero {t : F} (ht : ∀ x : F, x ^ 2 + x + t ≠ 0) {x : F × F} (h : quad t x = 0) :
    x = 0 := by
  by_cases h2 : x.2 = 0
  · have h1 : x.1 ^ 2 = 0 := by simpa [quad, h2] using h
    exact Prod.ext (by simpa using h1) h2
  · exfalso
    refine ht (x.1 / x.2) ?_
    have : (x.1 / x.2) ^ 2 + x.1 / x.2 + t = quad t x / x.2 ^ 2 := by
      rw [quad]
      field_simp
    rw [this, h, zero_div]

/-- The linear functional of the polar form at `h`. -/
def polar (t : F) (h : F × F) : F × F := (2 * h.1 + h.2, h.1 + 2 * t * h.2)

theorem quad_add (t : F) (x h : F × F) :
    quad t (x + h) = quad t x + quad t h + dot (polar t h) x := by
  simp only [quad, dot, polar, Prod.fst_add, Prod.snd_add]
  ring

theorem polar_eq_zero {t : F} (ht : ∀ x : F, x ^ 2 + x + t ≠ 0) {h : F × F}
    (h0 : polar t h = 0) : h = 0 := by
  have e1 : 2 * h.1 + h.2 = 0 := congrArg Prod.fst h0
  have e2 : h.1 + 2 * t * h.2 = 0 := congrArg Prod.snd h0
  have e3 : h.1 * (1 - 4 * t) = 0 := by linear_combination e2 - 2 * t * e1
  have hd : 1 - 4 * t ≠ 0 := by
    intro hd
    have h2 : (2 : F) ≠ 0 := by
      intro h2
      have : (1 : F) = 0 := by linear_combination hd + 2 * t * h2
      exact one_ne_zero this
    refine ht (-1 / 2) ?_
    field_simp
    linear_combination -hd
  have e4 : h.1 = 0 := (mul_eq_zero.1 e3).resolve_right hd
  have e5 : h.2 = 0 := by rw [e4] at e1; simpa using e1
  exact Prod.ext e4 e5

end Form

section Char

variable {F : Type*} [Field F] [Finite F] {𝕜 : Type*} [RCLike 𝕜]

theorem norm_char (χ : AddChar F 𝕜) (x : F) : ‖χ x‖ = 1 := by
  have hp : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  have h : χ x ^ ringChar F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul,
      AddChar.map_zero_eq_one]
  have h2 : ‖χ x‖ ^ ringChar F = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h2

theorem conj_char (χ : AddChar F 𝕜) (x : F) : conj (χ x) = χ (-x) := by
  have h1 : χ x * χ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : conj (χ x) * χ x = 1 := by
    rw [RCLike.conj_mul, norm_char]; simp
  have h3 : χ x ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine mul_right_cancel₀ h3 ?_
  rw [h2, mul_comm, h1]

end Char

section Sums

variable {F : Type*} [Field F] [Fintype F] {𝕜 : Type*} [RCLike 𝕜]

/-- The exponential sum. -/
def esum (χ : AddChar F 𝕜) (t s : F) (c : F × F) : 𝕜 := ∑ x : F × F, χ (s * quad t x + dot c x)

theorem sum_mul_char [DecidableEq F] {χ : AddChar F 𝕜} (hχ : χ ≠ 1) (a : F) :
    ∑ x, χ (a * x) = if a = 0 then (Fintype.card F : 𝕜) else 0 := by
  split_ifs with h
  · simp [h]
  · have h1 : χ.mulShift a ≠ 1 := by
      intro h1
      refine hχ (DFunLike.ext _ _ fun x => ?_)
      have := DFunLike.congr_fun h1 (a⁻¹ * x)
      simpa [AddChar.mulShift_apply, mul_inv_cancel_left₀ h] using this
    have := AddChar.sum_eq_zero_of_ne_one h1
    simpa [AddChar.mulShift_apply] using this

theorem esum_zero [DecidableEq F] {χ : AddChar F 𝕜} (hχ : χ ≠ 1) (t : F) (c : F × F) :
    esum χ t 0 c = if c = 0 then (Fintype.card F : 𝕜) ^ 2 else 0 := by
  have h1 : esum χ t 0 c = (∑ x, χ (c.1 * x)) * ∑ y, χ (c.2 * y) := by
    rw [esum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul, dot, zero_mul, zero_add]
  rw [h1, sum_mul_char hχ, sum_mul_char hχ]
  by_cases h : c = 0
  · simp [h, sq]
  · rw [if_neg h]
    by_cases h2 : c.1 = 0
    · have : c.2 ≠ 0 := fun h3 => h (Prod.ext h2 h3)
      simp [this]
    · simp [h2]

/-- The modulus of a nondegenerate quadratic exponential sum. -/
theorem norm_esum {χ : AddChar F 𝕜} (hχ : χ ≠ 1) {t : F} (ht : ∀ x : F, x ^ 2 + x + t ≠ 0)
    {s : F} (hs : s ≠ 0) (c : F × F) : ‖esum χ t s c‖ = Fintype.card F := by
  classical
  have key : conj (esum χ t s c) * esum χ t s c = (Fintype.card F : 𝕜) ^ 2 := by
    have h1 : conj (esum χ t s c) * esum χ t s c =
        ∑ x : F × F, ∑ h : F × F, χ (s * quad t h + dot c h) * χ (0 * quad t x +
          dot (s • polar t h) x) := by
      rw [esum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [conj_char, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Equiv.coe_addLeft,
        quad_add]
      congr 1
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h1, Finset.sum_comm]
    have h2 : ∀ h : F × F, ∑ x : F × F, χ (s * quad t h + dot c h) * χ (0 * quad t x +
        dot (s • polar t h) x) = if h = 0 then (Fintype.card F : 𝕜) ^ 2 else 0 := by
      intro h
      rw [← Finset.mul_sum]
      have h3 := esum_zero hχ t (s • polar t h)
      rw [esum] at h3
      rw [h3]
      by_cases hh : h = 0
      · simp [hh, polar, quad, dot]
      · have : s • polar t h ≠ 0 := by
          intro h4
          rcases smul_eq_zero.1 h4 with h5 | h5
          · exact hs h5
          · exact hh (polar_eq_zero ht h5)
        rw [if_neg this, if_neg hh, mul_zero]
    simp only [h2]
    simp
  have h4 : ‖esum χ t s c‖ ^ 2 = (Fintype.card F : ℝ) ^ 2 := by
    have := RCLike.conj_mul (esum χ t s c)
    rw [key] at this
    exact_mod_cast this.symm
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

end Sums

end BasesSharp
