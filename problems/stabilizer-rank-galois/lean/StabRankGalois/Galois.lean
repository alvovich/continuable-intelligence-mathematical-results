import StabRankGalois.Good

set_option autoImplicit false

/-!
# Separation of the even and the odd part

If `E + ζ O` is a combination of vectors with entries in `ℚ(i)`, and `ζ` is a primitive eighth root
of unity, then `E` and `O` are combinations of the same vectors with coefficients in `ℚ(i)`.
-/

namespace StabRankGalois

open Matrix Complex

/-- The field `ℚ(i)` inside `ℂ`. -/
def Qi : Subfield ℂ where
  carrier := {z | ∃ p q : ℚ, z = p + q * I}
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    refine ⟨p * p' - q * q', p * q' + q * p', ?_⟩
    push_cast
    linear_combination (q * q' : ℂ) * I_sq
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨p + p', q + q', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨p, q, rfl⟩
    exact ⟨-p, -q, by push_cast; ring⟩
  inv_mem' := by
    rintro _ ⟨p, q, rfl⟩
    by_cases h : p * p + q * q = 0
    · have hp : p = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
      have hq : q = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
      exact ⟨0, 0, by simp [hp, hq]⟩
    · refine ⟨p / (p * p + q * q), -q / (p * p + q * q), ?_⟩
      apply inv_eq_of_mul_eq_one_right
      have h' : (p * p + q * q : ℂ) ≠ 0 := by exact_mod_cast h
      rw [← div_self h']
      push_cast
      linear_combination (-(q * q) / (p * p + q * q) : ℂ) * I_sq

lemma mem_Qi {z : ℂ} : z ∈ Qi ↔ ∃ p q : ℚ, z = p + q * I := Iff.rfl

lemma I_mem : I ∈ Qi := ⟨0, 1, by simp⟩

/-- The primitive eighth root of unity `e^{iπ/4}`. -/
noncomputable def ζ : ℂ := Complex.exp (Real.pi * Complex.I / 4)

lemma ζ_sq : ζ ^ 2 = I := by
  rw [ζ, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi / 2 * I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

lemma ζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _

lemma ζ_notMem : ζ ∉ Qi := by
  rintro ⟨p, q, h⟩
  have h2 := ζ_sq
  rw [h] at h2
  have h3 : ((p * p - q * q : ℚ) : ℂ) + ((2 * p * q : ℚ) : ℂ) * I = 0 + 1 * I := by
    push_cast
    linear_combination h2 - (q * q : ℂ) * I_sq
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp only [add_re, mul_re, ratCast_re, ratCast_im, I_re, I_im, zero_re, one_re, one_im, add_im,
    mul_im, zero_im] at hre him
  have e1 : p * p - q * q = 0 := by
    have : ((p * p - q * q : ℚ) : ℝ) = 0 := by linarith
    exact_mod_cast this
  have e2 : 2 * p * q = 1 := by
    have : ((2 * p * q : ℚ) : ℝ) = 1 := by linarith
    exact_mod_cast this
  have hs : IsSquare (2 : ℚ) := by
    refine ⟨2 * p, ?_⟩
    have : (p - q) * (p + q) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · have hq : q = p := by linarith
      rw [hq] at e2
      linarith
    · have hq : q = -p := by linarith
      rw [hq] at e2
      nlinarith [mul_self_nonneg p]
  have h4 : IsSquare ((2 : ℕ) : ℚ) := by exact_mod_cast hs
  rw [Rat.isSquare_natCast_iff] at h4
  exact Nat.prime_two.not_isSquare h4

/-- `i` is not plus or minus the square of an element of `ℚ(i)`. -/
lemma sq_ne_I {z : ℂ} (hz : z ∈ Qi) : z ^ 2 ≠ I ∧ z ^ 2 ≠ -I := by
  constructor
  · intro h
    rw [← ζ_sq] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ζ_notMem (h ▸ hz)
    · exact ζ_notMem (by rw [← neg_neg ζ, ← h]; exact neg_mem hz)
  · intro h
    have h' : (I * z) ^ 2 = ζ ^ 2 := by rw [ζ_sq, mul_pow, h, I_sq]; ring
    have hz' : I * z ∈ Qi := mul_mem I_mem hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
    · exact ζ_notMem (h ▸ hz')
    · exact ζ_notMem (by rw [← neg_neg ζ, ← h]; exact neg_mem hz')

/-- For `a, b` in `ℂ` with `b` not in the `ℚ(i)`-line of `a`, there is a `ℚ(i)`-linear map
`ℂ → ℚ(i)` with `a ↦ 0` and `b ↦ 1`. -/
lemma exists_functional {a b : ℂ} (h : b ∉ Submodule.span Qi {a}) :
    ∃ L : ℂ →ₗ[Qi] Qi, L a = 0 ∧ L b = 1 := by
  obtain ⟨f, hb, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have ha : f a = 0 := by
    have : f a ∈ (Submodule.span Qi {a}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    rw [hf] at this
    exact this
  refine ⟨(f b)⁻¹ • f, ?_, ?_⟩
  · simp [ha]
  · simp [hb]

/-- **Descent.** If `E x + ζ O x` is a combination of `ℚ(i)`-valued functions, then `E` and `O` are
combinations of them with coefficients in `ℚ(i)`. -/
theorem descent {ι : Type*} {r : ℕ} {E O : ι → ℂ} (hE : ∀ x, E x ∈ Qi) (hO : ∀ x, O x ∈ Qi)
    {g : Fin r → ι → ℂ} (hg : ∀ j x, g j x ∈ Qi) {c : Fin r → ℂ}
    (h : ∀ x, E x + ζ * O x = ∑ j, c j * g j x) :
    (∃ α : Fin r → ℂ, (∀ j, α j ∈ Qi) ∧ ∀ x, E x = ∑ j, α j * g j x) ∧
    ∃ β : Fin r → ℂ, (∀ j, β j ∈ Qi) ∧ ∀ x, O x = ∑ j, β j * g j x := by
  have key : ∀ L : ℂ →ₗ[Qi] Qi, ∀ x,
      (L 1 : ℂ) * E x + (L ζ : ℂ) * O x = ∑ j, (L (c j) : ℂ) * g j x := by
    intro L x
    have hmul : ∀ (z : ℂ) (w : Qi), L (z * w) = w * L z := by
      intro z w
      rw [mul_comm, show (w : ℂ) * z = w • z from rfl, map_smul, smul_eq_mul]
    have h1 := congrArg L (h x)
    rw [map_add, map_sum] at h1
    have h2 : L (E x) = (⟨E x, hE x⟩ : Qi) * L 1 := by
      rw [← hmul, one_mul]
    have h3 : L (ζ * O x) = (⟨O x, hO x⟩ : Qi) * L ζ := hmul ζ ⟨O x, hO x⟩
    have h4 : ∀ j, L (c j * g j x) = (⟨g j x, hg j x⟩ : Qi) * L (c j) :=
      fun j => hmul (c j) ⟨g j x, hg j x⟩
    simp only [h2, h3, h4] at h1
    have h5 := congrArg (Subtype.val : Qi → ℂ) h1
    push_cast at h5
    rw [mul_comm (L 1 : ℂ), mul_comm (L ζ : ℂ), h5]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have n1 : ζ ∉ Submodule.span Qi {(1 : ℂ)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨w, hw⟩
    apply ζ_notMem
    rw [← hw, show w • (1 : ℂ) = (w : ℂ) * 1 from rfl, mul_one]
    exact w.2
  have n2 : (1 : ℂ) ∉ Submodule.span Qi {ζ} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨w, hw⟩
    apply ζ_notMem
    have hw' : (w : ℂ) * ζ = 1 := hw
    rw [eq_inv_of_mul_eq_one_right hw']
    exact inv_mem w.2
  obtain ⟨L, hL1, hL2⟩ := exists_functional n1
  obtain ⟨M, hM1, hM2⟩ := exists_functional n2
  refine ⟨⟨fun j => M (c j), fun j => (M (c j)).2, fun x => ?_⟩,
    ⟨fun j => L (c j), fun j => (L (c j)).2, fun x => ?_⟩⟩
  · have := key M x
    rw [hM1, hM2] at this
    simpa using this
  · have := key L x
    rw [hL1, hL2] at this
    simpa using this

/-- A nonzero vector with the properties `Good` is a multiple of a `ℚ(i)`-valued one. -/
lemma Good.normalize {m : ℕ} {f : Bits m → ℂ} (hf : Good f) :
    ∃ (c : ℂ) (g : Bits m → ℂ), Good g ∧ (∀ x, g x ∈ Qi) ∧ f = c • g := by
  by_cases h0 : f = 0
  · exact ⟨0, 0, good_zero, fun _ => zero_mem _, by simp [h0]⟩
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := Function.ne_iff.mp h0
  refine ⟨f z, (f z)⁻¹ • f, hf.smul _, fun x => ?_, ?_⟩
  · by_cases hx : f x = 0
    · simp [hx, zero_mem]
    obtain ⟨U, h1, h2⟩ := hf
    obtain ⟨μ, v, hμ, h⟩ := h2 _ (h1 z x hz hx)
    have e : f x = μ * sgn (v ⬝ᵥ z) * f z := by
      rw [← h z, ← add_assoc, add_self_bits, zero_add]
    have e2 : ((f z)⁻¹ • f) x = μ * sgn (v ⬝ᵥ z) := by
      rw [Pi.smul_apply, smul_eq_mul, e]
      field_simp
    rw [e2]
    refine mul_mem ?_ ?_
    · have h3 : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by linear_combination hμ
      rcases mul_eq_zero.mp h3 with h | h
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sub_eq_zero.mp h).trans (one_pow 2).symm) with h | h
        · rw [h]; exact one_mem _
        · rw [h]; exact neg_mem (one_mem _)
      · have h4 : μ ^ 2 = I ^ 2 := by rw [I_sq]; linear_combination h
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h | h
        · rw [h]; exact I_mem
        · rw [h]; exact neg_mem I_mem
    · rcases sgn_eq (v ⬝ᵥ z) with h | h <;> rw [h]
      · exact one_mem _
      · exact neg_mem (one_mem _)
  · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

end StabRankGalois
