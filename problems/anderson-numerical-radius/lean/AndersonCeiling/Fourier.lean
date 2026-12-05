import AndersonCeiling.Statement

/-!
# The numerical radius and finitely supported sequences

If `|⟨z, T z⟩| ≤ w ‖z‖²` for all `z` in a complex inner product space, then
`|∑ ⟨x_{t+1}, T x_t⟩| ≤ w ∑ ‖x_t‖²` for every finitely supported sequence. The proof is the discrete
Fourier transform modulo a number larger than the length of the sequence.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset
open scoped InnerProductSpace ComplexConjugate

section Characters

variable {N : ℕ} {ω : ℂ}

theorem conj_pow_of_root (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (e : ℕ) (he : e ≤ N) :
    conj (ω ^ e) = ω ^ (N - e) := by
  have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hN.ne'
  have h1 : ω ^ e * conj (ω ^ e) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm]
    simp
  have h2 : ω ^ e * ω ^ (N - e) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' he, hω.pow_eq_one]
  have h0 : ω ^ e ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

theorem sum_pow_mul (hω : IsPrimitiveRoot ω N) (e : ℕ) :
    ∑ s ∈ range N, (ω ^ e) ^ s = if N ∣ e then (N : ℂ) else 0 := by
  split_ifs with h
  · have : ω ^ e = 1 := (hω.pow_eq_one_iff_dvd e).2 h
    simp [this]
  · have hne : ω ^ e ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd e).1 h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one]
    simp

theorem sum_character (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (a b d : ℕ) (ha : a ≤ N) :
    ∑ s ∈ range N, (ω ^ d) ^ s * (conj ((ω ^ a) ^ s) * (ω ^ b) ^ s) =
      if N ∣ (N - a + b + d) then (N : ℂ) else 0 := by
  rw [← sum_pow_mul hω]
  refine sum_congr rfl fun s _ => ?_
  rw [map_pow, conj_pow_of_root hω hN a ha, ← mul_pow, ← mul_pow, ← pow_add, ← pow_add]
  congr 2
  omega

end Characters

section Form

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The discrete Fourier transform turns a sesquilinear form of the transforms into a sum over one
diagonal. -/
theorem sum_transform {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (T : H →L[ℂ] H)
    (L d : ℕ) (hL : L ≤ N) (x : ℕ → H) :
    ∑ s ∈ range N, (ω ^ d) ^ s *
        ⟪∑ a ∈ range L, (ω ^ a) ^ s • x a, T (∑ b ∈ range L, (ω ^ b) ^ s • x b)⟫_ℂ =
      N * ∑ a ∈ range L, ∑ b ∈ range L,
        (if N ∣ (N - a + b + d) then ⟪x a, T (x b)⟫_ℂ else 0) := by
  have h1 : ∀ s, (ω ^ d) ^ s *
      ⟪∑ a ∈ range L, (ω ^ a) ^ s • x a, T (∑ b ∈ range L, (ω ^ b) ^ s • x b)⟫_ℂ =
      ∑ a ∈ range L, ∑ b ∈ range L,
        ((ω ^ d) ^ s * (conj ((ω ^ a) ^ s) * (ω ^ b) ^ s)) * ⟪x a, T (x b)⟫_ℂ := by
    intro s
    rw [map_sum, sum_inner, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right]
    ring
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul, sum_character hω hN a b d ((mem_range.1 ha).le.trans hL)]
  split_ifs <;> simp

/-- The bound for finitely supported sequences. -/
theorem norm_sum_inner_succ_le (T : H →L[ℂ] H) {w : ℝ}
    (hT : ∀ z, ‖⟪z, T z⟫_ℂ‖ ≤ w * ‖z‖ ^ 2) (L : ℕ) (x : ℕ → H) (hx : ∀ t, L ≤ t → x t = 0) :
    ‖∑ t ∈ range L, ⟪x (t + 1), T (x t)⟫_ℂ‖ ≤ w * ∑ t ∈ range L, ‖x t‖ ^ 2 := by
  set N := L + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos L
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hωdef
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
  set ζ : ℕ → H := fun s => ∑ a ∈ range L, (ω ^ a) ^ s • x a with hζ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- the diagonal `a = b + 1`
  have h1 : ∑ s ∈ range N, (ω ^ 1) ^ s * ⟪ζ s, T (ζ s)⟫_ℂ =
      N * ∑ t ∈ range L, ⟪x (t + 1), T (x t)⟫_ℂ := by
    rw [sum_transform hω hN T L 1 (Nat.le_succ L) x, sum_comm]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_range.1 hb
    by_cases hlast : b + 1 < L
    · rw [sum_eq_single (b + 1)]
      · rw [if_pos]
        have : N - (b + 1) + b + 1 = N := by omega
        rw [this]
      · intro a ha hne
        have ha' := mem_range.1 ha
        rw [if_neg]
        rintro ⟨c, hc⟩
        have h2 : N - a + b + 1 < N * 2 := by omega
        have h3 : 0 < N - a + b + 1 := by omega
        have hc1 : c = 1 := by
          rcases Nat.lt_or_ge c 1 with h | h
          · interval_cases c; omega
          · rcases Nat.lt_or_ge c 2 with h' | h'
            · omega
            · have : N * 2 ≤ N * c := Nat.mul_le_mul_left N h'
              omega
        subst hc1
        omega
      · intro h
        exact absurd (mem_range.2 hlast) h
    · have hz : x (b + 1) = 0 := hx _ (by omega)
      rw [hz, inner_zero_left]
      refine sum_eq_zero fun a ha => ?_
      have ha' := mem_range.1 ha
      rw [if_neg]
      rintro ⟨c, hc⟩
      have hc1 : c = 1 := by
        rcases Nat.lt_or_ge c 1 with h | h
        · interval_cases c; omega
        · rcases Nat.lt_or_ge c 2 with h' | h'
          · omega
          · have : N * 2 ≤ N * c := Nat.mul_le_mul_left N h'
            omega
      subst hc1
      omega
  -- the diagonal `a = b` for the identity operator
  have h2 : ∑ s ∈ range N, ‖ζ s‖ ^ 2 = N * ∑ t ∈ range L, ‖x t‖ ^ 2 := by
    have h3 : ∑ s ∈ range N, (ω ^ 0) ^ s * ⟪ζ s, (ContinuousLinearMap.id ℂ H) (ζ s)⟫_ℂ =
        N * ∑ t ∈ range L, ⟪x t, x t⟫_ℂ := by
      rw [sum_transform hω hN _ L 0 (Nat.le_succ L) x, sum_comm]
      congr 1
      refine sum_congr rfl fun b hb => ?_
      have hb' := mem_range.1 hb
      rw [sum_eq_single b]
      · rw [if_pos]
        · rfl
        · have : N - b + b + 0 = N := by omega
          rw [this]
      · intro a ha hne
        have ha' := mem_range.1 ha
        rw [if_neg]
        rintro ⟨c, hc⟩
        have hc1 : c = 1 := by
          rcases Nat.lt_or_ge c 1 with h | h
          · interval_cases c; omega
          · rcases Nat.lt_or_ge c 2 with h' | h'
            · omega
            · have : N * 2 ≤ N * c := Nat.mul_le_mul_left N h'
              omega
        subst hc1
        omega
      · intro h
        exact absurd hb h
    have h4 : ∀ z : H, ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp only [pow_zero, one_pow, one_mul, ContinuousLinearMap.coe_id', id_eq, h4] at h3
    exact_mod_cast h3
  have h5 : ‖∑ s ∈ range N, (ω ^ 1) ^ s * ⟪ζ s, T (ζ s)⟫_ℂ‖ ≤ w * ∑ s ∈ range N, ‖ζ s‖ ^ 2 := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hN.ne'
    rw [norm_mul, norm_pow, norm_pow, hnorm]
    simpa using hT (ζ s)
  rw [h1, h2, norm_mul, Complex.norm_natCast] at h5
  have h6 : (N : ℝ) * ‖∑ t ∈ range L, ⟪x (t + 1), T (x t)⟫_ℂ‖ ≤
      N * (w * ∑ t ∈ range L, ‖x t‖ ^ 2) := by linarith
  exact le_of_mul_le_mul_left h6 hNpos

end Form

end AndersonCeiling
