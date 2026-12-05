import CopositiveHierarchy.Main

/-!
# The entry level along a one-parameter family

Every positive entry level is attained by a scaling `diag (a, 1, 1, 1, 1)`.
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial Matrix

/-- The cones are invariant under multiplication by positive numbers. -/
theorem smul_mem_iff {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    c • M ∈ parrilo n r ↔ M ∈ parrilo n r := by
  have key : ∀ {b : ℝ} (_ : 0 < b) (N : Matrix (Fin n) (Fin n) ℝ), N ∈ parrilo n r →
      b • N ∈ parrilo n r := by
    rintro b hb N ⟨hs, hN⟩
    refine ⟨hs.smul b, ?_⟩
    have h : sqNorm n ^ r * biquadratic (b • N) = C b * (sqNorm n ^ r * biquadratic N) := by
      simp only [biquadratic, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    exact (isSumSq_C hb.le).mul hN
  refine ⟨fun h => ?_, key hc M⟩
  have := key (inv_pos.2 hc) _ h
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

/-- Every positive integer is the entry level of `D H D` for some `D = diag (a, 1, 1, 1, 1)`,
`a > 0`. -/
theorem orbit_one_parameter (s : ℕ) (hs : 1 ≤ s) : ∃ a : ℝ, 0 < a ∧
    IsLeast {r : ℕ | diagonal ![a, 1, 1, 1, 1] * horn * diagonal ![a, 1, 1, 1, 1] ∈ parrilo 5 r}
      s := by
  rcases Nat.eq_or_lt_of_le hs with rfl | h2
  · refine ⟨1, one_pos, ?_⟩
    have h1 : (![1, 1, 1, 1, 1] : Fin 5 → ℝ) = fun _ => 1 := by
      funext i; fin_cases i <;> rfl
    rw [h1, diagonal_one, Matrix.one_mul, Matrix.mul_one]
    refine ⟨horn_mem, fun q hq => ?_⟩
    by_contra hlt
    obtain rfl : q = 0 := by omega
    refine not_isSumSq_horn ?_
    have := hq.2
    rwa [pow_zero, _root_.one_mul] at this
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, ht, hin, hout⟩ := exists_ray (r := r) (by omega)
    have hw : ∀ i, 0 < rayWeight t i := by
      intro i; fin_cases i <;> simp [rayWeight, ht]
    have hD : diagonal ![t, 1, 1, 1, 1] * horn * diagonal ![t, 1, 1, 1, 1] =
        (t * t) • (diagonal (fun i => (rayWeight t i)⁻¹) * horn *
          diagonal (fun i => (rayWeight t i)⁻¹)) := by
      have hd : ∀ i, (![t, 1, 1, 1, 1] : Fin 5 → ℝ) i = t * (rayWeight t i)⁻¹ := by
        intro i; fin_cases i <;> simp [rayWeight, ht.ne']
      ext i j
      simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, hd]
      ring
    refine ⟨t, ht, ?_⟩
    rw [hD]
    refine ⟨(smul_mem_iff (mul_pos ht ht) _ _).2 ((scaled_mem_iff hw _).2 hin), fun q hq => ?_⟩
    by_contra hlt
    have hq' := (scaled_mem_iff hw _).1
      (parrilo_mono 5 (by omega : q ≤ r) ((smul_mem_iff (mul_pos ht ht) _ _).1 hq))
    exact hout hq'

end CopositiveHierarchy
