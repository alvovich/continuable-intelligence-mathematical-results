import HarmonicCubicFour.Scale4
import HarmonicCubicFour.Certificate

set_option autoImplicit false

/-!
# The smallest Chebyshev ratio in dimensions three and four
-/

namespace HarmonicCubicFour

open MvPolynomial

/-- The mean square is positive. -/
theorem meanSq_pos {p : MvPolynomial (Fin 4) ℝ} (hp : IsHarmonicCubic p) (hsup : supNorm p = 1) :
    0 < meanSq p := by
  obtain ⟨E, e, hE, he, -, e0, e1, e2, e3, e5, e6, e8, -⟩ := exists_pole hp hsup
  have hmE : meanSq p = meanSq (quart e) := by
    have h := meanSq_of_val4 (c := 1) hp.1 he.1 E.symm fun x => by
      rw [one_mul, ← hE, LinearIsometryEquiv.apply_symm_apply]
    rw [h]
    ring
  obtain ⟨l0, l1, l2, l3⟩ := relations he.2
  rw [hmE, meanSq_quart he.1]
  have h1 : msq e = 6 + 2 * (e 4 ^ 2 + e 7 ^ 2 + e 9 ^ 2) + (6 * e 10 ^ 2 + 2 * e 13 ^ 2 +
      2 * e 15 ^ 2) + (6 * e 16 ^ 2 + 2 * e 11 ^ 2 + 2 * e 18 ^ 2) + (6 * e 19 ^ 2 +
        2 * e 12 ^ 2 + 2 * e 17 ^ 2) + e 14 ^ 2 := by
    have k0 : e 4 + e 7 + e 9 = -3 := by rw [e0] at l0; linarith
    have k1 : e 13 + e 15 = -(3 * e 10) := by rw [e1] at l1; linarith
    have k2 : e 11 + e 18 = -(3 * e 16) := by rw [e2] at l2; linarith
    have k3 : e 12 + e 17 = -(3 * e 19) := by rw [e3] at l3; linarith
    simp only [msq, e0, e1, e2, e3, e5, e6, e8]
    linear_combination (e 4 + e 7 + e 9 + 3) * k0 + (e 13 + e 15 + 3 * e 10) * k1 +
      (e 11 + e 18 + 3 * e 16) * k2 + (e 12 + e 17 + 3 * e 19) * k3
  rw [h1]
  positivity

/-- The Lawson cubic in dimension four. -/
theorem four : IsSmallestRatio 4 (32 / 9) lawson := by
  obtain ⟨hl, hl0, hlr⟩ := lawson_facts
  have bound : ∀ p : MvPolynomial (Fin 4) ℝ, p ≠ 0 → IsHarmonicCubic p → 32 / 9 ≤ ratio p ∧
      (ratio p = 32 / 9 → ∃ c : ℝ, c ≠ 0 ∧ ∃ A : Space 4 ≃ₗᵢ[ℝ] Space 4,
        ∀ x, val p x = c * val lawson (A x)) := by
    intro p hp0 hp
    obtain ⟨m, q, hm, hq, hsup, hval, hr⟩ := exists_unit hp0 hp
    have hpos := meanSq_pos hq hsup
    rw [hr]
    rcases exists_model hq hsup with hlt | ⟨A, w, c, hw0, hw1, hM, hA, hV⟩
    · refine ⟨?_, fun h => ?_⟩
      · rw [le_div_iff₀ hpos]
        linarith
      · rw [div_eq_iff hpos.ne'] at h
        linarith
    · obtain ⟨hle, heq⟩ := certificate hM hw0 hw1
      refine ⟨?_, fun h => ?_⟩
      · rw [le_div_iff₀ hpos]
        linarith
      · rw [div_eq_iff hpos.ne'] at h
        obtain ⟨hw, hc⟩ := heq (by linarith)
        have hk : ∀ k, k ∈ freq → c k = 0 := hc
        rw [hw] at hA
        have hs : so ≠ 0 := by
          rw [so]
          positivity
        refine ⟨m * (3 / 2 * so), by positivity, A.symm, fun x => ?_⟩
        have h1 := hA (A.symm x)
        rw [A.apply_symm_apply, cub_lawson (hk 2 (by simp [freq])) (hk 3 (by simp [freq]))
          (hk 4 (by simp [freq])) (hk 5 (by simp [freq])) (hk 6 (by simp [freq]))] at h1
        rw [hval, h1]
        ring
  refine ⟨⟨⟨lawson, hl0, hl, hlr⟩, ?_⟩, fun p hp0 hp => ⟨(bound p hp0 hp).2, ?_⟩⟩
  · rintro R ⟨p, hp0, hp, rfl⟩
    exact (bound p hp0 hp).1
  · rintro ⟨c, hc, A, h⟩
    rw [ratio_of_val4 hp.1 hl.1 hc A h, hlr]

/-- The smallest Chebyshev ratios in dimensions three and four. -/
theorem main : Statement := ⟨three, four⟩

end HarmonicCubicFour
