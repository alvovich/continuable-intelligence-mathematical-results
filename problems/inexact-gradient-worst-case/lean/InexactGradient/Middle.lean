import InexactGradient.Regimes

set_option autoImplicit false

/-!
# Attainment, geometry and end points of the middle regime
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

variable {δ y : ℝ}

/-- The extremal function attains the inverse constant `rho` at the parameter `u`. -/
theorem attains_middle {u : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h1 : 1 < y + δ) (hu : 0 < u)
    (huL : 1 ≤ u * (1 + δ)) (huR : u * (y + δ) < 1) :
    Attains δ (hOf (1 - δ ^ 2) u) (rho (1 - δ ^ 2) u) := by
  obtain ⟨hu1, -, hcu, hcu2⟩ := range_bounds hy0 hy1 hy h1 hu huR.le
  have hc0 : 0 < 1 - δ ^ 2 := by nlinarith
  have hδc : δ ^ 2 = 1 - (1 - δ ^ 2) := by ring
  have hphi : 0 < 1 - (1 + (1 - δ ^ 2)) * u ^ 2 + (1 - δ ^ 2) ^ 2 * u ^ 4 := by
    have e : 1 - (1 + (1 - δ ^ 2)) * u ^ 2 + (1 - δ ^ 2) ^ 2 * u ^ 4 =
        (1 - (u * (y + δ)) ^ 2) * (1 - y ^ 2 * u ^ 2) := by
      rw [← hy]
      linear_combination (u ^ 2) * hy
    rw [e]
    have : y * u < 1 := by nlinarith
    have p1 : (u * (y + δ)) ^ 2 < 1 := pow_lt_one₀ (by positivity) huR two_ne_zero
    have p2 : (y * u) ^ 2 < 1 := pow_lt_one₀ (by positivity) this two_ne_zero
    rw [mul_pow] at p2
    exact mul_pos (by linarith) (by linarith)
  have hnum : 0 ≤ 2 * u - 1 - (1 - δ ^ 2) * u ^ 2 := by
    have e : 2 * u - 1 - (1 - δ ^ 2) * u ^ 2 = (δ * u - 1 + u) * (δ * u + 1 - u) := by ring
    rw [e]
    exact mul_nonneg (by linarith) (by nlinarith)
  generalize hc : 1 - δ ^ 2 = c at *
  set μ := Real.sqrt ((2 * u - 1 - c * u ^ 2) / (1 - (1 + c) * u ^ 2 + c ^ 2 * u ^ 4)) with hμ
  have hμ2 : (1 - (1 + c) * u ^ 2 + c ^ 2 * u ^ 4) * μ ^ 2 = 2 * u - 1 - c * u ^ 2 := by
    rw [hμ, Real.sq_sqrt (div_nonneg hnum hphi.le), mul_div_cancel₀ _ hphi.ne']
  have hs : 0 < 1 - c * u ^ 2 := by linarith
  have hd : 0 < 1 - c * u := by linarith
  have hm : 0 < 2 - u - c * u ^ 2 := by linarith
  have hh : 0 < hOf c u := div_pos (mul_pos hu hm) hs
  have hb : (1 : ℝ) ≤ 1 + c * u * hOf c u := by
    have : 0 ≤ c * u * hOf c u := by positivity
    linarith
  have hs1 : 1 - u ^ 2 * c ≠ 0 := by rw [mul_comm]; exact hs.ne'
  have hd1 : 1 - u * c ≠ 0 := by rw [mul_comm]; exact hd.ne'
  refine ⟨(1 - u - c * u ^ 2) * μ, 1 + c * u * hOf c u, (1 - u) / (1 - c * u ^ 2) * μ, 1, le_rfl,
    by positivity, ?_, ?_⟩
  · have e1 : ((1 - u - c * u ^ 2) * μ - (1 - u) / (1 - c * u ^ 2) * μ) / hOf c u =
        -(c * u * μ) := by
      rw [div_eq_iff hh.ne', hOf]
      field_simp
      ring
    have e2 : (1 + c * u * hOf c u - 1) / hOf c u = c * u := by
      field_simp
      ring
    rw [e1, e2, min_eq_right hb, hδc]
    refine le_of_eq ?_
    linear_combination c * hμ2
  · rw [hub_of_ge hb, rho, hOf]
    have e3 : (1 - (1 + c) * u ^ 2 + c ^ 2 * u ^ 4) * μ ^ 2 - (2 * u - 1 - c * u ^ 2) = 0 := by
      linarith
    rw [← sub_eq_zero]
    have e4 : ((1 - u - c * u ^ 2) * μ) ^ 2 / 2 +
        (1 + c * u * (u * (2 - u - c * u ^ 2) / (1 - c * u ^ 2)) - 1 / 2) -
        (((1 - u) / (1 - c * u ^ 2) * μ) ^ 2 + 1 ^ 2) / 2 -
        c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u)) *
          (((1 - u) / (1 - c * u ^ 2) * μ) ^ 2 + 1 ^ 2) =
        -(c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u) * (1 - c * u ^ 2))) *
          ((1 - (1 + c) * u ^ 2 + c ^ 2 * u ^ 4) * μ ^ 2 - (2 * u - 1 - c * u ^ 2)) := by
      field_simp
      ring
    rw [e4, e3, mul_zero]

/-- The value of `F` at the right end. -/
theorem F_right (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h0 : 0 < y + δ) :
    F (1 - δ ^ 2) (1 / (y + δ)) = -(δ * (1 - 1 / (y + δ))) := by
  rw [F, ← hy]
  field_simp
  linear_combination hy

/-- The value of `F` at the left end. -/
theorem F_left (hδ : 0 < δ) : F (1 - δ ^ 2) (1 / (1 + δ)) = δ ^ 2 / (1 + δ) := by
  have : (1 + δ) ≠ 0 := by positivity
  rw [F]
  field_simp
  ring

theorem hOf_left (hδ : 0 < δ) : hOf (1 - δ ^ 2) (1 / (1 + δ)) = 3 / (2 * (1 + δ)) := by
  have : (1 + δ) ≠ 0 := by positivity
  have h2 : 1 - (1 - δ ^ 2) * (1 / (1 + δ)) ^ 2 = 2 * δ / (1 + δ) := by
    field_simp
    ring
  rw [hOf, h2]
  field_simp
  ring

theorem rho_left (hδ : 0 < δ) :
    rho (1 - δ ^ 2) (1 / (1 + δ)) = 3 / (2 * (1 + δ)) * (1 - δ) := by
  have : (1 + δ) ≠ 0 := by positivity
  have h2 : 1 - (1 - δ ^ 2) * (1 / (1 + δ)) = δ := by
    field_simp
    ring_nf
  rw [rho, h2]
  field_simp
  ring

theorem hOf_right (hδ : 0 < δ) (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h0 : 0 < y + δ) :
    hOf (1 - δ ^ 2) (1 / (y + δ)) * (1 + δ) = 1 + (1 - y) / δ := by
  have h2 : 1 - (1 - δ ^ 2) * (1 / (y + δ)) ^ 2 = δ / (y + δ) := by
    rw [← hy]
    field_simp
    ring
  rw [hOf, h2, ← hy]
  field_simp
  linear_combination hy

theorem rho_right (hδ : 0 < δ) (hy1 : y < 1) (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h0 : 0 < y + δ) :
    rho (1 - δ ^ 2) (1 / (y + δ)) =
      (1 - ((1 - y) / δ) ^ 2) / (2 * ((1 - y) / δ) ^ 2) := by
  have h2 : 1 - (1 - δ ^ 2) * (1 / (y + δ)) = 1 - y := by
    rw [← hy]
    field_simp
  have hy' : (1 - y) ≠ 0 := by linarith
  rw [rho, h2, ← hy]
  field_simp
  linear_combination (-δ) * hy

end InexactGradient
