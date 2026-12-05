import InexactGradient.Model

set_option autoImplicit false

/-!
# The middle regime in the parameter `u` and the best stepsize

With `c = 1 - δ²` the middle regime is `1 / (1 + δ) ≤ u ≤ uR`, the stepsize is
`hOf c u = u (2 - u - c u²) / (1 - c u²)`, the inverse constant is
`rho c u = c u (2 - u - c u²) / (2 (1 - c u))`, and the sign of the inner product of the error with
the direction is the opposite of the sign of `F c u = 1 - u - c u² (1 - c u)`, which is a positive
multiple of the derivative of `rho c`.
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

/-- The stepsize in the parameter `u`. -/
noncomputable def hOf (c u : ℝ) : ℝ := u * (2 - u - c * u ^ 2) / (1 - c * u ^ 2)

/-- The inverse constant in the parameter `u`. -/
noncomputable def rho (c u : ℝ) : ℝ := c * u * (2 - u - c * u ^ 2) / (2 * (1 - c * u))

/-- The cubic whose root is the best parameter. -/
def F (c u : ℝ) : ℝ := 1 - u - c * u ^ 2 * (1 - c * u)

theorem F_sub (c u v : ℝ) :
    F c u - F c v = (v - u) * (1 + c * (u + v) - c ^ 2 * (u ^ 2 + u * v + v ^ 2)) := by
  simp only [F]; ring

theorem F_factor_pos {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v) (hcu : c * u < 1)
    (hcv : c * v < 1) : 0 < 1 + c * (u + v) - c ^ 2 * (u ^ 2 + u * v + v ^ 2) := by
  have a0 : 0 ≤ c * u := by positivity
  have b0 : 0 ≤ c * v := by positivity
  nlinarith [mul_nonneg a0 (sub_nonneg.2 hcu.le), mul_nonneg b0 (sub_nonneg.2 hcv.le),
    mul_nonneg a0 (sub_nonneg.2 hcv.le), mul_lt_one_of_nonneg_of_lt_one_left a0 hcu hcv.le]

/-- `F c` is strictly decreasing on `0 < u`, `c u < 1`. -/
theorem F_lt_iff {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v) (hcu : c * u < 1)
    (hcv : c * v < 1) : F c v < F c u ↔ u < v := by
  have h := F_sub c u v
  have hp := F_factor_pos hc hu hv hcu hcv
  rw [← sub_pos, h, mul_pos_iff_of_pos_right hp, sub_pos]

/-- The inverse constant is maximal at the root of `F`. -/
theorem rho_sub {c u v : ℝ} (hcu : c * u < 1) (hcv : c * v < 1) (hv : F c v = 0) :
    rho c v - rho c u = c * (v - u) ^ 2 * (1 + c * u + 2 * (c * v)) / (2 * (1 - c * u)) := by
  have h1 : (1 - c * u) ≠ 0 := by linarith
  have h2 : (1 - c * v) ≠ 0 := by linarith
  rw [rho, rho, div_sub_div _ _ (by simpa using h2) (by simpa using h1), div_eq_div_iff (by
    simp [h1, h2]) (by simpa using h1)]
  simp only [F] at hv
  linear_combination (4 * c * (v - u) * (1 - c * u)) * hv * 2

/-- The right end of the middle regime is `u = 1 / (y + δ)`. -/
theorem exists_y {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ y : ℝ, 0 < y ∧ y < 1 ∧
    y ^ 2 + δ * y = 1 - δ ^ 2 ∧ 1 < y + δ ∧ (2 - δ) * y < 2 - 2 * δ := by
  have hs0 : 0 ≤ 4 - 3 * δ ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hs0
  set s := Real.sqrt (4 - 3 * δ ^ 2) with hsdef
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : δ < s := by
    refine lt_of_pow_lt_pow_left₀ 2 hsn ?_
    nlinarith
  have h2 : s < 2 + δ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    nlinarith
  have h3 : 2 - δ < s := by
    refine lt_of_pow_lt_pow_left₀ 2 hsn ?_
    nlinarith
  have hy : ((s - δ) / 2) ^ 2 + δ * ((s - δ) / 2) = 1 - δ ^ 2 := by nlinarith
  refine ⟨(s - δ) / 2, by linarith, by linarith, hy, by linarith, ?_⟩
  set y := (s - δ) / 2
  by_contra hcon
  push Not at hcon
  have hy0 : 0 < 2 - δ := by linarith
  have hk : (2 - 2 * δ) ^ 2 ≤ ((2 - δ) * y) ^ 2 := pow_le_pow_left₀ (by linarith) hcon 2
  have hk2 : δ * (2 - δ) * (2 - 2 * δ) ≤ δ * (2 - δ) * ((2 - δ) * y) :=
    mul_le_mul_of_nonneg_left hcon (by positivity)
  have hk3 : (2 - δ) ^ 2 * (y ^ 2 + δ * y) = (2 - δ) ^ 2 * (1 - δ ^ 2) := by rw [hy]
  have hk4 : 0 < (1 - δ) * (δ ^ 2 * (1 - δ)) := by
    have : 0 < 1 - δ := by linarith
    positivity
  nlinarith

section Range

variable {δ y : ℝ}

/-- Bounds on the parameter in the middle regime. -/
theorem range_bounds {u : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hy : y ^ 2 + δ * y = 1 - δ ^ 2)
    (h1 : 1 < y + δ) (hu : 0 < u) (huR : u * (y + δ) ≤ 1) :
    u < 1 ∧ (1 - δ ^ 2) * u ≤ y ∧ (1 - δ ^ 2) * u < 1 ∧ (1 - δ ^ 2) * u ^ 2 < 1 := by
  have hc : (1 - δ ^ 2) * u = y * (u * (y + δ)) := by rw [← hy]; ring
  have hcu : (1 - δ ^ 2) * u ≤ y := by rw [hc]; nlinarith
  have hu1 : u < 1 := by nlinarith
  refine ⟨hu1, hcu, by linarith, ?_⟩
  nlinarith

/-- The stepsize is strictly increasing in the parameter. -/
theorem hOf_lt_iff {u v : ℝ} (hδ : 0 < δ) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h1 : 1 < y + δ) (h2 : (2 - δ) * y < 2 - 2 * δ)
    (hu : 0 < u) (huR : u * (y + δ) ≤ 1) (hv : 0 < v) (hvR : v * (y + δ) ≤ 1) :
    hOf (1 - δ ^ 2) u < hOf (1 - δ ^ 2) v ↔ u < v := by
  have hyδ : 0 < y + δ := by linarith
  set w := 1 / (y + δ) with hw
  have hw0 : 0 < w := by positivity
  have hwe : w * (y + δ) = 1 := by rw [hw]; field_simp
  obtain ⟨hu1, -, hcu, hcu2⟩ := range_bounds hy0 hy1 hy h1 hu huR
  obtain ⟨hv1, -, hcv, hcv2⟩ := range_bounds hy0 hy1 hy h1 hv hvR
  obtain ⟨hw1, -, hcw, hcw2⟩ := range_bounds hy0 hy1 hy h1 hw0 hwe.le
  have huw : u ≤ w := by
    rw [hw, le_div_iff₀ hyδ]; exact huR
  have hvw : v ≤ w := by
    rw [hw, le_div_iff₀ hyδ]; exact hvR
  have hc0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  set c := 1 - δ ^ 2 with hcdef
  have hB : 0 < 2 - u - v - c * (u ^ 2 - u * v + v ^ 2) + c ^ 2 * (u ^ 2 * v ^ 2) := by
    have b1 : 2 - u - v - c * (u ^ 2 - u * v + v ^ 2) + c ^ 2 * (u ^ 2 * v ^ 2) -
        (2 - w - v - c * (w ^ 2 - w * v + v ^ 2) + c ^ 2 * (w ^ 2 * v ^ 2)) =
        (w - u) * ((1 - c * v) + c * (u + w) * (1 - c * v ^ 2)) := by ring
    have b2 : 2 - w - v - c * (w ^ 2 - w * v + v ^ 2) + c ^ 2 * (w ^ 2 * v ^ 2) -
        (2 - w - w - c * (w ^ 2 - w * w + w ^ 2) + c ^ 2 * (w ^ 2 * w ^ 2)) =
        (w - v) * ((1 - c * w) + c * (v + w) * (1 - c * w ^ 2)) := by ring
    have p1 : 0 ≤ (w - u) * ((1 - c * v) + c * (u + w) * (1 - c * v ^ 2)) :=
      mul_nonneg (by linarith) (add_nonneg (by linarith)
        (mul_nonneg (mul_nonneg hc0 (by linarith)) (by linarith)))
    have p2 : 0 ≤ (w - v) * ((1 - c * w) + c * (v + w) * (1 - c * w ^ 2)) :=
      mul_nonneg (by linarith) (add_nonneg (by linarith)
        (mul_nonneg (mul_nonneg hc0 (by linarith)) (by linarith)))
    have b3 : (y + δ) ^ 2 *
        (2 - w - w - c * (w ^ 2 - w * w + w ^ 2) + c ^ 2 * (w ^ 2 * w ^ 2)) =
        2 - 2 * δ - (2 - δ) * y := by
      have e1 : c * w = y := by rw [← hy]; linear_combination y * hwe
      have e2 : 2 - w - w - c * (w ^ 2 - w * w + w ^ 2) + c ^ 2 * (w ^ 2 * w ^ 2) =
          2 - 2 * w - (c * w) * w + (c * w) ^ 2 * w ^ 2 := by ring
      rw [e2, e1]
      linear_combination (-(2 + y) * (y + δ) + y ^ 2 * (w * (y + δ) + 1)) * hwe + 2 * hy
    have p3 : 0 < 2 - w - w - c * (w ^ 2 - w * w + w ^ 2) + c ^ 2 * (w ^ 2 * w ^ 2) := by
      have : 0 < (y + δ) ^ 2 *
          (2 - w - w - c * (w ^ 2 - w * w + w ^ 2) + c ^ 2 * (w ^ 2 * w ^ 2)) := by
        rw [b3]; linarith
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    linarith
  have su : 0 < 1 - c * u ^ 2 := by linarith
  have sv : 0 < 1 - c * v ^ 2 := by linarith
  have hsub : hOf c v - hOf c u = (v - u) *
      (2 - u - v - c * (u ^ 2 - u * v + v ^ 2) + c ^ 2 * (u ^ 2 * v ^ 2)) /
      ((1 - c * v ^ 2) * (1 - c * u ^ 2)) := by
    rw [hOf, hOf, div_sub_div _ _ sv.ne' su.ne']
    congr 1
    ring
  rw [← sub_pos, hsub, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_right hB,
    sub_pos]

end Range

end InexactGradient
