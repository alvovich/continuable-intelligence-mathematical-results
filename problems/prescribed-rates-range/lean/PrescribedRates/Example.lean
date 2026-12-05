import Mathlib
import PrescribedRates.Statement

set_option autoImplicit false

open Real Set MeasureTheory Filter Topology

namespace PrescribedRates

/-- The log-log profile `φ(u) = u (β + γ sin (log u))`; the function is `f(x) = exp (φ (log x))`,
that is `f(x) = x ^ (β + γ sin (log log x))`. -/
noncomputable def profile (β γ : ℝ) (u : ℝ) : ℝ := u * (β + γ * Real.sin (Real.log u))

/-- The profile is continuous on the whole line; at `0` the factor `u` kills the oscillation. -/
lemma continuous_profile (β γ : ℝ) : Continuous (profile β γ) := by
  have h1 : Continuous fun u : ℝ => u * Real.sin (Real.log u) := by
    rw [continuous_iff_continuousAt]
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · have ht : Tendsto (fun u : ℝ => u * Real.sin (Real.log u)) (𝓝 0) (𝓝 0) := by
        apply squeeze_zero_norm (a := fun u => ‖u‖)
        · intro u
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (by
            rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
        · simpa using (continuous_norm.tendsto (0 : ℝ))
      simpa [ContinuousAt] using ht
    · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (Real.continuousAt_log hu))
  have he : profile β γ = fun u => β * u + γ * (u * Real.sin (Real.log u)) := by
    funext u
    simp only [profile]
    ring
  rw [he]
  exact (continuous_const.mul continuous_id).add (continuous_const.mul h1)

/-- The derivative of the profile at a positive point. -/
lemma hasDerivAt_profile (β γ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (profile β γ) (β + γ * (Real.sin (Real.log u) + Real.cos (Real.log u))) u := by
  have hl : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hs := ((hl.sin).const_mul γ).const_add β
  have h := (hasDerivAt_id' u).mul hs
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Slopes of the profile on `[0, ∞)` lie in `[β - 2γ, β + 2γ]`. -/
lemma profile_slope (β γ : ℝ) (hγ : 0 ≤ γ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (β - 2 * γ) * (v - u) ≤ profile β γ v - profile β γ u ∧
      profile β γ v - profile β γ u ≤ (β + 2 * γ) * (v - u) := by
  have hc := continuous_profile β γ
  have hm1 : MonotoneOn (fun w => profile β γ w - (β - 2 * γ) * w) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (hc.sub (continuous_const.mul continuous_id)).continuousOn
      (f' := fun w => β + γ * (Real.sin (Real.log w) + Real.cos (Real.log w)) - (β - 2 * γ))
      (fun w hw => ?_) (fun w hw => ?_)
    · rw [interior_Ici] at hw
      exact ((hasDerivAt_profile β γ hw).sub
        ((hasDerivAt_id w).const_mul (β - 2 * γ)) |>.congr_deriv (by simp)).hasDerivWithinAt
    · have h1 := Real.neg_one_le_sin (Real.log w)
      have h2 := Real.neg_one_le_cos (Real.log w)
      nlinarith
  have hm2 : MonotoneOn (fun w => (β + 2 * γ) * w - profile β γ w) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((continuous_const.mul continuous_id).sub hc).continuousOn
      (f' := fun w => (β + 2 * γ) - (β + γ * (Real.sin (Real.log w) + Real.cos (Real.log w))))
      (fun w hw => ?_) (fun w hw => ?_)
    · rw [interior_Ici] at hw
      exact (((hasDerivAt_id w).const_mul (β + 2 * γ)).sub
        (hasDerivAt_profile β γ hw) |>.congr_deriv (by simp)).hasDerivWithinAt
    · have h1 := Real.sin_le_one (Real.log w)
      have h2 := Real.cos_le_one (Real.log w)
      nlinarith
  have hv : (0 : ℝ) ≤ v := hu.trans huv
  have a1 := hm1 (mem_Ici.mpr hu) (mem_Ici.mpr hv) huv
  have a2 := hm2 (mem_Ici.mpr hu) (mem_Ici.mpr hv) huv
  simp only at a1 a2
  constructor <;> nlinarith

/-- The candidate function `f(x) = exp (φ (log x))` for `x ≥ 1`, equal to `1` for `x ≤ 1`. -/
noncomputable def fex (β γ : ℝ) (x : ℝ) : ℝ := Real.exp (profile β γ (Real.log (max x 1)))

/-- The candidate function is positive. -/
lemma fex_pos (β γ x : ℝ) : 0 < fex β γ x := Real.exp_pos _

/-- The candidate function is continuous. -/
lemma continuous_fex (β γ : ℝ) : Continuous (fex β γ) := by
  have hl : Continuous fun x : ℝ => Real.log (max x 1) :=
    (continuous_id.max continuous_const).log
      (fun x => (lt_of_lt_of_le one_pos (le_max_right x 1)).ne')
  exact Real.continuous_exp.comp ((continuous_profile β γ).comp hl)

/-- On `[1, ∞)` the candidate function is `exp (φ (log x))`. -/
lemma fex_of_one_le (β γ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    fex β γ x = Real.exp (profile β γ (Real.log x)) := by
  simp only [fex, max_eq_left hx]

/-- Growth of the candidate function between two points of `[1, ∞)`. -/
lemma fex_growth (β γ : ℝ) (hγ : 0 ≤ γ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    fex β γ x * Real.exp ((β - 2 * γ) * (Real.log y - Real.log x)) ≤ fex β γ y ∧
      fex β γ y ≤ fex β γ x * Real.exp ((β + 2 * γ) * (Real.log y - Real.log x)) := by
  have hy : 1 ≤ y := hx.trans hxy
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have huv : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  obtain ⟨s1, s2⟩ := profile_slope β γ hγ hu huv
  rw [fex_of_one_le β γ hx, fex_of_one_le β γ hy, ← Real.exp_add, ← Real.exp_add]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)

/-- Regularity with constants: `∫₁ˣ f(t)/t dt` lies between `f(x)/8` and `f(x)/(β - 2γ)` for
`x ≥ 2`. -/
lemma regular_fex_bounds (β γ : ℝ) (hγ : 0 ≤ γ) (hθ : 0 < β - 2 * γ) (hΘ : β + 2 * γ ≤ 2)
    {x : ℝ} (hx : 2 ≤ x) :
    1 / 8 * fex β γ x ≤ ∫ t in (1 : ℝ)..x, fex β γ t / t ∧
      ∫ t in (1 : ℝ)..x, fex β γ t / t ≤ 1 / (β - 2 * γ) * fex β γ x := by
  set θ := β - 2 * γ with hθdef
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hint : ∀ a c : ℝ, 1 ≤ a → 1 ≤ c →
      IntervalIntegrable (fun t => fex β γ t / t) volume a c := by
    intro a c ha hc
    refine ContinuousOn.intervalIntegrable
      ((continuous_fex β γ).continuousOn.div continuousOn_id (fun t ht => ?_))
    rcases Set.mem_uIcc.mp ht with h | h
    · exact (lt_of_lt_of_le one_pos (ha.trans h.1)).ne'
    · exact (lt_of_lt_of_le one_pos (hc.trans h.1)).ne'
  have hx2 : (1 : ℝ) ≤ x / 2 := by linarith
  have hfx := fex_pos β γ x
  constructor
  · -- lower bound on the last half of the interval
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 1 (x / 2) le_rfl hx2)
      (hint (x / 2) x hx2 hx1)
    have hA : 0 ≤ ∫ t in (1 : ℝ)..x / 2, fex β γ t / t :=
      intervalIntegral.integral_nonneg hx2
        (fun t ht => div_nonneg (fex_pos β γ t).le (by linarith [ht.1]))
    have hB : ∫ _ in x / 2..x, fex β γ x / (4 * x) ≤ ∫ t in x / 2..x, fex β γ t / t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint (x / 2) x hx2 hx1) (fun t ht => ?_)
      have ht1 : 1 ≤ t := hx2.trans ht.1
      have ht0 : 0 < t := by linarith
      have hg := (fex_growth β γ hγ ht1 ht.2).2
      have hd0 : 0 ≤ Real.log x - Real.log t := by
        linarith [Real.log_le_log ht0 ht.2]
      have hd : Real.log x - Real.log t ≤ Real.log 2 := by
        have := Real.log_le_log hx0 (show x ≤ 2 * t by linarith [ht.1])
        rw [Real.log_mul (by norm_num) ht0.ne'] at this
        linarith
      have he : Real.exp ((β + 2 * γ) * (Real.log x - Real.log t)) ≤ 4 := by
        have h4 : Real.exp (2 * Real.log 2) = 4 := by
          rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
          norm_num
        rw [← h4]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hft := fex_pos β γ t
      have hf4 : fex β γ x ≤ 4 * fex β γ t := by nlinarith
      rw [div_le_div_iff₀ (by positivity) ht0]
      calc fex β γ x * t ≤ (4 * fex β γ t) * t := mul_le_mul_of_nonneg_right hf4 ht0.le
        _ ≤ (4 * fex β γ t) * x := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = fex β γ t * (4 * x) := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hB
    have hc : (x - x / 2) * (fex β γ x / (4 * x)) = 1 / 8 * fex β γ x := by
      field_simp
      ring
    linarith
  · -- upper bound by a power of `t`
    set c := fex β γ x * Real.exp (-θ * Real.log x) with hcdef
    have hC : ∫ t in (1 : ℝ)..x, fex β γ t / t ≤ ∫ t in (1 : ℝ)..x, c * t ^ (θ - 1) := by
      refine intervalIntegral.integral_mono_on hx1 (hint 1 x le_rfl hx1)
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c)
        (fun t ht => ?_)
      have ht0 : 0 < t := by linarith [ht.1]
      have hg := (fex_growth β γ hγ ht.1 ht.2).1
      have hone : Real.exp (θ * (Real.log x - Real.log t)) *
          (Real.exp (-θ * Real.log x) * Real.exp (Real.log t * θ)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show θ * (Real.log x - Real.log t) + (-θ * Real.log x + Real.log t * θ) = 0 by ring,
          Real.exp_zero]
      have key : fex β γ t ≤ c * t ^ θ := by
        rw [Real.rpow_def_of_pos ht0, hcdef]
        calc fex β γ t = fex β γ t * Real.exp (θ * (Real.log x - Real.log t)) *
              (Real.exp (-θ * Real.log x) * Real.exp (Real.log t * θ)) := by
                rw [mul_assoc, hone, mul_one]
          _ ≤ fex β γ x * (Real.exp (-θ * Real.log x) * Real.exp (Real.log t * θ)) :=
                mul_le_mul_of_nonneg_right hg (by positivity)
          _ = _ := by ring
      rw [Real.rpow_sub_one ht0.ne', mul_div_assoc', div_le_div_iff_of_pos_right ht0]
      exact key
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.one_rpow] at hC
    have hxθ : c * x ^ θ = fex β γ x := by
      rw [hcdef, Real.rpow_def_of_pos hx0, mul_assoc, ← Real.exp_add,
        show -θ * Real.log x + Real.log x * θ = 0 by ring, Real.exp_zero, mul_one]
    have hc0 : 0 ≤ c := by positivity
    calc ∫ t in (1 : ℝ)..x, fex β γ t / t ≤ c * ((x ^ θ - 1) / θ) := hC
      _ ≤ c * (x ^ θ / θ) := by gcongr; linarith
      _ = 1 / θ * fex β γ x := by rw [← hxθ]; ring


/-- Regularity: `∫₁ˣ f(t)/t dt` has the order of `f(x)`. -/
lemma regular_fex (β γ : ℝ) (hγ : 0 ≤ γ) (hθ : 0 < β - 2 * γ) (hΘ : β + 2 * γ ≤ 2) :
    SameOrder (fun x => ∫ t in (1 : ℝ)..x, fex β γ t / t) (fex β γ) :=
  ⟨1 / 8, 1 / (β - 2 * γ), 2, by norm_num, one_div_pos.2 hθ,
    fun _ hx => regular_fex_bounds β γ hγ hθ hΘ hx⟩

end PrescribedRates
