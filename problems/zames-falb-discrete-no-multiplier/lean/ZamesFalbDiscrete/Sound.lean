import ZamesFalbDiscrete.Frequencies

set_option autoImplicit false

/-!
# The inequalities exclude all multipliers
-/

namespace ZamesFalbFrequencies

open Complex

/-- The modulus of the exponentials. -/
theorem norm_exp_shift (ω : ℝ) (i : ℤ) : ‖exp (-(ω * i * I))‖ = 1 := by
  have : -((ω : ℂ) * i * I) = ((-(ω * i) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

/-- The terms of a multiplier with summable sequence. -/
theorem hasSum_multiplier {h : ℤ → ℝ} (hs : Summable fun i => |h i|) (G : ℝ → ℂ) (ω : ℝ) :
    HasSum (fun i : ℤ => h i * (G ω * exp (-(ω * i * I))).re)
      ((∑' i : ℤ, (h i : ℂ) * exp (-(ω * i * I))) * G ω).re := by
  have h1 : Summable fun i : ℤ => (h i : ℂ) * exp (-(ω * i * I)) := by
    refine Summable.of_norm ?_
    refine hs.congr fun i => ?_
    rw [norm_mul, norm_exp_shift, mul_one, norm_real, Real.norm_eq_abs]
  have h2 := reCLM.hasSum (h1.hasSum.mul_right (G ω))
  refine h2.congr_fun ?_
  intro i
  change h i * (G ω * exp (-(ω * i * I))).re = ((h i : ℂ) * exp (-(ω * i * I)) * G ω).re
  have e : (h i : ℂ) * exp (-(ω * i * I)) * G ω = (h i : ℂ) * (G ω * exp (-(ω * i * I))) := by
    ring
  rw [e, re_ofReal_mul]

/-- The weighted sum of `Re (M G)`. -/
theorem hasSum_weighted {N : ℕ} {h : ℤ → ℝ} (hs : Summable fun i => |h i|) (G : ℝ → ℂ)
    (w lam : Fin N → ℝ) : HasSum (fun i : ℤ => h i * weighted G w lam i)
      (weighted G w lam 0 - ∑ r, lam r * (multiplierResponse h (w r) * G (w r)).re) := by
  have h1 : ∀ r, HasSum (fun i : ℤ => lam r * (h i * (G (w r) * exp (-(w r * i * I))).re))
      (lam r * ((∑' i : ℤ, (h i : ℂ) * exp (-(w r * i * I))) * G (w r)).re) := fun r =>
    (hasSum_multiplier hs G (w r)).mul_left _
  have h2 := hasSum_sum fun r (_ : r ∈ Finset.univ) => h1 r
  convert h2 using 1
  · funext i
    rw [weighted, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rw [weighted, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : multiplierResponse h (w r) * G (w r) =
        G (w r) - (∑' i : ℤ, (h i : ℂ) * exp (-(w r * i * I))) * G (w r) := by
      rw [multiplierResponse]; ring
    have e0 : exp (-((w r : ℂ) * ((0 : ℤ) : ℂ) * I)) = 1 := by simp
    rw [e, sub_re, e0, mul_one]
    ring

/-- A suitable multiplier makes the weighted sum positive. -/
theorem sum_pos_of_suitable {N : ℕ} {h : ℤ → ℝ} {G : ℝ → ℂ} {w lam : Fin N → ℝ}
    (hw : ∀ r, w r ∈ Set.Ioc 0 Real.pi) (hlam : ∀ r, 0 ≤ lam r) (hne : ∃ r, lam r ≠ 0)
    (hG : ∀ ω ∈ Set.Icc 0 Real.pi, 0 < (multiplierResponse h ω * G ω).re) :
    0 < ∑ r, lam r * (multiplierResponse h (w r) * G (w r)).re := by
  obtain ⟨r₀, hr₀⟩ := hne
  have hpos : ∀ r, 0 < (multiplierResponse h (w r) * G (w r)).re := fun r =>
    hG _ ⟨(hw r).1.le, (hw r).2⟩
  refine Finset.sum_pos' (fun r _ => mul_nonneg (hlam r) (hpos r).le) ⟨r₀, Finset.mem_univ _, ?_⟩
  exact mul_pos (lt_of_le_of_ne (hlam r₀) hr₀.symm) (hpos r₀)

/-- If the inequalities hold and the weighted real part at `i = 0` is not positive, then there is no
suitable multiplier. -/
theorem not_hasSuitable {N : ℕ} {G : ℝ → ℂ} {w lam : Fin N → ℝ}
    (hw : ∀ r, w r ∈ Set.Ioc 0 Real.pi) (hlam : ∀ r, 0 ≤ lam r) (hne : ∃ r, lam r ≠ 0)
    (h0 : weighted G w lam 0 ≤ 0) (hi : ∀ i : ℤ, weighted G w lam 0 ≤ weighted G w lam i) :
    ¬ HasSuitable IsMultiplier G := by
  rintro ⟨h, ⟨-, hnn, hs, hle⟩, hG⟩
  have habs : Summable fun i => |h i| := hs.congr fun i => (abs_of_nonneg (hnn i)).symm
  have h1 := hasSum_weighted habs G w lam
  have h2 := sum_pos_of_suitable hw hlam hne hG
  have h3 : HasSum (fun i : ℤ => h i * weighted G w lam 0) ((∑' i, h i) * weighted G w lam 0) :=
    hs.hasSum.mul_right _
  have h4 := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hi i) (hnn i)) h3 h1
  nlinarith

/-- The same for odd multipliers. -/
theorem not_hasSuitable_odd {N : ℕ} {G : ℝ → ℂ} {w lam : Fin N → ℝ}
    (hw : ∀ r, w r ∈ Set.Ioc 0 Real.pi) (hlam : ∀ r, 0 ≤ lam r) (hne : ∃ r, lam r ≠ 0)
    (hi : ∀ i : ℤ, weighted G w lam 0 ≤ -|weighted G w lam i|) :
    ¬ HasSuitable IsOddMultiplier G := by
  rintro ⟨h, ⟨-, hs, hle⟩, hG⟩
  have h1 := hasSum_weighted hs G w lam
  have h2 := sum_pos_of_suitable hw hlam hne hG
  have h0 : weighted G w lam 0 ≤ 0 := (hi 0).trans (neg_nonpos.2 (abs_nonneg _))
  have h3 : HasSum (fun i : ℤ => |h i| * weighted G w lam 0)
      ((∑' i, |h i|) * weighted G w lam 0) := hs.hasSum.mul_right _
  have h4 := hasSum_le (fun i => ?_) h3 h1
  · nlinarith
  · have h5 := mul_le_mul_of_nonneg_left (hi i) (abs_nonneg (h i))
    have h6 := neg_abs_le (h i * weighted G w lam i)
    rw [abs_mul] at h6
    linarith

/-- The shifted response of a plant with finite impulse response. -/
theorem re_response_shift {d : ℕ} (a : Fin d → ℝ) (ω : ℝ) (i : ℤ) :
    (response a ω * exp (-(ω * i * I))).re = ∑ k : Fin d, a k * Real.cos (ω * ((k : ℕ) + i)) := by
  rw [response, Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (a k : ℂ) * exp (-(ω * (k : ℕ) * I)) * exp (-(ω * i * I)) =
      (a k : ℂ) * exp (((-(ω * ((k : ℕ) + i)) : ℝ) : ℂ) * I) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  rw [e, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]

end ZamesFalbFrequencies
