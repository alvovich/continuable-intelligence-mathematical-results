import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set

/-! # Time changes for closed curves: periodization, plateau and nearly constant speed

Three scalar constructions used to place a closed curve of the source class (continuously
differentiable on the unit interval, closed only in value) into the class of periodic
curves on the unit circle, with energy close to the squared length:

* `hasDerivAt_fract_comp`: a function differentiable on the line whose values repeat after one
  unit near the origin becomes, composed with the fractional part, differentiable everywhere;
* `plateau`: a continuously differentiable increasing time change of the unit interval, locally
  constant near both ends, whose squared speed integrates to at most `1 / (1 - 4ε)`;
* `time_change`: for a continuous nonnegative squared speed `sp`, an increasing time change `φ`
  fixing `0` and `1` whose new squared speed `φ'^2 * sp ∘ φ` is bounded by the square of
  `∫₀¹ √sp + δ`.

No step uses an approximation theorem: the weight `√(sp + δ²)` is a closed form, and its inverse
primitive is the order isomorphism of a strictly increasing surjection. -/

namespace Isoholonomic.Frames.IsoholonomicTimeChange

open Set Filter Topology

noncomputable section

/-! ### Periodization by the fractional part -/

/-- Near every real `t`, a function of the fractional part is a translate of the function itself,
provided its values repeat after one unit near the origin. -/
theorem fract_eventuallyEq {E : Type*} (g : ℝ → E) {a : ℝ} (ha : 0 < a)
    (hp : ∀ s ∈ Ioo (-a) a, g (s + 1) = g s) (t : ℝ) :
    (fun u => g (Int.fract u)) =ᶠ[𝓝 t] fun u => g (u - ⌊t⌋) := by
  have hft : Int.fract t = t - ⌊t⌋ := rfl
  rcases eq_or_lt_of_le (Int.fract_nonneg t) with h0 | hpos
  · have ht : (⌊t⌋ : ℝ) = t := by linarith
    have hmin : 0 < min a 1 := lt_min ha one_pos
    have hmem : Ioo (t - min a 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with u hu
    rcases le_or_gt t u with htu | htu
    · have hfl : ⌊u⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hu.2]⟩
      simp only [Int.fract, hfl]
    · have hfl : ⌊u⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hu.1, min_le_right a 1], by push_cast; linarith⟩
      have hf : Int.fract u = (u - ⌊t⌋) + 1 := by
        simp only [Int.fract, hfl]; push_cast; ring
      rw [hf, hp]
      constructor <;> linarith [hu.1, min_le_left a 1]
  · have hmem : Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith) (Int.lt_floor_add_one t)
    filter_upwards [hmem] with u hu
    have hfl : ⌊u⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hu.1.le, hu.2⟩
    simp only [Int.fract, hfl]

/-- Periodization keeps differentiability at every real, including the integers. -/
theorem hasDerivAt_fract_comp {f f' : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hp : ∀ s ∈ Ioo (-a) a, f (s + 1) = f s) (t : ℝ) :
    HasDerivAt (fun u => f (Int.fract u)) (f' (Int.fract t)) t := by
  have hs : HasDerivAt (fun u : ℝ => u - (⌊t⌋ : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
  have h := (hd (t - ⌊t⌋)).scomp t hs
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (fract_eventuallyEq f ha hp t)

/-- Periodization keeps continuity at every real. -/
theorem continuous_fract_comp {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hc : Continuous f)
    (hp : ∀ s ∈ Ioo (-a) a, f (s + 1) = f s) :
    Continuous fun u => f (Int.fract u) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h : ContinuousAt (fun u : ℝ => f (u - ⌊t⌋)) t :=
    (hc.comp (continuous_id.sub continuous_const)).continuousAt
  exact h.congr (fract_eventuallyEq f ha hp t).symm

/-- Repetition of values on an open set repeats the derivative there. -/
theorem deriv_repeats {f f' : ℝ → ℂ} {a : ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hp : ∀ s ∈ Ioo (-a) a, f (s + 1) = f s) :
    ∀ s ∈ Ioo (-a) a, f' (s + 1) = f' s := by
  intro s hs
  have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 s := (hasDerivAt_id s).add_const 1
  have h := (hd (s + 1)).scomp s h1
  rw [one_smul] at h
  have he : (fun x => f (x + 1)) =ᶠ[𝓝 s] f :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx => hp x hx
  exact (h.congr_of_eventuallyEq he.symm).unique (hd s)

/-! ### The plateau time change -/

/-- The trapezoid weight: zero below `ε` and above `1 - ε`, one on `[2ε, 1 - 2ε]`. -/
def bump (ε s : ℝ) : ℝ := max 0 (min 1 (min ((s - ε) / ε) ((1 - ε - s) / ε)))

theorem bump_continuous (ε : ℝ) : Continuous (bump ε) := by
  unfold bump
  fun_prop

theorem bump_nonneg (ε s : ℝ) : 0 ≤ bump ε s := le_max_left _ _

theorem bump_le_one (ε s : ℝ) : bump ε s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem bump_eq_zero_left {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε) : bump ε s = 0 := by
  have h : (s - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h))

theorem bump_eq_zero_right {ε s : ℝ} (hε : 0 < ε) (hs : 1 - ε ≤ s) : bump ε s = 0 := by
  have h : (1 - ε - s) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h))

theorem bump_eq_one {ε s : ℝ} (hε : 0 < ε) (h1 : 2 * ε ≤ s) (h2 : s ≤ 1 - 2 * ε) :
    bump ε s = 1 := by
  have ha : 1 ≤ (s - ε) / ε := (le_div_iff₀ hε).2 (by linarith)
  have hb : 1 ≤ (1 - ε - s) / ε := (le_div_iff₀ hε).2 (by linarith)
  unfold bump
  rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one]

/-- The mass of the trapezoid weight is at least `1 - 4ε`. -/
theorem bump_integral_ge {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    1 - 4 * ε ≤ ∫ s in (0 : ℝ)..1, bump ε s := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (bump ε) MeasureTheory.volume a b :=
    fun a b => (bump_continuous ε).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * ε)) (hi (2 * ε) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (2 * ε) (1 - 2 * ε))
      (hi (1 - 2 * ε) 1)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..2 * ε, bump ε s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => bump_nonneg ε s
  have h3 : 0 ≤ ∫ s in (1 - 2 * ε)..1, bump ε s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => bump_nonneg ε s
  have h2 : ∫ s in (2 * ε)..(1 - 2 * ε), bump ε s = 1 - 4 * ε := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
    · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    · rw [uIcc_of_le (by linarith)] at hs
      exact bump_eq_one hε hs.1 hs.2
  linarith

/-- The plateau time change of the unit interval, with its exact derivative. -/
theorem plateau {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ χ χ' : ℝ → ℝ, (∀ s, HasDerivAt χ (χ' s) s) ∧ Continuous χ' ∧ (∀ s, 0 ≤ χ' s) ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧ (∀ s ≤ ε, χ s = 0 ∧ χ' s = 0) ∧
      (∀ s, 1 - ε ≤ s → χ s = 1 ∧ χ' s = 0) ∧
      ∫ s in (0 : ℝ)..1, χ' s ^ 2 ≤ 1 / (1 - 4 * ε) := by
  set B := ∫ s in (0 : ℝ)..1, bump ε s with hB
  have hB0 : 0 < B := lt_of_lt_of_le (by linarith) (bump_integral_ge hε hε4)
  have hc := bump_continuous ε
  have hi : ∀ a b : ℝ, IntervalIntegrable (bump ε) MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  refine ⟨fun s => (∫ u in (0 : ℝ)..s, bump ε u) / B, fun s => bump ε s / B, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro s
    exact ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt).div_const B
  · exact hc.div_const B
  · exact fun s => div_nonneg (bump_nonneg ε s) hB0.le
  · have hzero : ∀ s ≤ ε, ∫ u in (0 : ℝ)..s, bump ε u = 0 := by
      intro s hs
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
      · simp
      · exact bump_eq_zero_left hε (by
          rcases le_total 0 s with h | h
          · rw [uIcc_of_le h] at hu; linarith [hu.2]
          · rw [uIcc_of_ge h] at hu; linarith [hu.2])
    have hone : ∀ s, 1 - ε ≤ s → ∫ u in (0 : ℝ)..s, bump ε u = B := by
      intro s hs
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 s)]
      rw [intervalIntegral.integral_congr (a := 1) (b := s) (g := fun _ => (0 : ℝ))
        fun u hu => ?_]
      · simp [hB]
      · exact bump_eq_zero_right hε (by
          rcases le_total 1 s with h | h
          · rw [uIcc_of_le h] at hu; linarith [hu.1]
          · rw [uIcc_of_ge h] at hu; linarith [hu.1])
    have hmono : Monotone fun s => (∫ u in (0 : ℝ)..s, bump ε u) / B := by
      apply monotone_of_deriv_nonneg
      · exact fun s => (((hc.integral_hasStrictDerivAt 0 s).hasDerivAt).div_const B)
          |>.differentiableAt
      · intro s
        rw [(((hc.integral_hasStrictDerivAt 0 s).hasDerivAt).div_const B).deriv]
        exact div_nonneg (bump_nonneg ε s) hB0.le
    intro s
    constructor
    · have h := hmono (min_le_left s ε)
      simp only at h
      rw [hzero _ (min_le_right s ε), zero_div] at h
      exact h
    · have h := hmono (le_max_left s (1 - ε))
      simp only at h
      rw [hone _ (le_max_right s (1 - ε)), div_self hB0.ne'] at h
      exact h
  · intro s hs
    refine ⟨?_, by simp [bump_eq_zero_left hε hs]⟩
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · exact bump_eq_zero_left hε (by
        rcases le_total 0 s with h | h
        · rw [uIcc_of_le h] at hu; linarith [hu.2]
        · rw [uIcc_of_ge h] at hu; linarith [hu.2])
  · intro s hs
    refine ⟨?_, by simp [bump_eq_zero_right hε hs]⟩
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 s)]
    rw [intervalIntegral.integral_congr (a := 1) (b := s) (g := fun _ => (0 : ℝ))
      fun u hu => ?_]
    · simp only [intervalIntegral.integral_zero, add_zero]
      exact div_self hB0.ne'
    · exact bump_eq_zero_right hε (by
        rcases le_total 1 s with h | h
        · rw [uIcc_of_le h] at hu; linarith [hu.1]
        · rw [uIcc_of_ge h] at hu; linarith [hu.1])
  · have hsq : ∀ s ∈ Icc (0 : ℝ) 1, (bump ε s / B) ^ 2 ≤ bump ε s / B ^ 2 := by
      intro s _
      rw [div_pow]
      gcongr
      nlinarith [bump_nonneg ε s, bump_le_one ε s]
    calc ∫ s in (0 : ℝ)..1, (bump ε s / B) ^ 2
        ≤ ∫ s in (0 : ℝ)..1, bump ε s / B ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one
            (((hc.div_const B).pow 2).intervalIntegrable 0 1)
            ((hc.div_const _).intervalIntegrable 0 1) hsq
      _ = 1 / B := by
          rw [intervalIntegral.integral_div, ← hB]
          field_simp
      _ ≤ 1 / (1 - 4 * ε) :=
          one_div_le_one_div_of_le (by linarith) (bump_integral_ge hε hε4)

/-! ### The nearly constant-speed time change -/

theorem sqrt_add_sq_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Real.sqrt (a + δ ^ 2) ≤ Real.sqrt a + δ := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]

/-- For a continuous nonnegative squared speed `sp` and `δ > 0`, an increasing continuously
differentiable time change fixing `0` and `1` makes the new squared speed at most
`(∫₀¹ √sp + δ)²` everywhere. -/
theorem time_change (sp : ℝ → ℝ) (hc : Continuous sp) (h0 : ∀ t, 0 ≤ sp t) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ φ φ' : ℝ → ℝ, (∀ s, HasDerivAt φ (φ' s) s) ∧ Continuous φ' ∧ Monotone φ ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ s, φ' s ^ 2 * sp (φ s) ≤ ((∫ t in (0 : ℝ)..1, Real.sqrt (sp t)) + δ) ^ 2 := by
  set w : ℝ → ℝ := fun t => Real.sqrt (sp t + δ ^ 2) with hw
  have hwc : Continuous w := (hc.add continuous_const).sqrt
  have hwpos : ∀ t, 0 < w t := fun t => Real.sqrt_pos.2 (by positivity [h0 t])
  have hwsq : ∀ t, w t ^ 2 = sp t + δ ^ 2 := fun t =>
    Real.sq_sqrt (by positivity [h0 t])
  set Λ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, w u with hΛ
  have hd : ∀ t, HasDerivAt Λ (w t) t := fun t =>
    (hwc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hmono : StrictMono Λ := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]; exact hwpos t
  have hcont : Continuous Λ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hwi : ∀ a b : ℝ, IntervalIntegrable w MeasureTheory.volume a b :=
    fun a b => hwc.intervalIntegrable a b
  have hδw : ∀ t, δ ≤ w t := fun t => by
    rw [hw]; exact Real.le_sqrt_of_sq_le (by linarith [h0 t])
  have hlow : ∀ t, 0 ≤ t → δ * t ≤ Λ t := by
    intro t ht
    have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hwi 0 t)
      (fun u _ => hδw u)
    simpa [mul_comm] using h
  have hup : ∀ t, t ≤ 0 → Λ t ≤ δ * t := by
    intro t ht
    have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hwi t 0)
      (fun u _ => hδw u)
    simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h
    have hs : Λ t = -∫ u in t..0, w u := by
      simp only [hΛ]; rw [intervalIntegral.integral_symm t 0]
    rw [hs]; linarith
  have hsurj : Function.Surjective Λ := by
    refine hcont.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ ?_ (Filter.Tendsto.const_mul_atTop hδ tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop 0] with t ht using hlow t ht
    · refine Filter.tendsto_atBot_mono' _ ?_ (Filter.Tendsto.const_mul_atBot hδ tendsto_id)
      filter_upwards [Filter.eventually_le_atBot 0] with t ht using hup t ht
  set e := StrictMono.orderIsoOfSurjective Λ hmono hsurj
  have he : ∀ x, e x = Λ x := fun _ => rfl
  have hρ : ∀ y, HasDerivAt e.symm (w (e.symm y))⁻¹ y := fun y =>
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd (e.symm y))
      (hwpos _).ne' (Filter.Eventually.of_forall fun z => by
        rw [← he]; exact e.apply_symm_apply z)
  set W := Λ 1 with hW
  have hW0 : 0 ≤ W := by have := hlow 1 zero_le_one; linarith
  have hΛ0 : Λ 0 = 0 := intervalIntegral.integral_same
  refine ⟨fun s => e.symm (W * s), fun s => W / w (e.symm (W * s)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have hl : HasDerivAt (fun s : ℝ => W * s) W s := by
      simpa using (hasDerivAt_id s).const_mul W
    have h := (hρ (W * s)).comp s hl
    simp only [div_eq_inv_mul]
    exact h
  · exact continuous_const.div (hwc.comp (e.symm.continuous.comp (continuous_const_mul W)))
      fun s => (hwpos _).ne'
  · exact e.symm.monotone.comp fun a b hab => mul_le_mul_of_nonneg_left hab hW0
  · simp only [mul_zero]
    have h := e.symm_apply_apply 0
    rwa [he, hΛ0] at h
  · simp only [mul_one]
    have h := e.symm_apply_apply 1
    rwa [he] at h
  · intro s
    set u := e.symm (W * s)
    have hWle : W ≤ (∫ t in (0 : ℝ)..1, Real.sqrt (sp t)) + δ := by
      rw [hW]
      simp only [hΛ]
      have h := intervalIntegral.integral_mono_on zero_le_one (hwi 0 1)
        ((hc.sqrt.add continuous_const).intervalIntegrable 0 1)
        (fun t _ => sqrt_add_sq_le (h0 t) hδ.le)
      have h2 : ∫ t in (0 : ℝ)..1, (Real.sqrt (sp t) + δ) =
          (∫ t in (0 : ℝ)..1, Real.sqrt (sp t)) + δ := by
        rw [intervalIntegral.integral_add (hc.sqrt.intervalIntegrable 0 1)
          intervalIntegrable_const]
        simp
      exact h.trans_eq h2
    have hfrac : (W / w u) ^ 2 * sp u ≤ W ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity [hwpos u]), hwsq u]
      nlinarith [h0 u, sq_nonneg W, sq_nonneg δ]
    exact hfrac.trans (pow_le_pow_left₀ hW0 hWle 2)

end

end Isoholonomic.Frames.IsoholonomicTimeChange
