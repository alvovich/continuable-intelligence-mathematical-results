import WitsenhausenRate.Bounds

set_option autoImplicit false

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal

theorem measurableSet_abs_ge (c : ℝ) : MeasurableSet {x : ℝ | c ≤ |x|} :=
  measurableSet_le measurable_const continuous_abs.measurable

/-- The cost of the three-level pair, with the transport gain moved to the left. -/
theorem cost_three_le (s k a z₀ : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z₀) (hza : z₀ ≤ a) :
    cost s k (threeF a) (threeG a z₀) +
        ENNReal.ofReal (2 * a * k ^ 2) * prior s {x | a / 2 + 1 ≤ |x|} ≤
      ENNReal.ofReal (k ^ 2 * s ^ 2) + ENNReal.ofReal (a ^ 2) * gaussianReal 0 1 {n | z₀ ≤ |n|} +
        ENNReal.ofReal (4 * a ^ 2) *
          (prior s {x | a / 2 ≤ |x|} * gaussianReal 0 1 {n | a - z₀ ≤ |n|}) := by
  set T1 := {x : ℝ | a / 2 + 1 ≤ |x|}
  set T2 := {n : ℝ | z₀ ≤ |n|}
  set U1 := {x : ℝ | a / 2 ≤ |x|}
  set U2 := {n : ℝ | a - z₀ ≤ |n|}
  have hT1 : MeasurableSet T1 := measurableSet_abs_ge _
  have hT2 : MeasurableSet T2 := measurableSet_abs_ge _
  have hU1 : MeasurableSet U1 := measurableSet_abs_ge _
  have hU2 : MeasurableSet U2 := measurableSet_abs_ge _
  have e1 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * a * k ^ 2 * (if a / 2 + 1 ≤ |p.1| then 1 else 0)))
      = (T1 ×ˢ Set.univ).indicator (fun _ ↦ ENNReal.ofReal (2 * a * k ^ 2)) := by
    funext p
    by_cases h : a / 2 + 1 ≤ |p.1|
    · rw [if_pos h, Set.indicator_of_mem (show p ∈ T1 ×ˢ Set.univ from ⟨h, Set.mem_univ _⟩),
        mul_one]
    · rw [if_neg h, Set.indicator_of_notMem (show p ∉ T1 ×ˢ Set.univ from fun hp ↦ h hp.1),
        mul_zero, ENNReal.ofReal_zero]
  have e2 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (a ^ 2 * (if z₀ ≤ |p.2| then 1 else 0)))
      = (Set.univ ×ˢ T2).indicator (fun _ ↦ ENNReal.ofReal (a ^ 2)) := by
    funext p
    by_cases h : z₀ ≤ |p.2|
    · rw [if_pos h, Set.indicator_of_mem (show p ∈ Set.univ ×ˢ T2 from ⟨Set.mem_univ _, h⟩),
        mul_one]
    · rw [if_neg h, Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ T2 from fun hp ↦ h hp.2),
        mul_zero, ENNReal.ofReal_zero]
  have e3 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (4 * a ^ 2 * ((if a / 2 ≤ |p.1| then 1 else 0) *
        (if a - z₀ ≤ |p.2| then 1 else 0))))
      = (U1 ×ˢ U2).indicator (fun _ ↦ ENNReal.ofReal (4 * a ^ 2)) := by
    funext p
    by_cases h : a / 2 ≤ |p.1|
    · by_cases h' : a - z₀ ≤ |p.2|
      · rw [if_pos h, if_pos h', Set.indicator_of_mem (show p ∈ U1 ×ˢ U2 from ⟨h, h'⟩),
          mul_one, mul_one]
      · rw [if_pos h, if_neg h', Set.indicator_of_notMem (show p ∉ U1 ×ˢ U2 from fun hp ↦ h' hp.2),
          mul_zero, mul_zero, ENNReal.ofReal_zero]
    · rw [if_neg h, Set.indicator_of_notMem (show p ∉ U1 ×ˢ U2 from fun hp ↦ h hp.1),
        zero_mul, mul_zero, ENNReal.ofReal_zero]
  have hpt : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (k ^ 2 * (threeF a p.1 - p.1) ^ 2) +
          ENNReal.ofReal ((threeF a p.1 - threeG a z₀ (threeF a p.1 + p.2)) ^ 2)) +
        ENNReal.ofReal (2 * a * k ^ 2 * (if a / 2 + 1 ≤ |p.1| then 1 else 0)) ≤
      (ENNReal.ofReal (k ^ 2 * p.1 ^ 2) +
          ENNReal.ofReal (a ^ 2 * (if z₀ ≤ |p.2| then 1 else 0))) +
        ENNReal.ofReal (4 * a ^ 2 * ((if a / 2 ≤ |p.1| then 1 else 0) *
          (if a - z₀ ≤ |p.2| then 1 else 0))) := by
    intro p
    have hT := transport_le a p.1 ha
    have hE := estimation_le a z₀ p.1 p.2 hz hza
    have i1 : 0 ≤ (if a / 2 + 1 ≤ |p.1| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have i2 : 0 ≤ (if z₀ ≤ |p.2| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have i3 : 0 ≤ (if a / 2 ≤ |p.1| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have i4 : 0 ≤ (if a - z₀ ≤ |p.2| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hk2 := sq_nonneg k
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_left hT hk2
    nlinarith
  have hL := lintegral_mono (μ := (prior s).prod (gaussianReal 0 1)) hpt
  have m1 : Measurable ((T1 ×ˢ Set.univ).indicator
      (fun _ : ℝ × ℝ ↦ ENNReal.ofReal (2 * a * k ^ 2))) :=
    measurable_const.indicator (hT1.prod MeasurableSet.univ)
  have m2 : Measurable ((Set.univ ×ˢ T2).indicator (fun _ : ℝ × ℝ ↦ ENNReal.ofReal (a ^ 2))) :=
    measurable_const.indicator (MeasurableSet.univ.prod hT2)
  have m3 : Measurable ((U1 ×ˢ U2).indicator (fun _ : ℝ × ℝ ↦ ENNReal.ofReal (4 * a ^ 2))) :=
    measurable_const.indicator (hU1.prod hU2)
  rw [← e1] at m1
  rw [← e2] at m2
  rw [← e3] at m3
  rw [lintegral_add_right _ m1, lintegral_add_right _ m3, lintegral_add_right _ m2,
    e1, e2, e3, lintegral_indicator_const (hT1.prod MeasurableSet.univ),
    lintegral_indicator_const (MeasurableSet.univ.prod hT2),
    lintegral_indicator_const (hU1.prod hU2), Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul,
    lintegral_fst s (fun x ↦ ENNReal.ofReal (k ^ 2 * x ^ 2)) (by fun_prop),
    lintegral_sq_prior s _ (sq_nonneg k)] at hL
  exact hL

/-- The gap is at least the transport gain of the three-level pair minus its estimation cost,
with Chernoff bounds on the Gaussian tails and the density bound on `[y, y + s]`. -/
theorem gap_three (s k a z₀ : ℝ) (hs : 0 < s) (hk : 0 < k) (ha : 0 ≤ a) (hz : 0 ≤ z₀)
    (hza : z₀ ≤ a) :
    2 * a * (rexp (-(a / 2 + 1 + s) ^ 2 / (2 * s ^ 2)) / 3) -
        (a ^ 2 * (2 * rexp (-z₀ ^ 2 / 2)) +
          4 * a ^ 2 * ((2 * rexp (-(a / 2) ^ 2 / (2 * s ^ 2))) * (2 * rexp (-(a - z₀) ^ 2 / 2)))) /
          k ^ 2 ≤ Gstar s k := by
  set p1 := rexp (-(a / 2 + 1 + s) ^ 2 / (2 * s ^ 2)) / 3
  set q1 := 2 * rexp (-z₀ ^ 2 / 2)
  set p0 := 2 * rexp (-(a / 2) ^ 2 / (2 * s ^ 2))
  set q2 := 2 * rexp (-(a - z₀) ^ 2 / 2)
  have hp1 : 0 ≤ p1 := by positivity
  have hq1 : 0 ≤ q1 := by positivity
  have hp0 : 0 ≤ p0 := by positivity
  have hq2 : 0 ≤ q2 := by positivity
  have hv : (s ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  -- tail bounds
  have tT1 : ENNReal.ofReal p1 ≤ prior s {x | a / 2 + 1 ≤ |x|} := by
    refine (tail_ge s hs (by positivity : 0 ≤ a / 2 + 1)).trans (measure_mono ?_)
    intro x hx
    exact le_trans hx (le_abs_self x)
  have tT2 : gaussianReal 0 1 {n | z₀ ≤ |n|} ≤ ENNReal.ofReal q1 := by
    have := abs_tail_le 1 one_ne_zero hz
    simpa [q1] using this
  have tU1 : prior s {x | a / 2 ≤ |x|} ≤ ENNReal.ofReal p0 := by
    have := abs_tail_le _ hv (y := a / 2) (by positivity)
    rw [Real.coe_toNNReal _ (sq_nonneg s)] at this
    exact this
  have tU2 : gaussianReal 0 1 {n | a - z₀ ≤ |n|} ≤ ENNReal.ofReal q2 := by
    have := abs_tail_le 1 one_ne_zero (sub_nonneg.mpr hza)
    simpa [q2] using this
  have hc := cost_three_le s k a z₀ ha hz hza
  have hstep : cost s k (threeF a) (threeG a z₀) + ENNReal.ofReal (2 * a * k ^ 2 * p1) ≤
      ENNReal.ofReal (k ^ 2 * s ^ 2 + a ^ 2 * q1 + 4 * a ^ 2 * (p0 * q2)) := by
    calc cost s k (threeF a) (threeG a z₀) + ENNReal.ofReal (2 * a * k ^ 2 * p1)
        = cost s k (threeF a) (threeG a z₀) +
            ENNReal.ofReal (2 * a * k ^ 2) * ENNReal.ofReal p1 := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ cost s k (threeF a) (threeG a z₀) +
            ENNReal.ofReal (2 * a * k ^ 2) * prior s {x | a / 2 + 1 ≤ |x|} := by gcongr
      _ ≤ _ := hc
      _ ≤ ENNReal.ofReal (k ^ 2 * s ^ 2) + ENNReal.ofReal (a ^ 2) * ENNReal.ofReal q1 +
            ENNReal.ofReal (4 * a ^ 2) * (ENNReal.ofReal p0 * ENNReal.ofReal q2) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfin : cost s k (threeF a) (threeG a z₀) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hstep)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  set B := k ^ 2 * s ^ 2 + a ^ 2 * q1 + 4 * a ^ 2 * (p0 * q2) - 2 * a * k ^ 2 * p1
  have hB : 0 ≤ B := by
    have := ENNReal.toReal_nonneg (a := cost s k (threeF a) (threeG a z₀))
    simp only [B]; linarith
  have hcB : cost s k (threeF a) (threeG a z₀) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (by simp only [B]; linarith)
  have := Gstar_ge_of_cost_le s k B hk hB (measurable_threeF a) (measurable_threeG a z₀) hcB
  refine le_trans (le_of_eq ?_) this
  simp only [B]
  field_simp
  ring

end WitsenhausenRate
