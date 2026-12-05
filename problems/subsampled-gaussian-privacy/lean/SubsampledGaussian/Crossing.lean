import Mathlib

/-!
# The crossing lemma

`Δ` starts at `0`, tends to `0` at infinity, and decreases with the rate `D`.  If `D` is positive
near `0` and the set `{D < 0}` is an interval, then a nonnegative value of `Δ` is followed only by
nonnegative values; if moreover `D` is positive near infinity, `Δ` changes sign exactly once.  No
probability enters.
-/

set_option autoImplicit false

open MeasureTheory Filter Set

namespace SubsampledGaussian

/-- The data of the crossing lemma. -/
structure CrossingData (Δ D : ℝ → ℝ) : Prop where
  zero : Δ 0 = 0
  tendsto : Tendsto Δ atTop (nhds 0)
  integrable : ∀ s t, 0 ≤ s → s ≤ t → IntervalIntegrable D volume s t
  sub_eq : ∀ s t, 0 ≤ s → s ≤ t → Δ s - Δ t = ∫ x in s..t, D x
  small : ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → 0 < D t
  interval : ∀ r s t, 0 < r → r ≤ s → s ≤ t → D r < 0 → D t < 0 → D s < 0

variable {Δ D : ℝ → ℝ}

theorem CrossingData.exists_neg (h : CrossingData Δ D) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hlt : Δ s < Δ t) : ∃ x, s < x ∧ x < t ∧ D x < 0 := by
  by_contra hcon
  push Not at hcon
  have hne : s ≠ t := by rintro rfl; exact lt_irrefl _ hlt
  have hst' : s < t := lt_of_le_of_ne hst hne
  have h0 : 0 ≤ ∫ x in s..t, D x := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx => hcon x hx.1 hx.2
  have := h.sub_eq s t hs hst
  linarith

theorem CrossingData.exists_pos (h : CrossingData Δ D) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hlt : Δ t < Δ s) : ∃ x, s < x ∧ x < t ∧ 0 < D x := by
  by_contra hcon
  push Not at hcon
  have h0 : ∫ x in s..t, D x ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun x hx => hcon x hx.1 hx.2
  have := h.sub_eq s t hs hst
  linarith

theorem CrossingData.lt_of_pos (h : CrossingData Δ D) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hD : ∀ x, s < x → x < t → 0 < D x) : Δ t < Δ s := by
  have h1 := h.sub_eq s t hs hst.le
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on (h.integrable s t hs hst.le)
    (fun x hx => hD x hx.1 hx.2) hst
  linarith

theorem CrossingData.lt_of_neg (h : CrossingData Δ D) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hD : ∀ x, s < x → x < t → D x < 0) : Δ s < Δ t := by
  have h1 := h.sub_eq s t hs hst.le
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on (h.integrable s t hs hst.le).neg
    (fun x hx => neg_pos.mpr (hD x hx.1 hx.2)) hst
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h2
  linarith

/-- If `Δ` has come back to a nonnegative value at `r`, then `D` was negative before `r`. -/
theorem CrossingData.exists_neg_before (h : CrossingData Δ D) {r : ℝ} (hr : 0 < r)
    (hΔ : 0 ≤ Δ r) : ∃ x, 0 < x ∧ x < r ∧ D x < 0 := by
  obtain ⟨t₀, ht₀, hsm⟩ := h.small
  have hm : 0 < min t₀ r / 2 := by positivity
  have hm1 : min t₀ r / 2 < t₀ := by linarith [min_le_left t₀ r]
  have hm2 : min t₀ r / 2 < r := by linarith [min_le_right t₀ r]
  have h1 : Δ (min t₀ r / 2) < Δ 0 :=
    h.lt_of_pos le_rfl hm fun x hx0 hx1 => hsm x hx0 (hx1.trans hm1)
  rw [h.zero] at h1
  obtain ⟨x, hx0, hx1, hx2⟩ := h.exists_neg hm.le hm2.le (h1.trans_le hΔ)
  exact ⟨x, hm.trans hx0, hx1, hx2⟩

/-- After a nonnegative value, `Δ` stays nonnegative. -/
theorem CrossingData.nonneg_after (h : CrossingData Δ D) {u s : ℝ} (hu : 0 < u) (hΔ : 0 ≤ Δ u)
    (hus : u ≤ s) : 0 ≤ Δ s := by
  by_contra hneg
  push Not at hneg
  obtain ⟨r, hr0, hr1, hr⟩ := h.exists_neg_before hu hΔ
  obtain ⟨x, hx0, hx1, hx⟩ := h.exists_pos hu.le hus (hneg.trans_le hΔ)
  obtain ⟨t, hts, hst⟩ := ((h.tendsto.eventually (lt_mem_nhds hneg)).and
    (eventually_ge_atTop s)).exists
  obtain ⟨y, hy0, hy1, hy⟩ := h.exists_neg (hu.le.trans hus) hst hts
  have := h.interval r x y hr0 (by linarith) (by linarith) hr hy
  linarith

/-- Positivity of `D` at infinity makes `Δ` positive there. -/
theorem CrossingData.pos_of_tail (h : CrossingData Δ D) {t₁ : ℝ}
    (ht : ∀ t, t₁ < t → 0 < D t) {s : ℝ} (hs0 : 0 ≤ s) (hs : t₁ ≤ s) : 0 < Δ s := by
  have h1 : Δ (s + 1) < Δ s :=
    h.lt_of_pos hs0 (by linarith) fun x hx _ => ht x (by linarith)
  have h2 : 0 ≤ Δ (s + 1) := by
    refine le_of_tendsto h.tendsto ?_
    filter_upwards [eventually_gt_atTop (s + 1)] with t hts
    exact (h.lt_of_pos (by linarith) hts fun x hx _ => ht x (by linarith)).le
  linarith

/-- Before a nonpositive value, `Δ` is negative. -/
theorem CrossingData.neg_before (h : CrossingData Δ D) {t₁ : ℝ}
    (ht : ∀ t, t₁ < t → 0 < D t) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hΔ : Δ s ≤ 0) :
    Δ r < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx0, hx1, hx⟩ := h.exists_neg_before hr hcon
  have hpos : 0 < Δ (max s t₁) :=
    h.pos_of_tail ht ((hr.trans hrs).le.trans (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨y, hy0, hy1, hy⟩ := h.exists_neg (hr.trans hrs).le (le_max_left s t₁)
    (hΔ.trans_lt hpos)
  have := h.lt_of_neg hr.le hrs fun z hz0 hz1 =>
    h.interval x z y hx0 (by linarith) (by linarith) hx hy
  linarith

/-- With `D` positive at infinity, `Δ` changes sign exactly once. -/
theorem CrossingData.exists_crossing (h : CrossingData Δ D) {t₁ : ℝ}
    (ht : ∀ t, t₁ < t → 0 < D t) :
    ∃ c, (∀ s, 0 < s → s < c → Δ s < 0) ∧ ∀ s, 0 ≤ s → c < s → 0 < Δ s := by
  set A : Set ℝ := {s | 0 ≤ s ∧ Δ s ≤ 0} with hA
  have hne : A.Nonempty := ⟨0, le_rfl, h.zero.le⟩
  have hbdd : BddAbove A := by
    refine ⟨max 0 t₁, fun s hs => ?_⟩
    by_contra hcon
    push Not at hcon
    have := h.pos_of_tail ht hs.1 ((le_max_right 0 t₁).trans hcon.le)
    linarith [hs.2]
  refine ⟨sSup A, fun s hs0 hs => ?_, fun s hs0 hs => ?_⟩
  · obtain ⟨s', hs', hlt⟩ := exists_lt_of_lt_csSup hne hs
    exact h.neg_before ht hs0 hlt hs'.2
  · by_contra hcon
    push Not at hcon
    exact absurd (le_csSup hbdd ⟨hs0, hcon⟩) (not_le.mpr hs)

end SubsampledGaussian
