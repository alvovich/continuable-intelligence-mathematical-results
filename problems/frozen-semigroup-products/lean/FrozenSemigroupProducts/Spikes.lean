import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace FrozenSemigroupProducts

abbrev Circle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 8

lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

lemma radius_le (n : ℕ) : radius n ≤ 1 / 8 := by
  unfold radius
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

def frequency (n : ℕ) : ℕ := n + 1

lemma frequency_pos (n : ℕ) : 0 < (frequency n : ℝ) := by
  unfold frequency
  positivity

noncomputable def height (n : ℕ) : ℝ := frequency n / radius n

lemma height_nonneg (n : ℕ) : 0 ≤ height n := by
  unfold height
  exact div_nonneg (frequency_pos n).le (radius_pos n).le

/-- A continuous bump with a central plateau and linear shoulders. -/
noncomputable def bump (n : ℕ) (x : Circle) : ℝ :=
  height n * max 0 (min 1 (2 - 2 * ‖frequency n • x‖ / radius n))

lemma continuous_bump (n : ℕ) : Continuous (bump n) := by
  unfold bump
  fun_prop

lemma bump_nonneg (n : ℕ) (x : Circle) : 0 ≤ bump n x :=
  mul_nonneg (height_nonneg n) (le_max_left _ _)

lemma bump_eq_zero (n : ℕ) (x : Circle) (h : radius n ≤ ‖frequency n • x‖) :
    bump n x = 0 := by
  have hd : 2 ≤ 2 * ‖frequency n • x‖ / radius n := (le_div_iff₀ (radius_pos n)).mpr (by linarith)
  have hmin : min 1 (2 - 2 * ‖frequency n • x‖ / radius n) ≤ 0 :=
    (min_le_right _ _).trans (by linarith)
  rw [bump, max_eq_left hmin, mul_zero]

lemma bump_eq_height (n : ℕ) (x : Circle) (h : ‖frequency n • x‖ ≤ radius n / 2) :
    bump n x = height n := by
  have hd : 2 * ‖frequency n • x‖ / radius n ≤ 1 :=
    (div_le_iff₀ (radius_pos n)).mpr (by linarith)
  have hone : 1 ≤ 2 - 2 * ‖frequency n • x‖ / radius n := by linarith
  rw [bump, min_eq_left hone, max_eq_right zero_le_one, mul_one]

lemma frequency_surjective (n : ℕ) : Function.Surjective (fun x : Circle => frequency n • x) := by
  intro x
  obtain ⟨r⟩ := x
  refine ⟨((r / frequency n : ℝ) : Circle), ?_⟩
  change frequency n • ((r / frequency n : ℝ) : Circle) = (r : Circle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (frequency_pos n).ne']

lemma frequency_measurePreserving (n : ℕ) :
    MeasurePreserving (fun x : Circle => frequency n • x) volume volume := by
  let f : Circle →+ Circle := nsmulAddMonoidHom (frequency n)
  change MeasurePreserving f volume volume
  have hf : Continuous (fun x : Circle => frequency n • x) := by fun_prop
  exact f.measurePreserving hf (frequency_surjective n) rfl

def supportBound (n : ℕ) : Set Circle :=
  (fun x : Circle => frequency n • x) ⁻¹' Metric.closedBall 0 (radius n)

lemma measure_supportBound (n : ℕ) :
    volume (supportBound n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 4) := by
  rw [supportBound, (frequency_measurePreserving n).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, AddCircle.volume_closedBall]
  apply ENNReal.ofReal_le_ofReal
  exact (min_le_right _ _).trans_eq (by unfold radius; ring)

lemma ae_eventually_bump_zero : ∀ᵐ x : Circle ∂volume, ∀ᶠ n in atTop, bump n x = 0 := by
  have hsum : (∑' n, volume (supportBound n)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum measure_supportBound).trans_lt ?_
    have h : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n / 4) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn
  apply bump_eq_zero
  exact (lt_of_not_ge (by simpa [supportBound, Metric.mem_closedBall, dist_zero_right] using hn)).le

noncomputable def rate (x : Circle) : ℝ := ∑' n, bump n x

noncomputable def minorant (N : ℕ) (x : Circle) : ℝ := ∑ n ∈ Finset.range N, bump n x

lemma rate_nonneg (x : Circle) : 0 ≤ rate x := tsum_nonneg (fun n => bump_nonneg n x)

lemma measurable_rate : Measurable rate := Measurable.tsum (fun n => (continuous_bump n).measurable)

lemma continuous_minorant (N : ℕ) : Continuous (minorant N) := by
  unfold minorant
  exact continuous_finsetSum _ (fun n _ => continuous_bump n)

lemma ae_summable_bumps : ∀ᵐ x : Circle ∂volume, Summable (fun n => bump n x) := by
  filter_upwards [ae_eventually_bump_zero] with x hx
  obtain ⟨M, hM⟩ := eventually_atTop.1 hx
  exact summable_of_ne_finset_zero (s := Finset.range M) fun n hn =>
    hM n (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn))

lemma minorant_mono (x : Circle) : Monotone (fun N => minorant N x) := by
  intro M N h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun n _ _ => bump_nonneg n x)

lemma ae_tendsto_minorant_rate : ∀ᵐ x : Circle ∂volume,
    Tendsto (fun N => minorant N x) atTop (𝓝 (rate x)) := by
  filter_upwards [ae_summable_bumps] with x hx
  exact hx.hasSum.tendsto_sum_nat

lemma ae_minorant_le_rate (N : ℕ) : ∀ᵐ x : Circle ∂volume, minorant N x ≤ rate x := by
  filter_upwards [ae_summable_bumps] with x hx
  exact hx.sum_le_tsum _ (fun n _ => bump_nonneg n x)

/-- The affine lift of a translated bump is continuous in time. -/
lemma continuous_translated_bump (n : ℕ) (x : Circle) :
    Continuous (fun t : ℝ => bump n (x - (t : Circle))) :=
  (continuous_bump n).comp (continuous_const.sub (AddCircle.continuous_mk' 1))

lemma plateau (n : ℕ) (q t : ℝ) (m : ℤ)
    (ht : |t - (q + (m : ℝ) / frequency n)| ≤ radius n / (2 * frequency n)) :
    bump n ((q : Circle) - (t : Circle)) = height n := by
  let k : ℝ := frequency n
  have hk : 0 < k := frequency_pos n
  have hb : |k * (q - t) + m| ≤ radius n / 2 := by
    have he : k * (q - t) + m = -k * (t - (q + (m : ℝ) / k)) := by
      field_simp [hk.ne']
      ring
    rw [he, abs_mul, abs_neg, abs_of_pos hk]
    have hh := mul_le_mul_of_nonneg_left ht hk.le
    change k * |t - (q + (m : ℝ) / k)| ≤ k * (radius n / (2 * k)) at hh
    calc
      k * |t - (q + (m : ℝ) / k)| ≤ k * (radius n / (2 * k)) := hh
      _ = radius n / 2 := by field_simp [hk.ne']
  have hc : ((m : ℝ) : Circle) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m, by simp⟩
  have hh : (↑(k * (q - t) + m) : Circle) = frequency n • ((q : Circle) - (t : Circle)) := by
    rw [AddCircle.coe_add, hc, add_zero, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul]
    rw [nsmul_eq_mul]
  apply bump_eq_height
  rw [← hh, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr ?_]
  · exact hb
  · have hr := radius_le n
    norm_num
    linarith

/-- Each sufficiently frequent bump has a full plateau in a given time interval. -/
lemma integral_bump_ge_one (n : ℕ) (x : Circle) {s t : ℝ}
    (hf : 2 ≤ (frequency n : ℝ) * (t - s)) :
    1 ≤ ∫ u in s..t, bump n (x - (u : Circle)) := by
  obtain ⟨q⟩ := x
  change 1 ≤ ∫ u in s..t, bump n ((q : Circle) - (u : Circle))
  let k : ℝ := frequency n
  have hk : 0 < k := frequency_pos n
  let δ := radius n / (2 * k)
  let j : ℤ := ⌊k * (s + δ - q)⌋ + 1
  let z := q + (j : ℝ) / k
  have hδ : 0 < δ := div_pos (radius_pos n) (by positivity)
  have hlo : s + δ ≤ z := by
    have h : k * (s + δ - q) ≤ (j : ℝ) := by
      simpa [j] using (Int.lt_floor_add_one (k * (s + δ - q))).le
    dsimp [z]
    linarith [(le_div_iff₀ hk).mpr (show (s + δ - q) * k ≤ (j : ℝ) by linarith)]
  have hhi : z ≤ s + δ + 1 / k := by
    have h : (j : ℝ) ≤ k * (s + δ - q) + 1 := by
      simpa [j] using add_le_add_right (Int.floor_le (k * (s + δ - q))) (1 : ℝ)
    have h' : (j : ℝ) / k ≤ s + δ - q + 1 / k := by
      apply (div_le_iff₀ hk).mpr
      rw [add_mul, div_mul_cancel₀ _ hk.ne']
      linarith
    dsimp [z]
    linarith
  have hwidth : 2 * δ + 1 / k ≤ t - s := by
    have hr := radius_le n
    have he : 2 * δ + 1 / k = (radius n + 1) / k := by
      dsimp [δ]
      ring
    rw [he]
    exact (div_le_iff₀ hk).mpr (by change 2 ≤ k * (t - s) at hf; linarith)
  have hz1 : s ≤ z - δ := by linarith
  have hz2 : z - δ ≤ z + δ := by linarith
  have hz3 : z + δ ≤ t := by linarith
  have hc : Continuous (fun u : ℝ => bump n ((q : Circle) - (u : Circle))) :=
    continuous_translated_bump n _
  calc
    1 = ∫ _ in (z - δ)..(z + δ), height n := by
      rw [intervalIntegral.integral_const]
      change 1 = ((z + δ) - (z - δ)) * (k / radius n)
      dsimp [δ]
      field_simp [(radius_pos n).ne', hk.ne']
      ring
    _ = ∫ u in (z - δ)..(z + δ), bump n ((q : Circle) - (u : Circle)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hz2] at hu
      exact (plateau n q u j (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)).symm
    _ ≤ ∫ u in s..t, bump n ((q : Circle) - (u : Circle)) :=
      intervalIntegral.integral_mono_interval hz1 hz2 hz3
        (Filter.Eventually.of_forall fun u => bump_nonneg n ((q : Circle) - (u : Circle)))
        (hc.intervalIntegrable s t)


/-- Any prescribed mass is certified by finitely many continuous bumps uniformly in the shift. -/
lemma exists_uniform_integral_minorant {s t : ℝ} (hst : s < t) (M : ℝ) :
    ∃ N : ℕ, ∀ x : Circle, M ≤ ∫ u in s..t, minorant N (x - (u : Circle)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (t - s))
  obtain ⟨L, hL⟩ := exists_nat_gt M
  refine ⟨K + L, fun x => ?_⟩
  have hcont (n : ℕ) := continuous_translated_bump n x
  have hpos (n : ℕ) : 0 ≤ ∫ u in s..t, bump n (x - (u : Circle)) :=
    intervalIntegral.integral_nonneg_of_forall hst.le fun u => bump_nonneg n _
  have hfreq (n : ℕ) (hn : K ≤ n) : 2 ≤ (frequency n : ℝ) * (t - s) := by
    have hKN : (K : ℝ) ≤ (frequency n : ℝ) := by exact_mod_cast (by omega : K ≤ n + 1)
    exact ((div_lt_iff₀ (sub_pos.mpr hst)).mp hK).le.trans
      (mul_le_mul_of_nonneg_right hKN (sub_nonneg.mpr hst.le))
  unfold minorant
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont n).intervalIntegrable s t)]
  calc
    M ≤ (L : ℝ) := hL.le
    _ = ∑ _n ∈ Finset.Ico K (K + L), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ Finset.Ico K (K + L), ∫ u in s..t, bump n (x - (u : Circle)) := by
      exact Finset.sum_le_sum fun n hn =>
        integral_bump_ge_one n x (hfreq n (Finset.mem_Ico.mp hn).1)
    _ ≤ ∑ n ∈ Finset.range (K + L), ∫ u in s..t, bump n (x - (u : Circle)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hpos n)
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2

/-- The rate has infinite extended integral along every nontrivial time interval. -/
private theorem lintegral_rate_eq_top_of_le_one {s t : ℝ} (hst : s < t)
    (hlen : t ≤ s + 1) (x : Circle) :
    (∫⁻ u in Set.Ioc s t, ENNReal.ofReal (rate (x - (u : Circle)))) = ∞ := by
  apply top_unique
  refine ENNReal.le_of_forall_pos_nnreal_lt ?_
  intro M _ _
  obtain ⟨N, hN⟩ := exists_uniform_integral_minorant hst (M : ℝ)
  have hcont : Continuous (fun u : ℝ => minorant N (x - (u : Circle))) :=
    (continuous_minorant N).comp (continuous_const.sub (AddCircle.continuous_mk' 1))
  have hnonneg (u : ℝ) : 0 ≤ minorant N (x - (u : Circle)) :=
    Finset.sum_nonneg fun n _ => bump_nonneg n _
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc s t),
      minorant N (x - (u : Circle)) ≤ rate (x - (u : Circle)) := by
    have he := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae
      (ae_minorant_le_rate N)
    have hneg : MeasurePreserving (fun z : Circle => -z) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    have hf := hneg.quasiMeasurePreserving.ae he
    have hg := (AddCircle.measurePreserving_mk (1 : ℝ) s).quasiMeasurePreserving.ae hf
    have hsub : Set.Ioc s t ⊆ Set.Ioc s (s + 1) := Set.Ioc_subset_Ioc_right hlen
    have hh := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hsub (le_rfl : (volume : Measure ℝ) ≤ volume))).ae_le
    filter_upwards [hh hg] with u hu
    simpa [sub_eq_add_neg] using hu
  have hfi := (hcont.intervalIntegrable (μ := volume) s t).1
  calc
    (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := by simp
    _ ≤ ENNReal.ofReal (∫ u in s..t, minorant N (x - (u : Circle))) :=
      ENNReal.ofReal_le_ofReal (hN x)
    _ = ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (minorant N (x - (u : Circle))) := by
      rw [intervalIntegral.integral_of_le hst.le,
        ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hnonneg)]
    _ ≤ _ := lintegral_mono_ae (hle.mono fun u hu => ENNReal.ofReal_le_ofReal hu)

theorem lintegral_rate_eq_top {s t : ℝ} (hst : s < t) (x : Circle) :
    (∫⁻ u in Set.Ioc s t, ENNReal.ofReal (rate (x - (u : Circle)))) = ∞ := by
  apply top_unique
  rw [← lintegral_rate_eq_top_of_le_one (lt_min hst (by linarith : s < s + 1))
    (min_le_right t (s + 1)) x]
  exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (min_le_left _ _))

end FrozenSemigroupProducts
