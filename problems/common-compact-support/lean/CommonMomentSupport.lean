import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Common compact support of scalar operator moments

A nonmeagre family of compactly supported scalar representing measures forces one compact
interval for all scalar representing measures of the operator sequence.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace CommonMomentSupport

section UniformBound

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A nonmeagre collection of local exponential bounds gives one uniform bound for continuous
nonnegative quadratic forms. The prefactor and radius are independent of the vector and index. -/
theorem uniform_even_bound_of_nonmeagre (q : ℕ → H → ℝ)
    (hcont : ∀ n, Continuous (q n)) (hnonneg : ∀ n x, 0 ≤ q n x)
    (hpara : ∀ n x y, q n (x + y) + q n (x - y) = 2 * q n x + 2 * q n y)
    (hhom : ∀ n (c : ℝ) x, q n (c • x) = c ^ 2 * q n x)
    (S : Set H) (hS : ¬ IsMeagre S)
    (hlocal : ∀ x ∈ S, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ n, q n x ≤ C * R ^ (2 * n)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ n x, q n x ≤ C * ‖x‖ ^ 2 * R ^ (2 * n) := by
  let A (m : ℕ) : Set H := ⋂ n : ℕ, {x | q n x ≤ (m + 1 : ℝ) * (m + 1 : ℝ) ^ (2 * n)}
  have hclosed (m : ℕ) : IsClosed (A m) :=
    isClosed_iInter fun n => isClosed_le (hcont n) continuous_const
  have hcover : S ⊆ ⋃ m, A m := by
    intro x hx
    obtain ⟨C, R, hC, hR, hbound⟩ := hlocal x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (max C R)
    have hm' : max C R ≤ (m + 1 : ℝ) := by linarith
    refine mem_iUnion.mpr ⟨m, mem_iInter.mpr fun n => (hbound n).trans ?_⟩
    exact mul_le_mul ((le_max_left _ _).trans hm') (pow_le_pow_left₀ hR
      ((le_max_right _ _).trans hm') _) (pow_nonneg hR _) (by positivity)
  have hinterior : ∃ m, (interior (A m)).Nonempty := by
    by_contra! hempty
    apply hS
    refine (isMeagre_iUnion fun m => ?_).mono hcover
    exact ((hclosed m).isNowhereDense_iff.mpr (hempty m)).isMeagre
  obtain ⟨m, x₀, hx₀⟩ := hinterior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have small_bound (n : ℕ) (y : H) (hy : ‖y‖ < r) :
      q n y ≤ (m + 1 : ℝ) * (m + 1 : ℝ) ^ (2 * n) := by
    have hadd : x₀ + y ∈ Metric.ball x₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hy
    have hsub : x₀ - y ∈ Metric.ball x₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left] using hy
    have hp := mem_iInter.mp (interior_subset (hball hadd)) n
    have hm := mem_iInter.mp (interior_subset (hball hsub)) n
    change q n (x₀ + y) ≤ _ at hp
    change q n (x₀ - y) ≤ _ at hm
    linarith [hpara n x₀ y, hnonneg n x₀]
  refine ⟨(m + 1 : ℝ) * (2 / r) ^ 2, m + 1, by positivity, by positivity, ?_⟩
  intro n x
  by_cases hx : x = 0
  · subst x
    have hz := hhom n 0 (0 : H)
    simp at hz
    simp [hz]
  have hxnorm := norm_pos_iff.mpr hx
  let c : ℝ := r / (2 * ‖x‖)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcnorm : c * ‖x‖ = r / 2 := by
    dsimp [c]
    field_simp
  have hy : ‖c • x‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcnorm]
    linarith
  have h := small_bound n (c • x) hy
  rw [hhom] at h
  have hscale : c ^ 2 * ((m + 1 : ℝ) * (2 / r) ^ 2 * ‖x‖ ^ 2 *
      (m + 1 : ℝ) ^ (2 * n)) = (m + 1 : ℝ) * (m + 1 : ℝ) ^ (2 * n) := by
    calc
      _ = (m + 1 : ℝ) * (2 / r) ^ 2 * (c * ‖x‖) ^ 2 * (m + 1 : ℝ) ^ (2 * n) := by ring
      _ = _ := by rw [hcnorm]; field_simp
  exact le_of_mul_le_mul_left (hscale ▸ h) (sq_pos_of_pos hc)

end UniformBound


section ScalarMeasures

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private theorem even_pow_eq_abs_pow (t : ℝ) (n : ℕ) :
    t ^ (2 * n) = |t| ^ (2 * n) := by
  rw [pow_mul, pow_mul, sq_abs]

/-- A finite positive measure with exponentially bounded even moments is supported on the
closed interval specified by the exponential radius. -/
theorem support_subset_of_even_moment_bound (C R : ℝ) (hR : 0 ≤ R)
    (hint : ∀ n : ℕ, Integrable (fun t : ℝ => t ^ (2 * n)) μ)
    (hbound : ∀ n : ℕ, ∫ t, t ^ (2 * n) ∂μ ≤ C * R ^ (2 * n)) :
    μ.support ⊆ Icc (-R) R := by
  intro t ht
  by_contra hout
  have htR : R < |t| := by
    by_contra! h
    exact hout (abs_le.mp h)
  obtain ⟨s, hRs, hst⟩ := exists_between htR
  have hs : 0 < s := hR.trans_lt hRs
  let U : Set ℝ := {x | s < |x|}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_abs
  have htU : t ∈ U := hst
  have hμpos : 0 < μ U := (Measure.mem_support_iff_forall _).mp ht U (hU.mem_nhds htU)
  have hrealpos : 0 < μ.real U :=
    ENNReal.toReal_pos hμpos.ne' (measure_ne_top μ U)
  have htail (n : ℕ) : μ.real U ≤ C * (R / s) ^ (2 * n) := by
    have hmono : ∫ x, U.indicator (fun _ => s ^ (2 * n)) x ∂μ ≤
        ∫ x, x ^ (2 * n) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hint n)
        (ae_of_all _ fun x => ?_)
      · exact indicator_nonneg (fun _ _ => pow_nonneg hs.le _) x
      · by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]
          change s ^ (2 * n) ≤ x ^ (2 * n)
          rw [even_pow_eq_abs_pow x]
          exact pow_le_pow_left₀ hs.le (le_of_lt hx) _
        · rw [indicator_of_notMem hx]
          change 0 ≤ x ^ (2 * n)
          rw [even_pow_eq_abs_pow x]
          positivity
    rw [integral_indicator_const _ hU.measurableSet, smul_eq_mul] at hmono
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs _)]
    exact (by simpa [mul_comm] using hmono : μ.real U * s ^ (2 * n) ≤ _).trans (hbound n)
  have hlim : Tendsto (fun n : ℕ => C * (R / s) ^ (2 * n)) atTop (𝓝 0) := by
    have hbase : 0 ≤ R / s := div_nonneg hR hs.le
    have hlt : R / s < 1 := (div_lt_one hs).mpr hRs
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (pow_nonneg hbase 2) (pow_lt_one₀ hbase hlt (by decide : (2 : ℕ) ≠ 0))
    simpa [pow_mul] using hpow.const_mul C
  exact hrealpos.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim htail)

/-- Compact support gives an even-moment bound with the total mass as prefactor. -/
private theorem even_moment_bound_of_support (R : ℝ)
    (hsupp : μ.support ⊆ Icc (-R) R) (n : ℕ) :
    ∫ t, t ^ (2 * n) ∂μ ≤ μ.real univ * R ^ (2 * n) := by
  have hae : ∀ᵐ t ∂μ, |t| ≤ R := by
    filter_upwards [μ.support_mem_ae] with t ht
    exact abs_le.mpr (hsupp ht)
  have hmono : ∫ t, t ^ (2 * n) ∂μ ≤ ∫ _ : ℝ, R ^ (2 * n) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_) (integrable_const _)
      (hae.mono fun t ht => ?_)
    · change 0 ≤ t ^ (2 * n)
      rw [even_pow_eq_abs_pow t]
      positivity
    · change t ^ (2 * n) ≤ R ^ (2 * n)
      rw [even_pow_eq_abs_pow t]
      exact pow_le_pow_left₀ (abs_nonneg t) ht _
  simpa [integral_const, smul_eq_mul] using hmono

end ScalarMeasures

section OperatorMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each finite positive scalar measure represents all diagonal moments, starting at order zero.
The real part of the diagonal pairing equals the pairing itself for self-adjoint operators. -/
def RepresentsScalarMoments (T : ℕ → H →L[ℂ] H) (x : H) (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, Integrable (fun t : ℝ => t ^ n) μ ∧
    (∫ t, t ^ n ∂μ : ℝ) = (inner ℂ (T n x) x).re

theorem all_representing_measures_supported (T : ℕ → H →L[ℂ] H) (μ : H → Measure ℝ)
    [∀ x, IsFiniteMeasure (μ x)] (hrep : ∀ x, RepresentsScalarMoments T x (μ x))
    (S : Set H) (hS : ¬ IsMeagre S) (hcompact : ∀ x ∈ S, IsCompact (μ x).support) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : H) (ν : Measure ℝ) [IsFiniteMeasure ν],
      RepresentsScalarMoments T x ν → ν.support ⊆ Icc (-R) R := by
  let q (n : ℕ) (x : H) : ℝ := (inner ℂ (T (2 * n) x) x).re
  have hcont (n : ℕ) : Continuous (q n) :=
    Complex.continuous_re.comp ((T (2 * n)).continuous.inner continuous_id)
  have hnonneg (n : ℕ) (x : H) : 0 ≤ q n x := by
    change 0 ≤ (inner ℂ (T (2 * n) x) x).re
    rw [← (hrep x (2 * n)).2]
    refine integral_nonneg fun t => ?_
    rw [even_pow_eq_abs_pow]
    positivity
  have hpara (n : ℕ) (x y : H) :
      q n (x + y) + q n (x - y) = 2 * q n x + 2 * q n y := by
    simp only [q, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_re, Complex.sub_re]
    ring
  have hhom (n : ℕ) (c : ℝ) (x : H) : q n (c • x) = c ^ 2 * q n x := by
    change (inner ℂ ((T (2 * n)).restrictScalars ℝ (c • x)) (c • x)).re = _
    rw [map_smul]
    change (inner ℂ (c • T (2 * n) x) (c • x)).re = _
    rw [← algebraMap_smul ℂ c (T (2 * n) x), ← algebraMap_smul ℂ c x]
    change (inner ℂ ((c : ℂ) • T (2 * n) x) ((c : ℂ) • x)).re = _
    have hstar : starRingEnd ℂ (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    simp only [q, inner_smul_left, inner_smul_right, hstar, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hlocal (x : H) (hx : x ∈ S) :
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ n, q n x ≤ C * R ^ (2 * n) := by
    obtain ⟨r, hball⟩ := (hcompact x hx).isBounded.subset_ball (0 : ℝ)
    refine ⟨(μ x).real univ, max r 0, measureReal_nonneg, le_max_right _ _, ?_⟩
    intro n
    change (inner ℂ (T (2 * n) x) x).re ≤ _
    rw [← (hrep x (2 * n)).2]
    apply even_moment_bound_of_support _ _ _ n
    intro t ht
    have ht' := hball ht
    have habs : |t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht'
    exact abs_le.mp (habs.le.trans (le_max_left _ _))
  obtain ⟨C, R, _, hR, hbound⟩ :=
    uniform_even_bound_of_nonmeagre q hcont hnonneg hpara hhom S hS hlocal
  refine ⟨R, hR, fun x ν _ hν => support_subset_of_even_moment_bound ν
    (C * ‖x‖ ^ 2) R hR.le (fun n => (hν (2 * n)).1) ?_⟩
  intro n
  rw [(hν (2 * n)).2]
  exact hbound n x

/-- When all vectors have positive finite scalar representing measures, compact support on a
nonmeagre set of vectors forces common compact support for the same measures at every vector. -/
theorem common_support_of_nonmeagre (T : ℕ → H →L[ℂ] H) (μ : H → Measure ℝ)
    [∀ x, IsFiniteMeasure (μ x)] (hrep : ∀ x, RepresentsScalarMoments T x (μ x))
    (S : Set H) (hS : ¬ IsMeagre S) (hcompact : ∀ x ∈ S, IsCompact (μ x).support) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, (μ x).support ⊆ Icc (-R) R := by
  obtain ⟨R, hR, support⟩ := all_representing_measures_supported T μ hrep S hS hcompact
  exact ⟨R, hR, fun x => support x (μ x) (hrep x)⟩

variable [CompleteSpace H]

/-- Vectorwise compact supports of all scalar representing measures lie in one compact
interval. -/
theorem common_support (T : ℕ → H →L[ℂ] H) (μ : H → Measure ℝ)
    [∀ x, IsFiniteMeasure (μ x)] (hrep : ∀ x, RepresentsScalarMoments T x (μ x))
    (hcompact : ∀ x, IsCompact (μ x).support) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, (μ x).support ⊆ Icc (-R) R :=
  common_support_of_nonmeagre T μ hrep univ
    (not_isMeagre_of_isGδ_of_dense IsGδ.univ dense_univ) (fun x _ => hcompact x)

/-- For a self-adjoint sequence, the real-valued formulation of the moments is equivalent to
the complex inner-product formulation. -/
theorem representsScalarMoments_iff_complex (T : ℕ → H →L[ℂ] H)
    (hself : ∀ n, IsSelfAdjoint (T n)) (x : H) (μ : Measure ℝ) :
    RepresentsScalarMoments T x μ ↔
      ∀ n : ℕ, Integrable (fun t : ℝ => t ^ n) μ ∧
        ((∫ t, t ^ n ∂μ : ℝ) : ℂ) = inner ℂ (T n x) x := by
  constructor
  · intro h n
    have hreal : (↑(inner ℂ (T n x) x).re : ℂ) = inner ℂ (T n x) x := by
      apply Complex.conj_eq_iff_re.mp
      calc
        star (inner ℂ (T n x) x) = inner ℂ x (T n x) := inner_conj_symm x (T n x)
        _ = inner ℂ (T n x) x := by
          rw [← (T n).adjoint_inner_right, (ContinuousLinearMap.isSelfAdjoint_iff'.mp (hself n))]
    exact ⟨(h n).1, (congrArg Complex.ofReal (h n).2).trans hreal⟩
  · intro h n
    exact ⟨(h n).1, by simpa using congrArg Complex.re (h n).2⟩

/-- If each vector has a finite compactly supported measure representing its diagonal moments,
one compact interval works for every vector, with the original complex moment equalities. -/
theorem exists_common_compact_interval (T : ℕ → H →L[ℂ] H)
    (hself : ∀ n, IsSelfAdjoint (T n))
    (hlocal : ∀ x : H, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ IsCompact μ.support ∧
      ∀ n : ℕ, Integrable (fun t : ℝ => t ^ n) μ ∧
        ((∫ t, t ^ n ∂μ : ℝ) : ℂ) = inner ℂ (T n x) x) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : H, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      μ.support ⊆ Icc (-R) R ∧ ∀ n : ℕ, Integrable (fun t : ℝ => t ^ n) μ ∧
        ((∫ t, t ^ n ∂μ : ℝ) : ℂ) = inner ℂ (T n x) x := by
  classical
  choose μ hμ using hlocal
  let (x : H) : IsFiniteMeasure (μ x) := (hμ x).1
  have hrep (x : H) : RepresentsScalarMoments T x (μ x) :=
    (representsScalarMoments_iff_complex T hself x (μ x)).mpr (hμ x).2.2
  obtain ⟨R, hR, hsupp⟩ := common_support T μ hrep fun x => (hμ x).2.1
  exact ⟨R, hR, fun x => ⟨μ x, (hμ x).1, hsupp x, (hμ x).2.2⟩⟩

theorem common_support_of_nonmeagre_complex (T : ℕ → H →L[ℂ] H)
    (hself : ∀ n, IsSelfAdjoint (T n)) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (hrep : ∀ (x : H) (n : ℕ), Integrable (fun t : ℝ => t ^ n) (μ x) ∧
      ((∫ t, t ^ n ∂(μ x) : ℝ) : ℂ) = inner ℂ (T n x) x)
    (S : Set H) (hS : ¬ IsMeagre S) (hcompact : ∀ x ∈ S, IsCompact (μ x).support) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, (μ x).support ⊆ Icc (-R) R :=
  common_support_of_nonmeagre T μ
    (fun x => (representsScalarMoments_iff_complex T hself x (μ x)).mpr (hrep x)) S hS hcompact

end OperatorMoments

end CommonMomentSupport
