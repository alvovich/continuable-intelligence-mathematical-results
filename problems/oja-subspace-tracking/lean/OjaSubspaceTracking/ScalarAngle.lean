import OjaSubspaceTracking.GraphSine

namespace OjaSubspaceTracking

open Set WithLp

noncomputable section

/-- Sine of the angle between the two complex lines with real physical slopes. -/
def slopeAngleSine (w a : ℝ) : ℝ := |w - a| / Real.sqrt ((1 + w ^ 2) * (1 + a ^ 2))

def physicalLine (a : ℝ) : Set (WithLp 2 (ℂ × ℂ)) :=
  range (fun z : ℂ ↦ toLp 2 (z, (a : ℂ) * z))

private theorem line_point_distance_squared (w a : ℝ) (z : ℂ) :
    ‖(toLp 2 ((1 : ℂ), (w : ℂ)) : WithLp 2 (ℂ × ℂ)) -
      toLp 2 (z, (a : ℂ) * z)‖ ^ 2 =
    (1 + a ^ 2) * (z.re - (1 + a * w) / (1 + a ^ 2)) ^ 2 +
      (1 + a ^ 2) * z.im ^ 2 + (w - a) ^ 2 / (1 + a ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖1 - z‖ ^ 2 + ‖(w : ℂ) - (a : ℂ) * z‖ ^ 2 = _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, zero_mul, sub_zero, add_zero]
  have ha : 1 + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

private theorem line_infDist (w a : ℝ) :
    Metric.infDist (toLp 2 ((1 : ℂ), (w : ℂ))) (physicalLine a) =
      |w - a| / Real.sqrt (1 + a ^ 2) := by
  let p : WithLp 2 (ℂ × ℂ) := toLp 2 ((1 : ℂ), (w : ℂ))
  let c : ℝ := (1 + a * w) / (1 + a ^ 2)
  let k : ℝ := |w - a| / Real.sqrt (1 + a ^ 2)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk₂ : k ^ 2 = (w - a) ^ 2 / (1 + a ^ 2) := by
    rw [show k = |w - a| / Real.sqrt (1 + a ^ 2) by rfl, div_pow, sq_abs,
      Real.sq_sqrt (by positivity)]
  have hn : (physicalLine a).Nonempty := range_nonempty _
  change Metric.infDist p (physicalLine a) = k
  apply le_antisymm
  · have hd := Metric.infDist_le_dist_of_mem (x := p) (s := physicalLine a)
      (show toLp 2 ((c : ℂ), (a : ℂ) * (c : ℂ)) ∈ physicalLine a from ⟨c, rfl⟩)
    refine hd.trans ?_
    rw [dist_eq_norm]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hk
    rw [line_point_distance_squared, hk₂]
    simp only [Complex.ofReal_re, Complex.ofReal_im,
      show c - (1 + a * w) / (1 + a ^ 2) = 0 from sub_self _]
    norm_num
  · apply (Metric.le_infDist hn).mpr
    rintro y ⟨z, rfl⟩
    rw [dist_eq_norm]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    rw [line_point_distance_squared, hk₂]
    have hRe : 0 ≤ (1 + a ^ 2) * (z.re - (1 + a * w) / (1 + a ^ 2)) ^ 2 := by positivity
    have hIm : 0 ≤ (1 + a ^ 2) * z.im ^ 2 := by positivity
    linarith

/-- The physical sine formula is the normalized distance of its nonzero line generator. -/
theorem normalized_distance_eq_slopeAngleSine (w a : ℝ) :
    Metric.infDist (toLp 2 ((1 : ℂ), (w : ℂ))) (physicalLine a) /
      ‖(toLp 2 ((1 : ℂ), (w : ℂ)) : WithLp 2 (ℂ × ℂ))‖ = slopeAngleSine w a := by
  rw [line_infDist, slopeAngleSine]
  have hn₂ := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 ((1 : ℂ), (w : ℂ)))
  change ‖(toLp 2 ((1 : ℂ), (w : ℂ)) : WithLp 2 (ℂ × ℂ))‖ ^ 2 =
    ‖(1 : ℂ)‖ ^ 2 + ‖(w : ℂ)‖ ^ 2 at hn₂
  rw [norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn₂
  have hn := congrArg Real.sqrt hn₂
  rw [Real.sqrt_sq (norm_nonneg _)] at hn
  rw [hn, Real.sqrt_mul (by positivity), div_div, mul_comm]

private theorem infDist_smul_physicalLine (a : ℝ) (μ : ℂ) (hμ : μ ≠ 0)
    (x : WithLp 2 (ℂ × ℂ)) :
    Metric.infDist (μ • x) (physicalLine a) = ‖μ‖ * Metric.infDist x (physicalLine a) := by
  have hne : (physicalLine a).Nonempty := range_nonempty _
  have hm : ∀ z : WithLp 2 (ℂ × ℂ), z ∈ physicalLine a → μ • z ∈ physicalLine a := by
    rintro _ ⟨u, rfl⟩
    refine ⟨μ * u, ?_⟩
    apply (WithLp.equiv _ _).injective
    change (μ * u, (a : ℂ) * (μ * u)) = (μ * u, μ * ((a : ℂ) * u))
    congr 1
    ring
  have hmi : ∀ z : WithLp 2 (ℂ × ℂ), z ∈ physicalLine a → μ⁻¹ • z ∈ physicalLine a := by
    rintro _ ⟨u, rfl⟩
    refine ⟨μ⁻¹ * u, ?_⟩
    apply (WithLp.equiv _ _).injective
    change (μ⁻¹ * u, (a : ℂ) * (μ⁻¹ * u)) = (μ⁻¹ * u, μ⁻¹ * ((a : ℂ) * u))
    congr 1
    ring
  apply le_antisymm
  · have hn := norm_pos_iff.mpr hμ
    rw [mul_comm]
    apply (div_le_iff₀ hn).mp
    apply (Metric.le_infDist hne).mpr
    intro y hy
    apply (div_le_iff₀ hn).mpr
    have h := Metric.infDist_le_dist_of_mem (x := μ • x) (hm y hy)
    rw [dist_eq_norm, ← smul_sub, norm_smul, mul_comm] at h
    simpa only [dist_eq_norm] using h
  · apply (Metric.le_infDist hne).mpr
    intro y hy
    calc
      _ ≤ ‖μ‖ * (dist x (μ⁻¹ • y)) :=
        mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (hmi y hy)) (norm_nonneg _)
      _ = dist (μ • x) y := by
        rw [dist_eq_norm, ← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hμ,
          one_smul, dist_eq_norm]

/-- The exact angle between the two physical lines, in the same notion of distance as Theorem 1
of the note. -/
theorem physical_line_directed_sine (w a : ℝ) :
    directedPlaneSine (physicalLine w) (physicalLine a) = slopeAngleSine w a := by
  let x : WithLp 2 (ℂ × ℂ) := toLp 2 ((1 : ℂ), (w : ℂ))
  have hmem : x ∈ physicalLine w := ⟨1, by simp [x]⟩
  have hne : x ≠ 0 := by
    intro h
    have hz := congrArg WithLp.fst h
    change (1 : ℂ) = 0 at hz
    exact one_ne_zero hz
  let S := {v : ℝ | ∃ y ∈ physicalLine w, y ≠ 0 ∧ v = Metric.infDist y (physicalLine a) / ‖y‖}
  have hS : S = {slopeAngleSine w a} := by
    ext v
    constructor
    · rintro ⟨_, ⟨μ, rfl⟩, h, rfl⟩
      have hfac : (toLp 2 (μ, (w : ℂ) * μ) : WithLp 2 (ℂ × ℂ)) = μ • x := by
        apply (WithLp.equiv _ _).injective
        change (μ, (w : ℂ) * μ) = (μ * 1, μ * (w : ℂ))
        simp only [mul_one, mul_comm]
      have hμ : μ ≠ 0 := fun he ↦ h (by simp [he])
      rw [Set.mem_singleton_iff]
      change Metric.infDist (toLp 2 (μ, (w : ℂ) * μ)) (physicalLine a) /
        ‖(toLp 2 (μ, (w : ℂ) * μ) : WithLp 2 (ℂ × ℂ))‖ = _
      rw [hfac, infDist_smul_physicalLine a μ hμ, norm_smul,
        mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hμ)]
      exact normalized_distance_eq_slopeAngleSine w a
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      exact ⟨x, hmem, hne, hv.trans (normalized_distance_eq_slopeAngleSine w a).symm⟩
  change sSup S = _
  rw [hS, csSup_singleton]

end

end OjaSubspaceTracking
