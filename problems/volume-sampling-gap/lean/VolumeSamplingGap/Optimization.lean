import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VolumeSamplingGap

/-- The proposed worst value of the largest reciprocal error on the orbit. -/
noncomputable def threshold (q : ℝ) : ℝ :=
  (q + 1) / 4 * (3 - √((5 * q + 2) / (q + 2)))

def coefficientA (q s : ℝ) : ℝ := q * (q + 1 - s)
def coefficientB (q s : ℝ) : ℝ := q * (1 - s)
def coefficientC (q s : ℝ) : ℝ := (q + 2) * s - (q + 1)

noncomputable def balancedSquare (q : ℝ) : ℝ :=
  coefficientC q (threshold q) / q ^ 2

noncomputable def unmatchedSquare (q : ℝ) : ℝ :=
  coefficientC q (threshold q) / coefficientA q (threshold q)

theorem threshold_lt_half {q : ℝ} (hq : 0 < q) :
    threshold q < (q + 1) / 2 := by
  have hr : 1 < (5 * q + 2) / (q + 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hroot : 1 < √((5 * q + 2) / (q + 2)) := by
    simpa using Real.sqrt_lt_sqrt (show 0 ≤ (1 : ℝ) by norm_num) hr
  unfold threshold
  nlinarith

theorem threshold_equation {q : ℝ} (hq : 0 < q) :
    coefficientC q (threshold q) * (4 * (q + 1 - threshold q) + q) =
      q ^ 2 * (q + 1 - threshold q) := by
  have hr := Real.sq_sqrt (show 0 ≤ (5 * q + 2) / (q + 2) by positivity)
  have hdenom : q + 2 ≠ 0 := by positivity
  have hroot : √((5 * q + 2) / (q + 2)) ^ 2 * (q + 2) = 5 * q + 2 :=
    (eq_div_iff hdenom).mp hr
  unfold coefficientC threshold
  linear_combination -(q + 1) ^ 2 / 4 * hroot

theorem coefficients_at_threshold {q : ℝ} (hq : 0 < q) :
    0 < coefficientA q (threshold q) ∧
      0 < coefficientA q (threshold q) + coefficientB q (threshold q) ∧
      0 < coefficientC q (threshold q) := by
  have hs := threshold_lt_half hq
  have ha : 0 < q + 1 - threshold q := by linarith
  refine ⟨mul_pos hq ha, ?_, ?_⟩
  · unfold coefficientA coefficientB
    nlinarith
  · have h := threshold_equation hq
    exact pos_of_mul_pos_left (h ▸ mul_pos (sq_pos_of_pos hq) ha) (by positivity)

theorem threshold_pos {q : ℝ} (hq : 0 < q) : 0 < threshold q := by
  have hc := (coefficients_at_threshold hq).2.2
  have h : 0 < (q + 2) * threshold q := by
    unfold coefficientC at hc
    linarith
  exact pos_of_mul_pos_right h (by positivity)

theorem attaining_squares {q : ℝ} (hq : 0 < q) :
    0 < balancedSquare q ∧ 0 < unmatchedSquare q ∧
      4 * balancedSquare q + unmatchedSquare q = 1 := by
  obtain ⟨ha, _, hc⟩ := coefficients_at_threshold hq
  have heq := threshold_equation hq
  have hdiff : 0 < q + 1 - threshold q := by linarith [threshold_lt_half hq]
  unfold balancedSquare unmatchedSquare coefficientA
  refine ⟨div_pos hc (by positivity), div_pos hc ha, ?_⟩
  field_simp [hq.ne', hdiff.ne']
  linear_combination heq

/-- The ordered six Plücker coordinates of a real two-plane in dimension four. -/
structure Coordinates where
  p01 : ℝ
  p02 : ℝ
  p03 : ℝ
  p12 : ℝ
  p13 : ℝ
  p23 : ℝ

def Coordinates.normSq (p : Coordinates) : ℝ :=
  p.p01 ^ 2 + p.p02 ^ 2 + p.p03 ^ 2 + p.p12 ^ 2 + p.p13 ^ 2 + p.p23 ^ 2

def Coordinates.IsUnitSimple (p : Coordinates) : Prop :=
  p.normSq = 1 ∧ p.p01 * p.p23 + p.p03 * p.p12 = p.p02 * p.p13

/-- The reciprocal trace of the inverse principal block, written in complementary coordinates. -/
noncomputable def reciprocalError (q u v : ℝ) : ℝ :=
  (1 + q + q * (q + 1) * u - q * v) / (2 + q + q * u - q * v)

theorem reciprocalError_pos {q u v : ℝ} (hq : 0 < q)
    (hu : 0 ≤ u) (hv : v ≤ 1) : 0 < reciprocalError q u v := by
  have hu' : 0 ≤ q * (q + 1) * u := by positivity
  have hv' : 0 ≤ q * (1 - v) := mul_nonneg hq.le (sub_nonneg.mpr hv)
  unfold reciprocalError
  exact div_pos (by linarith) (by nlinarith)

theorem reciprocalError_le_iff {q s u v : ℝ} (hq : 0 < q)
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    reciprocalError q u v ≤ s ↔
      coefficientA q s * u - coefficientB q s * v ≤ coefficientC q s := by
  have hv' : 0 ≤ q * (1 - v) := mul_nonneg hq.le (sub_nonneg.mpr hv)
  unfold reciprocalError coefficientA coefficientB coefficientC
  rw [div_le_iff₀ (by nlinarith : 0 < 2 + q + q * u - q * v)]
  constructor <;> intro h <;> linarith [show
    (1 + q + q * (q + 1) * u - q * v) - s * (2 + q + q * u - q * v) =
      q * (q + 1 - s) * u - q * (1 - s) * v - ((q + 2) * s - (q + 1)) by ring]

theorem reciprocalError_lt_iff {q s u v : ℝ} (hq : 0 < q)
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    reciprocalError q u v < s ↔
      coefficientA q s * u - coefficientB q s * v < coefficientC q s := by
  have hv' : 0 ≤ q * (1 - v) := mul_nonneg hq.le (sub_nonneg.mpr hv)
  unfold reciprocalError coefficientA coefficientB coefficientC
  rw [div_lt_iff₀ (by nlinarith : 0 < 2 + q + q * u - q * v)]
  constructor <;> intro h <;> linarith [show
    (1 + q + q * (q + 1) * u - q * v) - s * (2 + q + q * u - q * v) =
      q * (q + 1 - s) * u - q * (1 - s) * v - ((q + 2) * s - (q + 1)) by ring]

noncomputable def largestReciprocal (q : ℝ) (p : Coordinates) : ℝ :=
  max (max (reciprocalError q (p.p01 ^ 2) (p.p23 ^ 2))
           (reciprocalError q (p.p23 ^ 2) (p.p01 ^ 2)))
      (max (max (reciprocalError q (p.p02 ^ 2) (p.p13 ^ 2))
                (reciprocalError q (p.p13 ^ 2) (p.p02 ^ 2)))
           (max (reciprocalError q (p.p03 ^ 2) (p.p12 ^ 2))
                (reciprocalError q (p.p12 ^ 2) (p.p03 ^ 2))))

theorem abs_sum_eq_two_max {x y z : ℝ} (h : x + y = z) :
    |x| + |y| + |z| = 2 * max (max |x| |y|) |z| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 z with hz | hz
  all_goals
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, hz]
    simp only [max_def]
    split_ifs with _ _ <;> linarith

private theorem pair_strict_chord {q a b : ℝ} (hq : 0 < q)
    (hab : coefficientA q (threshold q) * a ^ 2 -
      coefficientB q (threshold q) * b ^ 2 < coefficientC q (threshold q))
    (hba : coefficientA q (threshold q) * b ^ 2 -
      coefficientB q (threshold q) * a ^ 2 < coefficientC q (threshold q)) :
    |a * b| ≤ balancedSquare q ∧
      coefficientA q (threshold q) * (a ^ 2 + b ^ 2) <
        coefficientC q (threshold q) +
          (coefficientA q (threshold q) + coefficientB q (threshold q)) * |a * b| := by
  let A := coefficientA q (threshold q)
  let B := coefficientB q (threshold q)
  let C := coefficientC q (threshold q)
  change A * a ^ 2 - B * b ^ 2 < C at hab
  change A * b ^ 2 - B * a ^ 2 < C at hba
  have habs : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hd : A - B = q ^ 2 := by
    dsimp [A, B, coefficientA, coefficientB]
    ring
  refine ⟨?_, ?_⟩
  · unfold balancedSquare
    rw [le_div_iff₀ (by positivity)]
    change |a * b| * q ^ 2 ≤ C
    rw [← hd]
    have hm := mul_le_mul_of_nonneg_left habs (show 0 ≤ A - B by rw [hd]; positivity)
    linarith [show (A - B) * (a ^ 2 + b ^ 2) =
      (A * a ^ 2 - B * b ^ 2) + (A * b ^ 2 - B * a ^ 2) by ring]
  · obtain ⟨_, hp, _⟩ := coefficients_at_threshold hq
    change 0 < A + B at hp
    change A * (a ^ 2 + b ^ 2) < C + (A + B) * |a * b|
    rw [abs_mul]
    rcases le_total |a| |b| with h | h
    · have ht : a ^ 2 ≤ |a| * |b| := by
        rw [← sq_abs a, pow_two]
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left ht hp.le]
    · have ht : b ^ 2 ≤ |a| * |b| := by
        rw [← sq_abs b, pow_two]
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

theorem threshold_le_largestReciprocal {q : ℝ} (hq : 0 < q)
    {p : Coordinates} (hp : p.IsUnitSimple) :
    threshold q ≤ largestReciprocal q p := by
  obtain ⟨hs, hrel⟩ := hp
  unfold Coordinates.normSq at hs
  by_contra! h
  simp only [largestReciprocal, max_lt_iff] at h
  have h01 : p.p01 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p02), sq_nonneg (p.p03), sq_nonneg (p.p12),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h02 : p.p02 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p03), sq_nonneg (p.p12),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h03 : p.p03 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p12),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h12 : p.p12 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p03),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h13 : p.p13 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p03),
      sq_nonneg (p.p12), sq_nonneg (p.p23)]
  have h23 : p.p23 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p03),
      sq_nonneg (p.p12), sq_nonneg (p.p13)]
  obtain ⟨h1, c1⟩ := pair_strict_chord hq
    ((reciprocalError_lt_iff hq (sq_nonneg _) h23).mp h.1.1)
    ((reciprocalError_lt_iff hq (sq_nonneg _) h01).mp h.1.2)
  obtain ⟨h2, c2⟩ := pair_strict_chord hq
    ((reciprocalError_lt_iff hq (sq_nonneg _) h13).mp h.2.1.1)
    ((reciprocalError_lt_iff hq (sq_nonneg _) h02).mp h.2.1.2)
  obtain ⟨h3, c3⟩ := pair_strict_chord hq
    ((reciprocalError_lt_iff hq (sq_nonneg _) h12).mp h.2.2.1)
    ((reciprocalError_lt_iff hq (sq_nonneg _) h03).mp h.2.2.2)
  let A := coefficientA q (threshold q)
  let B := coefficientB q (threshold q)
  let C := coefficientC q (threshold q)
  let M := balancedSquare q
  let H := unmatchedSquare q
  have ht : |p.p01 * p.p23| + |p.p02 * p.p13| + |p.p03 * p.p12| ≤ 2 * M := by
    have hmax : max (max |p.p01 * p.p23| |p.p03 * p.p12|) |p.p02 * p.p13| ≤ M :=
      max_le (max_le h1 h3) h2
    have hr := abs_sum_eq_two_max hrel
    linarith
  obtain ⟨ha, hab, _⟩ := coefficients_at_threshold hq
  change 0 < A at ha
  change 0 < A + B at hab
  have hsum := mul_le_mul_of_nonneg_left ht hab.le
  have hAm : A * H = C := by
    change A * (C / A) = C
    field_simp [ha.ne']
  have hABm : (A - B) * M = C := by
    have hd : A - B = q ^ 2 := by dsimp [A, B, coefficientA, coefficientB]; ring
    rw [hd]
    dsimp [M, C, balancedSquare]
    field_simp
  have hunit : A * (4 * M + H) = A := by
    rw [(attaining_squares hq).2.2, mul_one]
  change A * (p.p01 ^ 2 + p.p23 ^ 2) < C + (A + B) * |p.p01 * p.p23| at c1
  change A * (p.p02 ^ 2 + p.p13 ^ 2) < C + (A + B) * |p.p02 * p.p13| at c2
  change A * (p.p03 ^ 2 + p.p12 ^ 2) < C + (A + B) * |p.p03 * p.p12| at c3
  have hscaled := congrArg (A * ·) hs
  nlinarith only [hsum, hAm, hABm, hunit, c1, c2, c3, hscaled]

theorem largestReciprocal_eq_threshold_of_squares {q : ℝ} (hq : 0 < q)
    {p : Coordinates} (hp : p.IsUnitSimple)
    (h01 : p.p01 ^ 2 = balancedSquare q)
    (h02 : p.p02 ^ 2 = balancedSquare q)
    (h03 : p.p03 ^ 2 = unmatchedSquare q)
    (h12 : p.p12 ^ 2 = 0)
    (h13 : p.p13 ^ 2 = balancedSquare q)
    (h23 : p.p23 ^ 2 = balancedSquare q) :
    largestReciprocal q p = threshold q := by
  have hopt := threshold_le_largestReciprocal hq hp
  refine le_antisymm ?_ hopt
  obtain ⟨hM, hH, hsum⟩ := attaining_squares hq
  obtain ⟨hA, hAB, hC⟩ := coefficients_at_threshold hq
  have hboundM : balancedSquare q ≤ 1 := by linarith
  have hboundH : unmatchedSquare q ≤ 1 := by linarith
  have hMcoef : (coefficientA q (threshold q) - coefficientB q (threshold q)) *
      balancedSquare q = coefficientC q (threshold q) := by
    have hd : coefficientA q (threshold q) - coefficientB q (threshold q) = q ^ 2 := by
      unfold coefficientA coefficientB
      ring
    rw [hd]
    unfold balancedSquare
    field_simp
  have hHcoef : coefficientA q (threshold q) * unmatchedSquare q =
      coefficientC q (threshold q) := by
    unfold unmatchedSquare
    field_simp [hA.ne']
  have h1 : reciprocalError q (balancedSquare q) (balancedSquare q) ≤ threshold q :=
    (reciprocalError_le_iff hq hM.le hboundM).mpr (by linarith [hMcoef])
  have h2 : reciprocalError q (unmatchedSquare q) 0 ≤ threshold q :=
    (reciprocalError_le_iff hq hH.le zero_le_one).mpr (by simp [hHcoef])
  have h3 : reciprocalError q 0 (unmatchedSquare q) ≤ threshold q := by
    apply (reciprocalError_le_iff hq le_rfl hboundH).mpr
    linarith [mul_pos hAB hH]
  simp only [largestReciprocal, h01, h02, h03, h12, h13, h23, max_le_iff]
  exact ⟨⟨h1, h1⟩, ⟨h1, h1⟩, h2, h3⟩

/-- The size-two volume-sampling mean on the double-double spectrum. -/
noncomputable def samplingMean (q : ℝ) : ℝ :=
  6 * (q + 2) / (q ^ 2 + 6 * q + 6)

theorem inverse_samplingMean_lt_threshold {q : ℝ} (hq : 0 < q) :
    (samplingMean q)⁻¹ < threshold q := by
  let s := (q ^ 2 + 6 * q + 6) / (6 * (q + 2))
  have hs : (samplingMean q)⁻¹ = s := by unfold samplingMean s; rw [inv_div]
  rw [hs]
  have hs' : s < q / 2 + 1 := by
    dsimp [s]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg q]
  have hCs : coefficientC q s = q ^ 2 / 6 := by
    unfold coefficientC s
    field_simp
    ring
  by_contra! hst
  obtain ⟨hM, hH, hsum⟩ := attaining_squares hq
  have hC := (coefficients_at_threshold hq).2.2
  have hAt := (coefficients_at_threshold hq).1
  have hAs : q ^ 2 / 2 < coefficientA q s := by
    unfold coefficientA
    nlinarith [mul_pos hq (sub_pos.mpr hs')]
  have hCmon : coefficientC q (threshold q) ≤ coefficientC q s := by
    unfold coefficientC
    gcongr
  have hAmon : coefficientA q s ≤ coefficientA q (threshold q) := by
    unfold coefficientA
    gcongr
  have hMb : balancedSquare q ≤ 1 / 6 := by
    unfold balancedSquare
    rw [div_le_iff₀ (by positivity)]
    linarith [hCmon]
  have hHb : unmatchedSquare q < 1 / 3 := by
    unfold unmatchedSquare
    rw [div_lt_iff₀ hAt]
    linarith [hCmon]
  linarith

theorem reciprocal_threshold_lt_samplingMean {q : ℝ} (hq : 0 < q) :
    (threshold q)⁻¹ < samplingMean q := by
  have hm : 0 < samplingMean q := by unfold samplingMean; positivity
  exact (inv_lt_comm₀ (threshold_pos hq) hm).mpr (inverse_samplingMean_lt_threshold hq)

theorem reciprocal_threshold_at_two :
    (threshold 2)⁻¹ = 2 * (3 + √3) / 9 := by
  unfold threshold
  norm_num
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  have hn : (3 : ℝ) - √3 ≠ 0 := by
    intro h
    nlinarith
  field_simp [hn]
  nlinarith

end VolumeSamplingGap
