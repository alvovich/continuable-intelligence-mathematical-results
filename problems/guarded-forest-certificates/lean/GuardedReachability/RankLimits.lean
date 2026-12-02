import GuardedReachability.Certificates
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GuardedReachability

open scoped BigOperators Topology
open Filter

variable {ι κ : Type*}

/-- A weighted rank polynomial. The indexing set is part of the statement. -/
def rankSum (S : Finset ι) (weight : ι → ℝ) (exponent : ι → ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ S, weight i * x ^ exponent i

theorem rankSum_factor (S : Finset ι) (weight : ι → ℝ) (exponent : ι → ℕ)
    (d : ℕ) (hd : ∀ i ∈ S, d ≤ exponent i) (x : ℝ) :
    rankSum S weight exponent x =
      x ^ d * rankSum S weight (fun i => exponent i - d) x := by
  unfold rankSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  conv_lhs => rw [← Nat.add_sub_of_le (hd i hi), pow_add]
  ring

theorem rankSum_nonneg (S : Finset ι) (weight : ι → ℝ) (exponent : ι → ℕ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rankSum S weight exponent x :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg hx _)

theorem rankSum_pos (S : Finset ι) (weight : ι → ℝ) (exponent : ι → ℕ)
    (hw : ∀ i ∈ S, 0 < weight i) (hS : S.Nonempty) {x : ℝ} (hx : 0 < x) :
    0 < rankSum S weight exponent x :=
  Finset.sum_pos (fun i hi => mul_pos (hw i hi) (pow_pos hx _)) hS

def leadingWeight (S : Finset ι) (weight : ι → ℝ)
    (exponent : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => exponent i = d), weight i

theorem shiftedRankSum_zero (S : Finset ι) (weight : ι → ℝ) (exponent : ι → ℕ)
    (d : ℕ) (hd : ∀ i ∈ S, d ≤ exponent i) :
    rankSum S weight (fun i => exponent i - d) 0 = leadingWeight S weight exponent d := by
  rw [leadingWeight, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : exponent i = d
  · simp [h]
  · have hp : exponent i - d ≠ 0 :=
      Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne (hd i hi) (Ne.symm h)))
    simp [h, zero_pow hp]

theorem rankSum_continuous (S : Finset ι) (weight : ι → ℝ) (exponent : ι → ℕ) :
    Continuous (rankSum S weight exponent) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow (exponent i))

/-- Exact leading coefficient of the failure ratio after scaling by the
difference of the least numerator and denominator ranks. -/
theorem scaled_rankSum_ratio_limit (B : Finset ι) (D : Finset κ)
    (b : ι → ℝ) (w : κ → ℝ) (p : ι → ℕ) (q : κ → ℕ)
    (k d : ℕ) (hbd : d ≤ k) (hb : ∀ i ∈ B, k ≤ p i) (hq : ∀ j ∈ D, d ≤ q j)
    (hden : leadingWeight D w q d ≠ 0) :
    Tendsto (fun x : ℝ => (rankSum B b p x / rankSum D w q x) / x ^ (k - d))
      (𝓝[>] 0) (𝓝 (leadingWeight B b p k / leadingWeight D w q d)) := by
  have hf := (rankSum_continuous B b fun i => p i - k).continuousAt (x := (0 : ℝ))
  have hg := (rankSum_continuous D w fun j => q j - d).continuousAt (x := (0 : ℝ))
  have hlim := (hf.div hg (by rwa [shiftedRankSum_zero D w q d hq])).continuousWithinAt
    (s := Set.Ioi (0 : ℝ))
  change Tendsto (fun x => rankSum B b (fun i => p i - k) x /
    rankSum D w (fun j => q j - d) x) (𝓝[>] 0)
    (𝓝 (rankSum B b (fun i => p i - k) 0 /
      rankSum D w (fun j => q j - d) 0)) at hlim
  rw [shiftedRankSum_zero B b p k hb, shiftedRankSum_zero D w q d hq] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  have hpow : x ^ k = x ^ d * x ^ (k - d) := by
    conv_lhs => rw [← Nat.add_sub_of_le hbd, pow_add]
  rw [rankSum_factor B b p k hb, rankSum_factor D w q d hq, hpow]
  by_cases hz : rankSum D w (fun j => q j - d) x = 0
  · simp [hz]
  · field_simp

/-- An arbitrary certified lower coefficient and upper total bad coefficient
give a finite bound without determining the exact leading coefficient. -/
theorem rankSum_ratio_le (B : Finset ι) (D : Finset κ)
    (b : ι → ℝ) (w : κ → ℝ) (p : ι → ℕ) (q : κ → ℕ)
    (d gap : ℕ) (j₀ : κ) (hj₀ : j₀ ∈ D) (hjq : q j₀ = d)
    (hbad : ∀ i ∈ B, d + gap ≤ p i) (hb : ∀ i ∈ B, 0 ≤ b i)
    (hw : ∀ j ∈ D, 0 ≤ w j) (hw₀ : 0 < w j₀)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    rankSum B b p x / rankSum D w q x ≤
      ((∑ i ∈ B, b i) / w j₀) * x ^ gap := by
  have hnum : rankSum B b p x ≤ (∑ i ∈ B, b i) * x ^ (d + gap) := by
    unfold rankSum
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx₁ (hbad i hi)) (hb i hi)
  have hden : w j₀ * x ^ d ≤ rankSum D w q x := by
    rw [← hjq]
    exact Finset.single_le_sum (f := fun j => w j * x ^ q j)
      (fun j hj => mul_nonneg (hw j hj) (pow_nonneg hx.le _)) hj₀
  have hpos : 0 < w j₀ * x ^ d := mul_pos hw₀ (pow_pos hx _)
  calc
    _ ≤ ((∑ i ∈ B, b i) * x ^ (d + gap)) / (w j₀ * x ^ d) :=
      div_le_div₀ (mul_nonneg (Finset.sum_nonneg hb) (pow_nonneg hx.le _)) hnum hpos hden
    _ = _ := by rw [pow_add]; field_simp

end GuardedReachability
