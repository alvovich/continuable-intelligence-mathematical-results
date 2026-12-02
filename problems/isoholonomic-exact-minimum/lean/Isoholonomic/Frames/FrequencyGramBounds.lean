import Isoholonomic.Frames.PositiveMatrixGeometry
import Isoholonomic.Frames.MatrixTracePairing
import Isoholonomic.Frames.CircleFrames
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Quantitative bounds for actual normalized Fourier Gram moments -/

namespace Isoholonomic.Frames.FrequencyGramBounds

open Matrix MatrixTracePairing PositiveMatrixGeometry
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq Q]

/-- Squared operator norm is bounded by the actual Gram trace. -/
theorem coefficient_sq_le_trace (C : Matrix N Q ℂ) : ‖C‖ ^ 2 ≤ tr (C.conjTranspose * C) := by
  have h := norm_le_trace _ (Matrix.posSemidef_conjTranspose_mul_self C)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  simpa only [pow_two, tr_apply] using h

/-- Normalization makes each Fourier coefficient a contraction. -/
theorem coefficient_norm_le_one (C : ℤ → Matrix N Q ℂ)
    (hs : HasSum (fun n => (C n).conjTranspose * C n) 1) (k : ℤ) : ‖C k‖ ≤ 1 := by
  have hh := hs.sub (hasSum_ite_eq k ((C k).conjTranspose * C k))
  have hp : (1 - (C k).conjTranspose * C k).PosSemidef :=
    PositiveMoments.positive_hasSum _ (fun n => by
      by_cases hn : n = k
      · subst n; simpa using (Matrix.PosSemidef.zero (n := Q) (R := ℂ))
      · simpa only [if_neg hn, sub_zero] using Matrix.posSemidef_conjTranspose_mul_self (C n)) hh
  have hg := Matrix.posSemidef_conjTranspose_mul_self (C k)
  have hl : (-1 : ℝ) • (1 : Matrix Q Q ℂ) ≤ (C k).conjTranspose * C k := by
    have hz : (-1 : ℝ) • (1 : Matrix Q Q ℂ) ≤ 0 := by
      simpa only [neg_one_smul] using
        neg_nonpos.mpr (Matrix.PosSemidef.one (n := Q) (R := ℂ)).nonneg
    exact hz.trans hg.nonneg
  have hu : (C k).conjTranspose * C k ≤ (1 : ℝ) • (1 : Matrix Q Q ℂ) := by
    simpa only [one_smul] using sub_nonneg.mp hp.nonneg
  have hn := norm_le_of_order_bounds _ hg.isHermitian 1 (by norm_num) hl hu
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  nlinarith [norm_nonneg (C k)]

omit [DecidableEq Q] in
/-- The actual continuation excess has an absolutely convergent nonnegative scalar cost sum. -/
theorem hasSum_cost (C : ℤ → Matrix N Q ℂ) (P S : Matrix Q Q ℂ)
    (hp : HasSum (fun (n : ℤ) => (n : ℝ) • ((C n).conjTranspose * C n)) P)
    (hs : HasSum (fun (n : ℤ) => (n : ℝ) ^ 2 • ((C n).conjTranspose * C n)) S) :
    HasSum (fun n => (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n))
      (tr (S - P)) := by
  have hh := PositiveMoments.hasSum_real_trace _ (hs.sub hp)
  convert hh using 1 <;> try rfl
  funext n
  change _ = tr (((n : ℝ) ^ 2) • ((C n).conjTranspose * C n) -
    (n : ℝ) • ((C n).conjTranspose * C n))
  simp only [map_sub, map_smul, smul_eq_mul, LatticeCost.cost, Int.cast_mul,
    Int.cast_sub, Int.cast_one]
  ring

/-- Removing exactly the two zero-cost frequencies. -/
def tail (C : ℤ → Matrix N Q ℂ) (n : ℤ) : Matrix N Q ℂ :=
  if n = 0 ∨ n = 1 then 0 else C n

/-- The tail operator-norm mass is bounded by half the continuation excess. -/
theorem tail_square_sum (C : ℤ → Matrix N Q ℂ) {eta : ℝ}
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n)) eta) :
    ∃ T : ℝ, HasSum (fun n => ‖tail C n‖ ^ 2) T ∧ 0 ≤ T ∧ 2 * T ≤ eta := by
  have hn (n : ℤ) : 0 ≤ tr ((C n).conjTranspose * C n) :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (C n)).trace_nonneg).1
  have hb (n : ℤ) : ‖tail C n‖ ^ 2 ≤
      (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n) / 2 := by
    by_cases h : n = 0 ∨ n = 1
    · simp only [tail, if_pos h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact div_nonneg (mul_nonneg (by exact_mod_cast LatticeCost.cost_nonneg n) (hn n))
        (by norm_num)
    · simp only [tail, if_neg h]
      have hg : (2 : ℝ) ≤ LatticeCost.cost n := by
        exact_mod_cast LatticeCost.two_le_cost n (fun hh => h (Or.inl hh))
          (fun hh => h (Or.inr hh))
      have ht := coefficient_sq_le_trace (C n)
      nlinarith
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖tail C n‖) hb
    (hc.div_const 2).summable
  refine ⟨_, hs.hasSum, HasSum.nonneg (fun n => sq_nonneg ‖tail C n‖) hs.hasSum, ?_⟩
  have h := HasSum.nonneg (fun n => sub_nonneg.mpr (hb n)) ((hc.div_const 2).sub hs.hasSum)
  linarith

/-- The coefficient error of either binary endpoint is controlled by the same scalar cost. -/
theorem endpoint_coefficient_bound (n : ℤ) :
    |(if n = 0 then 1 else 0) - (1 - n)| ≤ LatticeCost.cost n ∧
      |(if n = 1 then 1 else 0) - n| ≤ LatticeCost.cost n := by
  by_cases h0 : n = 0
  · subst n; norm_num [LatticeCost.cost]
  by_cases h1 : n = 1
  · subst n; norm_num [LatticeCost.cost]
  simp only [if_neg h0, if_neg h1, zero_sub, abs_neg]
  by_cases hn : n ≤ 0
  · have hn' : n ≤ -1 := by omega
    rw [abs_of_nonneg (by omega : 0 ≤ 1 - n), abs_of_nonpos hn]
    simp only [LatticeCost.cost]
    constructor <;> nlinarith
  · have hn' : 2 ≤ n := by omega
    rw [abs_of_nonpos (by omega : 1 - n ≤ 0), abs_of_nonneg (by omega : 0 ≤ n)]
    simp only [LatticeCost.cost]
    constructor <;> nlinarith

/-- Zeroth and first moment errors at the two binary endpoints use one unchanged cost budget. -/
theorem diagonal_errors (C : ℤ → Matrix N Q ℂ) (P : Matrix Q Q ℂ) {eta : ℝ}
    (h0 : HasSum (fun n => (C n).conjTranspose * C n) 1)
    (h1 : HasSum (fun (n : ℤ) => (n : ℝ) • ((C n).conjTranspose * C n)) P)
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n)) eta) :
    ‖(C 0).conjTranspose * C 0 - (1 - P)‖ ≤ eta ∧
      ‖(C 1).conjTranspose * C 1 - P‖ ≤ eta := by
  let W := fun n => (C n).conjTranspose * C n
  have hn (n : ℤ) : 0 ≤ tr (W n) :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (C n)).trace_nonneg).1
  have hb (n : ℤ) (r : ℝ) (hr : |r| ≤ LatticeCost.cost n) :
      ‖r • W n‖ ≤ (LatticeCost.cost n : ℝ) * tr (W n) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_le_trace _
      (Matrix.posSemidef_conjTranspose_mul_self (C n))) (abs_nonneg r)).trans
        (mul_le_mul_of_nonneg_right hr (hn n))
  constructor
  · apply ((hasSum_ite_eq 0 (W 0)).sub (h0.sub h1)).norm_le_of_bounded hc
    intro n
    have he : (if n = 0 then W 0 else 0) - (W n - (n : ℝ) • W n) =
        (((if n = 0 then 1 else 0) - (1 - n) : ℤ) : ℝ) • W n := by
      by_cases h : n = 0
      · subst n; simp
      · simp only [if_neg h, zero_sub, Int.cast_neg, Int.cast_sub, Int.cast_one]
        module
    rw [he]
    exact hb n _ (by exact_mod_cast (endpoint_coefficient_bound n).1)
  · apply ((hasSum_ite_eq 1 (W 1)).sub h1).norm_le_of_bounded hc
    intro n
    have he : (if n = 1 then W 1 else 0) - (n : ℝ) • W n =
        (((if n = 1 then 1 else 0) - n : ℤ) : ℝ) • W n := by
      by_cases h : n = 1
      · subst n; simp
      · simp only [if_neg h, zero_sub, Int.cast_neg, neg_smul]
    rw [he]
    exact hb n _ (by exact_mod_cast (endpoint_coefficient_bound n).2)

end

end Isoholonomic.Frames.FrequencyGramBounds
