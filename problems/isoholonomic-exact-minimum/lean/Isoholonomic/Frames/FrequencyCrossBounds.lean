import Isoholonomic.Frames.FrequencyGramBounds

/-! # The actual neighboring-frequency cross term and its tail-energy bound -/

namespace Isoholonomic.Frames.FrequencyCrossBounds

open Matrix MatrixTracePairing FrequencyGramBounds
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- Isolating the two binary coefficients leaves exactly two boundary terms and the tail product. -/
theorem cross_tail_identity (C : ℤ → Matrix N Q ℂ) (n : ℤ) :
    (C n).conjTranspose * C (n + 1) -
      (if n = 0 then (C 0).conjTranspose * C 1 else 0) -
      (if n = -1 then (C (-1)).conjTranspose * C 0 else 0) -
      (if n = 1 then (C 1).conjTranspose * C 2 else 0) =
        (tail C n).conjTranspose * tail C (n + 1) := by
  by_cases h0 : n = 0
  · subst n; simp [tail]
  by_cases hn : n = -1
  · subst n; simp [tail]
  by_cases h1 : n = 1
  · subst n; simp [tail]
  have hnext0 : n + 1 ≠ 0 := by omega
  have hnext1 : n + 1 ≠ 1 := by omega
  simp [tail, h0, hn, h1, hnext0, hnext1]

set_option maxHeartbeats 800000 in
-- The nested matrix HasSum subtraction and scalar majorant need extra elaboration.
/-- Cross-tail mass is controlled by the squared-norm tail through the shift bijection. -/
theorem cross_tail_norm_bound (C : ℤ → Matrix N Q ℂ) {T : ℝ}
    (hT : HasSum (fun n => ‖tail C n‖ ^ 2) T)
    (hc : HasSum (fun n => (C n).conjTranspose * C (n + 1)) 0) :
    ‖-(C 0).conjTranspose * C 1 - (C (-1)).conjTranspose * C 0 -
      (C 1).conjTranspose * C 2‖ ≤ T := by
  classical
  have hh := ((hc.sub (hasSum_ite_eq 0 ((C 0).conjTranspose * C 1))).sub
    (hasSum_ite_eq (-1) ((C (-1)).conjTranspose * C 0))).sub
      (hasSum_ite_eq 1 ((C 1).conjTranspose * C 2))
  simp only [cross_tail_identity, zero_sub] at hh
  have hshift : HasSum (fun n : ℤ => ‖tail C (n + 1)‖ ^ 2) T :=
    (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).mpr hT
  have hdom : HasSum (fun n : ℤ => (‖tail C n‖ ^ 2 + ‖tail C (n + 1)‖ ^ 2) / 2) T := by
    convert (hT.add hshift).div_const 2 using 1 <;> try rfl
    ring
  have hb := hh.norm_le_of_bounded hdom (fun n => by
    have h := Matrix.l2_opNorm_mul (tail C n).conjTranspose (tail C (n + 1))
    rw [Matrix.l2_opNorm_conjTranspose] at h
    exact h.trans (by nlinarith [sq_nonneg (‖tail C n‖ - ‖tail C (n + 1)‖)]))
  simpa only [Matrix.neg_mul] using hb

/-- A single tail coefficient is bounded by the square root of the total tail mass. -/
theorem tail_norm_le_sqrt (C : ℤ → Matrix N Q ℂ) {T : ℝ}
    (hT : HasSum (fun n => ‖tail C n‖ ^ 2) T) (k : ℤ) : ‖tail C k‖ ≤ Real.sqrt T := by
  have ht : 0 ≤ T := HasSum.nonneg (fun n => sq_nonneg ‖tail C n‖) hT
  have h := le_hasSum hT k (fun n _ => sq_nonneg ‖tail C n‖)
  exact (Real.le_sqrt (norm_nonneg _) ht).mpr h

/-- The binary cross Gram is controlled by the actual continuation excess.
Only the convergent Gram moments and the true zero neighboring correlation are used. -/
theorem binary_cross_bound (C : ℤ → Matrix N Q ℂ) {eta : ℝ}
    (h0 : HasSum (fun n => (C n).conjTranspose * C n) 1)
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n)) eta)
    (hx : HasSum (fun n => (C n).conjTranspose * C (n + 1)) 0) :
    ‖(C 0).conjTranspose * C 1‖ ≤ Real.sqrt (2 * eta) + eta / 2 := by
  classical
  obtain ⟨T, hT, hT0, hTe⟩ := tail_square_sum C hc
  have htail := cross_tail_norm_bound C hT hx
  have hm : ‖C (-1)‖ ≤ Real.sqrt T := by
    simpa [tail] using
      tail_norm_le_sqrt C hT (-1)
  have hp : ‖C 2‖ ≤ Real.sqrt T := by
    simpa [tail] using tail_norm_le_sqrt C hT 2
  have hcm : ‖(C (-1)).conjTranspose * C 0‖ ≤ Real.sqrt T := by
    have hh := Matrix.l2_opNorm_mul (C (-1)).conjTranspose (C 0)
    rw [Matrix.l2_opNorm_conjTranspose] at hh
    have hb := mul_le_mul hm (coefficient_norm_le_one C h0 0)
      (norm_nonneg _) (Real.sqrt_nonneg _)
    exact hh.trans (by simpa only [mul_one] using hb)
  have hcp : ‖(C 1).conjTranspose * C 2‖ ≤ Real.sqrt T := by
    have hh := Matrix.l2_opNorm_mul (C 1).conjTranspose (C 2)
    rw [Matrix.l2_opNorm_conjTranspose] at hh
    have hb := mul_le_mul (coefficient_norm_le_one C h0 1) hp
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact hh.trans (by simpa only [one_mul] using hb)
  have he : (C 0).conjTranspose * C 1 =
      -(-(C 0).conjTranspose * C 1 - (C (-1)).conjTranspose * C 0 -
        (C 1).conjTranspose * C 2) - (C (-1)).conjTranspose * C 0 -
          (C 1).conjTranspose * C 2 := by
    simp only [Matrix.neg_mul]
    abel
  have hb : ‖(C 0).conjTranspose * C 1‖ ≤ T + 2 * Real.sqrt T := by
    conv_lhs => rw [he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_neg]
    linarith
  have he0 : 0 ≤ eta := by linarith
  have hs : 2 * Real.sqrt T ≤ Real.sqrt (2 * eta) := by
    have hsq := Real.sq_sqrt hT0
    have hesq := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he0)
    nlinarith [Real.sqrt_nonneg T, Real.sqrt_nonneg (2 * eta)]
  linarith

end

end Isoholonomic.Frames.FrequencyCrossBounds
