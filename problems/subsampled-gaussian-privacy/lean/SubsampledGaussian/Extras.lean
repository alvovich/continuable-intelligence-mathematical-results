import SubsampledGaussian.Main

set_option autoImplicit false

/-!
# Further facts stated in the note

The sign of the gap of the distribution functions near zero, and the crossing data without a
hypothesis.
-/

open MeasureTheory ProbabilityTheory Set

namespace SubsampledGaussian

/-- The gap `D_a` is positive on `(0, (1 - γ) ^ k)`. -/
theorem tailGap_pos_of_lt {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (b : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht0 : 0 < t) (ht : t < (1 - γ) ^ k) : 0 < tailGap γ b k a t := by
  rw [tailGap, real_lt_eq (lik_continuous a).measurable, real_lik_le ha ht0]
  have h : {x | t < prodLik γ b k x} = univ :=
    eq_univ_of_forall fun x => ht.trans_le (pow_lt_prodLik h0 h1 b k x)
  rw [h, probReal_univ]
  linarith [Phi_pos (Real.log t / a + a / 2)]

/-- The sign facts `lem:signs` of the note, without a hypothesis. -/
theorem crossingData_gaussian {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {b : ℝ} (hb : 0 < b) (k : ℕ) {a : ℝ}
    (ha : 0 < a) : CrossingData (gap γ b k a) (tailGap γ b k a) :=
  crossingData Ehrhard.lemmaE h0 h1 hb k ha

end SubsampledGaussian
