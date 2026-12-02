import Isoholonomic.Frames.DimensionPenalty

namespace Isoholonomic.Frames.CircleCorrelation

open MeasureTheory AddCircle Matrix CircleFrames
open scoped BigOperators ComplexConjugate

noncomputable section

variable {N Q : Type*} [Fintype N]

theorem hasSum_connection_shifted (X G : Curve N Q) (P : Matrix Q Q ℂ)
    (hd : IsDerivative X G)
    (hc : ∀ s, (value X s).conjTranspose * value (normalizedDerivative G) s = P)
    (k : ℤ) (hk : k ≠ 0) :
    HasSum (fun n => (coefficient X n).conjTranspose *
      ((n + k : ℤ) : ℝ) • coefficient X (n + k)) 0 := by
  let D := normalizedDerivative G
  let Y : Curve N Q := fun r i => fourier (-k) * D r i
  have hY (n : ℤ) : coefficient Y n = ((n + k : ℤ) : ℝ) • coefficient X (n + k) := by
    have hshift : coefficient Y n = coefficient D (n + k) := by
      ext r i
      simpa only [Y, coefficient, sub_neg_eq_add] using coefficient_modulation (D r i) (-k) n
    rw [hshift]
    exact derivative_coefficient X G hd (n + k)
  have hgram : gramIntegral X Y = 0 := by
    ext i j
    change (∫ s, ∑ r, conj (X r i s) * (fourier (-k) s * D r j s)
      ∂haarAddCircle) = 0
    have he (s : UnitAddCircle) :
        (∑ r, conj (X r i s) * (fourier (-k) s * D r j s)) =
          fourier (-k) s * P i j := by
      have hn := congrFun (congrFun (hc s) i) j
      change (∑ r, conj (X r i s) * D r j s) = P i j at hn
      rw [← hn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    simp_rw [he]
    rw [integral_mul_const, integral_character (-k) (neg_ne_zero.mpr hk), zero_mul]
  simpa only [hY, hgram] using hasSum_gram X Y

end
end Isoholonomic.Frames.CircleCorrelation
