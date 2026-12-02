import Isoholonomic.Frames.CircleFrames

/-! # Neighboring Fourier correlations from the actual frame normalization -/

namespace Isoholonomic.Frames.CircleCorrelation

open MeasureTheory AddCircle Matrix CircleFrames
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Modulation shifts the genuine Fourier coefficients. -/
theorem coefficient_modulation (f : C(UnitAddCircle, ℂ)) (k n : ℤ) :
    fourierCoeff (fourier k * f : C(UnitAddCircle, ℂ)) n = fourierCoeff f (n - k) := by
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [] with s
  change fourier (-n) s * (fourier k s * f s) = fourier (-(n - k)) s * f s
  rw [← mul_assoc, ← fourier_add]
  rw [show -n + k = -(n - k) by ring]

/-- A nonconstant circle character has zero Haar integral. -/
theorem integral_character (k : ℤ) (hk : k ≠ 0) :
    (∫ s : UnitAddCircle, fourier k s ∂haarAddCircle) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  simpa [fourierCoeff, hk] using h

variable {N Q : Type*} [Fintype N] [DecidableEq Q]

/-- Pointwise normalization forces each nonzero Fourier correlation to vanish.
Continuity suffices; no smoothness, derivative, or prescribed connection is needed. -/
theorem hasSum_shifted (X : Curve N Q)
    (hX : ∀ s, (value X s).conjTranspose * value X s = 1) (k : ℤ) (hk : k ≠ 0) :
    HasSum (fun n => (coefficient X n).conjTranspose * coefficient X (n + k)) 0 := by
  let Y : Curve N Q := fun r i => fourier (-k) * X r i
  have hY (n : ℤ) : coefficient Y n = coefficient X (n + k) := by
    ext r i
    simpa only [Y, coefficient, sub_neg_eq_add] using coefficient_modulation (X r i) (-k) n
  have hgram : gramIntegral X Y = 0 := by
    ext i j
    change (∫ s, ∑ r, conj (X r i s) * (fourier (-k) s * X r j s)
      ∂haarAddCircle) = 0
    have he (s : UnitAddCircle) :
        (∑ r, conj (X r i s) * (fourier (-k) s * X r j s)) =
          fourier (-k) s * (1 : Matrix Q Q ℂ) i j := by
      have hn := congrFun (congrFun (hX s) i) j
      change (∑ r, conj (X r i s) * X r j s) = (1 : Matrix Q Q ℂ) i j at hn
      rw [← hn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    simp_rw [he]
    rw [integral_mul_const, integral_character (-k) (neg_ne_zero.mpr hk), zero_mul]
  simpa only [hY, hgram] using hasSum_gram X Y

/-- The exact neighboring correlation used by the dimension-shortage bound. -/
theorem hasSum_neighbor (X : Curve N Q)
    (hX : ∀ s, (value X s).conjTranspose * value X s = 1) :
    HasSum (fun n => (coefficient X n).conjTranspose * coefficient X (n + 1)) 0 :=
  hasSum_shifted X hX 1 (by norm_num)

end

end Isoholonomic.Frames.CircleCorrelation
