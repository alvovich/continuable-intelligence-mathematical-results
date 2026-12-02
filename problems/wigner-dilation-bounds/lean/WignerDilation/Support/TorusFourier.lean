import Mathlib.Analysis.Fourier.AddCircleMulti
import WignerDilation.Support.MatrixFourier

/-! # Matrix Parseval identities on the normalized unit torus -/

namespace WignerDilation.Support.TorusFourier

open scoped BigOperators ComplexConjugate
open MeasureTheory UnitAddTorus

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

/-- Parseval for continuous scalar functions and the actual normalized Haar integral. -/
theorem hasSum_product (f g : C(UnitAddTorus d, ℂ)) :
    HasSum (fun n => conj (mFourierCoeff f n) * mFourierCoeff g n)
      (∫ x, conj (f x) * g x) := by
  have h := hasSum_prod_mFourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 volume ℂ f)
    (ContinuousMap.toLp (E := ℂ) 2 volume ℂ g)
  simp only [mFourierCoeff_toLp] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume f,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g] with x hf hg
  rw [hf, hg]

variable {N Q : Type*} [Fintype N]

/-- Fourier coefficients of the matrix-valued frame, entry by entry. -/
noncomputable def coefficient (X : N → Q → C(UnitAddTorus d, ℂ))
    (n : d → ℤ) : Matrix N Q ℂ := fun r i => mFourierCoeff (X r i) n

/-- The integrated cross Gram matrix of two frame-valued functions. -/
noncomputable def integratedGram (X Y : N → Q → C(UnitAddTorus d, ℂ)) : Matrix Q Q ℂ :=
  fun i j => ∫ x, ∑ r, conj (X r i x) * Y r j x

/-- Matrix Parseval, with no smoothness or normalization hypothesis. -/
theorem hasSum_gram (X Y : N → Q → C(UnitAddTorus d, ℂ)) :
    HasSum (fun n => (coefficient X n).conjTranspose * coefficient Y n)
      (integratedGram X Y) := by
  exact MatrixFourier.hasSum_gram volume (fun r i => X r i) (fun r i => Y r i)
    (coefficient X) (coefficient Y) (fun r i j => hasSum_product (X r i) (Y r j))
    (fun r i j => ((map_continuous (X r i)).star.mul
      (map_continuous (Y r j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

/-- The actual matrix at a point of the torus. -/
def value (X : N → Q → C(UnitAddTorus d, ℂ)) (x : UnitAddTorus d) : Matrix N Q ℂ :=
  fun r i => X r i x

/-- Normalized pointwise frames have Fourier weights summing exactly to the identity. -/
theorem hasSum_weights [DecidableEq Q] (X : N → Q → C(UnitAddTorus d, ℂ))
    (hX : ∀ x, (value X x).conjTranspose * value X x = 1) :
    HasSum (fun n => (coefficient X n).conjTranspose * coefficient X n) 1 := by
  classical
  convert hasSum_gram X X using 1
  ext i j
  change (1 : Matrix Q Q ℂ) i j = ∫ x, ∑ r, conj (X r i x) * X r j x
  have h (x : UnitAddTorus d) : (∑ r, conj (X r i x) * X r j x) = (1 : Matrix Q Q ℂ) i j := by
    simpa [value, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hX x) i) j
  simp_rw [h]
  simp

end

end WignerDilation.Support.TorusFourier
