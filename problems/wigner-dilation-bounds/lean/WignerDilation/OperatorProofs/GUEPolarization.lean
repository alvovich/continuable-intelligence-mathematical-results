import WignerDilation.OperatorProofs.GUEModel

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators

noncomputable section

variable {N : ℕ}

theorem gueMatrix_add (g h : Fin N × Fin N → ℝ) :
    gueMatrix (g + h) = gueMatrix g + gueMatrix h := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · apply Complex.ext <;> simp [gueMatrix, hij, hij.ne, Pi.add_apply, add_div]
  · apply Complex.ext <;> simp [gueMatrix, Pi.add_apply, add_div]
  · apply Complex.ext <;>
      simp [gueMatrix, hji.ne', not_lt.mpr hji.le, Pi.add_apply, add_div, add_comm]

private theorem normalizedTrace_add (A B : Matrix (Fin N) (Fin N) ℂ) :
    normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
  change (Matrix.trace (A + B)).re / _ = (Matrix.trace A).re / _ + (Matrix.trace B).re / _
  rw [Matrix.trace_add, Complex.add_re, add_div]

private theorem normalizedTrace_mul_comm (A B : Matrix (Fin N) (Fin N) ℂ) :
    normalizedTrace (A * B) = normalizedTrace (B * A) := by
  change (Matrix.trace (A * B)).re / _ = (Matrix.trace (B * A)).re / _
  rw [Matrix.trace_mul_comm A B]

/-- The normalized Hilbert–Schmidt product of two real-coordinate GUE matrices. -/
theorem normalizedTrace_gueMatrix_mul (hN : 0 < N) (g h : Fin N × Fin N → ℝ) :
    normalizedTrace (gueMatrix g * gueMatrix h) = (∑ p, g p * h p) / (N : ℝ) ^ 2 := by
  let G := gueMatrix g
  let H := gueMatrix h
  have he : normalizedTrace (gueMatrix (g + h) * gueMatrix (g + h)) =
      normalizedTrace (G * G) + 2 * normalizedTrace (G * H) + normalizedTrace (H * H) := by
    rw [gueMatrix_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    change normalizedTrace (G * G + G * H + (H * G + H * H)) = _
    simp only [normalizedTrace_add, normalizedTrace_mul_comm H G]
    ring
  simp only [G, H, normalizedTrace_gueMatrix_sq hN, Pi.add_apply] at he
  have hs : (∑ p, (g p + h p) ^ 2) =
      (∑ p, g p ^ 2) + 2 * (∑ p, g p * h p) + (∑ p, h p ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, add_div, add_div, mul_div_assoc] at he
  linarith

/-- The real coordinates of a Hermitian matrix in the normalized GUE basis. -/
def gueCoordinatesOf (A : Matrix (Fin N) (Fin N) ℂ) : Fin N × Fin N → ℝ :=
  fun p ↦
    if p.1 = p.2 then Real.sqrt N * (A p.1 p.2).re
    else if p.1 < p.2 then Real.sqrt (2 * N) * (A p.1 p.2).re
    else Real.sqrt (2 * N) * (A p.2 p.1).im

/-- Every Hermitian matrix is reconstructed by its actual real GUE coordinates. -/
theorem gueMatrix_coordinatesOf (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : gueMatrix (gueCoordinatesOf A) = A := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hD : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by positivity)
  have hStar (i j : Fin N) : star (A j i) = A i j := by
    exact congrFun (congrFun hA i) j
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · apply Complex.ext <;>
      simp [gueMatrix, gueCoordinatesOf, h, h.ne, h.ne', not_lt.mpr h.le] <;> field_simp
  · have hd := congrArg Complex.im (hStar i i)
    change -(A i i).im = _ at hd
    have him : (A i i).im = 0 := by linarith
    apply Complex.ext
    · simp [gueMatrix, gueCoordinatesOf]
      field_simp
    · simp [gueMatrix, him]
  · have hre := congrArg Complex.re (hStar i j)
    change (A j i).re = _ at hre
    have him := congrArg Complex.im (hStar i j)
    change -(A j i).im = _ at him
    apply Complex.ext <;>
      simp [gueMatrix, gueCoordinatesOf, h, h.ne, h.ne', not_lt.mpr h.le] <;>
      field_simp <;> nlinarith

end

end WignerDilation.OperatorProofs
