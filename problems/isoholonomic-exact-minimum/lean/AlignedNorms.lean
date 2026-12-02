import FourModeWitness

namespace IsoholonomicVerification.FourMode
open Matrix
open scoped ComplexConjugate

/-- The four coefficient matrices after choosing bases along the two aligned row directions. -/
def alignedA (a : ℂ) : Matrix (Fin 3) (Fin 2) ℂ := !![a, 0; 0, 0; 0, 0]
def alignedB (b x : ℂ) : Matrix (Fin 3) (Fin 2) ℂ := !![0, b; 0, 0; x, 0]
def alignedC (c y : ℂ) : Matrix (Fin 3) (Fin 2) ℂ := !![0, 0; c, 0; 0, y]
def alignedD (d : ℂ) : Matrix (Fin 3) (Fin 2) ℂ := !![0, 0; 0, d; 0, 0]

/-- All aligned solutions of the finite harmonic equations have the same endpoint weights. -/
theorem aligned_endpoint_weights (a b c d x y : ℂ)
    (h : Conditions (alignedA a) (alignedB b x) (alignedC c y) (alignedD d)) :
    Complex.normSq a = 1/16 ∧ Complex.normSq d = 1/16 := by
  have hgram0 := congrFun (congrFun h.gram 0) 0
  have hgram1 := congrFun (congrFun h.gram 1) 1
  have hmom0 := congrFun (congrFun h.moment 0) 0
  have hmom1 := congrFun (congrFun h.moment 1) 1
  obtain ⟨_, _, _, hcross, hweight⟩ := cross_identities h
  have hcross01 := congrFun (congrFun hcross 0) 1
  have hweight01 := congrFun (congrFun hweight 0) 1
  norm_num [alignedA, alignedB, alignedC, alignedD, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, two_zsmul, Matrix.add_apply, Matrix.smul_apply, Matrix.ofNat_apply,
    Complex.conj_ofNat] at hgram0 hgram1 hmom0 hmom1 hcross01 hweight01
  -- Take real parts of the diagonal equations.
  have rg0 := congrArg Complex.re hgram0
  have rg1 := congrArg Complex.re hgram1
  have rm0 := congrArg Complex.re hmom0
  have rm1 := congrArg Complex.re hmom1
  rw [show conj a * a = (Complex.normSq a : ℂ) by rw [mul_comm, Complex.mul_conj],
      show conj x * x = (Complex.normSq x : ℂ) by rw [mul_comm, Complex.mul_conj],
      show conj c * c = (Complex.normSq c : ℂ) by rw [mul_comm, Complex.mul_conj]] at rg0
  rw [show conj b * b = (Complex.normSq b : ℂ) by rw [mul_comm, Complex.mul_conj],
      show conj y * y = (Complex.normSq y : ℂ) by rw [mul_comm, Complex.mul_conj],
      show conj d * d = (Complex.normSq d : ℂ) by rw [mul_comm, Complex.mul_conj]] at rg1
  rw [show conj a * a = (Complex.normSq a : ℂ) by rw [mul_comm, Complex.mul_conj],
      show conj c * c = (Complex.normSq c : ℂ) by rw [mul_comm, Complex.mul_conj]] at rm0
  rw [show conj y * y = (Complex.normSq y : ℂ) by rw [mul_comm, Complex.mul_conj],
      show conj d * d = (Complex.normSq d : ℂ) by rw [mul_comm, Complex.mul_conj]] at rm1
  norm_num [two_zsmul, Complex.add_re, Complex.neg_re, Complex.div_re] at rg0 rg1 rm0 rm1
  have hb : Complex.normSq b = 1/2 + Complex.normSq d := by linarith
  have hc : Complex.normSq c = 1/2 + Complex.normSq a := by linarith
  have hx : Complex.normSq x = 1/2 - 2 * Complex.normSq a := by linarith
  have hy : Complex.normSq y = 1/2 - 2 * Complex.normSq d := by linarith
  have ns₁ := congrArg Complex.normSq hcross01
  have ns₂ := congrArg Complex.normSq hweight01
  simp [Complex.normSq_mul] at ns₁
  simp [Complex.normSq_mul] at ns₂
  rw [hb, hc] at ns₁
  have hu : Complex.normSq a = Complex.normSq d := by nlinarith
  rw [hx, hy, hc, ← hu] at ns₂
  have ha : Complex.normSq a = 1/16 := by nlinarith
  exact ⟨ha, hu ▸ ha⟩

/-- Energy computed directly from the endpoint coefficients in the aligned basis. -/
theorem aligned_excess (a b c d x y : ℂ)
    (h : Conditions (alignedA a) (alignedB b x) (alignedC c y) (alignedD d)) :
    (2 : ℂ) * ((alignedA a)ᴴ * alignedA a + (alignedD d)ᴴ * alignedD d).trace = 1/4 := by
  obtain ⟨ha, hd⟩ := aligned_endpoint_weights a b c d x y h
  norm_num [alignedA, alignedD, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.add_apply]
  rw [show conj a * a = (Complex.normSq a : ℂ) by rw [mul_comm, Complex.mul_conj],
    show conj d * d = (Complex.normSq d : ℂ) by rw [mul_comm, Complex.mul_conj], ha, hd]
  norm_num

end IsoholonomicVerification.FourMode
