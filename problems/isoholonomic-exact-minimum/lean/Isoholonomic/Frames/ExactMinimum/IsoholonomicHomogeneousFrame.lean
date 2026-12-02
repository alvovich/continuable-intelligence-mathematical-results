import Isoholonomic.Frames.IsoholonomicWitnessLength

/-! # Generic homogeneous-frame lemmas extracted from R1L1. -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
  IsoholonomicInvariance IsoholonomicWitness IsoholonomicWitnessLength
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

noncomputable section

/-! ### The unit complex number `exp (i c s)`: the group law -/

theorem E_add (a b s : ℝ) : E (a + b) s = E a s * E b s := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_E (c s : ℝ) : conj (E c s) = E (-c) s := by
  unfold E
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem E_zero_left (s : ℝ) : E 0 s = 1 := by
  rw [E, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem conj_E_mul_E (a b s : ℝ) : conj (E a s) * E b s = E (b - a) s := by
  rw [conj_E, ← E_add]
  congr 1
  ring

theorem E_pi_one : E Real.pi 1 = -1 := by
  rw [E_eq, Complex.ofReal_one, mul_one]
  exact Complex.exp_pi_mul_I

theorem E_neg_pi_one : E (-Real.pi) 1 = -1 := by
  rw [← conj_E, E_pi_one, map_neg, map_one]

theorem E_neg_two_pi_one : E (-(2 * Real.pi)) 1 = 1 := by
  rw [← conj_E, E_two_pi_one, map_one]

/-! ### The homogeneous frame -/

theorem conjTranspose_conj {ι κ : Type*} (M : Matrix ι κ ℂ) (j : κ) (r : ι) :
    Mᴴ j r = conj (M r j) := rfl

/-- The homogeneous frame `exp (i t X) A exp (-i t Y)` with `X = diag x`, `Y = diag y`. -/
def homFrame {ι κ : Type*} (A : Matrix ι κ ℂ) (x : ι → ℝ) (y : κ → ℝ) (t : ℝ) : Matrix ι κ ℂ :=
  Matrix.of fun r j => A r j * E (x r - y j) t

/-- The derivative of the homogeneous frame. -/
def homFrameDeriv {ι κ : Type*} (A : Matrix ι κ ℂ) (x : ι → ℝ) (y : κ → ℝ) (t : ℝ) :
    Matrix ι κ ℂ :=
  Matrix.of fun r j => ((x r - y j : ℝ) : ℂ) * Complex.I * (A r j * E (x r - y j) t)

section Frame

variable {ι κ : Type*} (A : Matrix ι κ ℂ) (x : ι → ℝ) (y : κ → ℝ)

theorem hasDerivAt_homFrame (t : ℝ) (r : ι) (j : κ) :
    HasDerivAt (fun u => homFrame A x y u r j) (homFrameDeriv A x y t r j) t := by
  simp only [homFrame, homFrameDeriv, Matrix.of_apply]
  exact ((hasDerivAt_E (x r - y j) t).const_mul (A r j)).congr_deriv (by ring)

theorem continuous_homFrameDeriv (r : ι) (j : κ) :
    Continuous fun t => homFrameDeriv A x y t r j := by
  simp only [homFrameDeriv, Matrix.of_apply]
  exact continuous_const.mul (continuous_const.mul (continuous_E _))

theorem homFrameDeriv_eq (t : ℝ) (r : ι) (j : κ) :
    homFrameDeriv A x y t r j = ((x r : ℂ) - (y j : ℂ)) * Complex.I * homFrame A x y t r j := by
  simp only [homFrame, homFrameDeriv, Matrix.of_apply, Complex.ofReal_sub]

/-- The entries of `Fᴴ F`, one row index at a time: the phases of the rows cancel. -/
theorem conj_homFrame_mul (t : ℝ) (r : ι) (j j' : κ) :
    conj (homFrame A x y t r j) * homFrame A x y t r j' =
      E (y j - y j') t * (conj (A r j) * A r j') := by
  have h : conj (E (x r - y j) t) * E (x r - y j') t = E (y j - y j') t := by
    rw [conj_E_mul_E]
    congr 1
    ring
  simp only [homFrame, Matrix.of_apply, map_mul]
  linear_combination (conj (A r j) * A r j') * h

theorem homFrame_zero : homFrame A x y 0 = A := by
  ext r j
  rw [homFrame, Matrix.of_apply, E_zero, mul_one]

end Frame

section Loop

variable {ι κ : Type*} {A : Matrix ι κ ℂ} {x : ι → ℝ} {y : κ → ℝ}

theorem gram_entry [Fintype ι] [DecidableEq κ] (hA : Aᴴ * A = 1) (j j' : κ) :
    ∑ r, conj (A r j) * A r j' = (1 : Matrix κ κ ℂ) j j' := by
  rw [← hA, Matrix.mul_apply]
  rfl

/-- `Aᴴ A = 1` gives `F(t)ᴴ F(t) = 1`. -/
theorem homFrame_frame [Fintype ι] [DecidableEq κ] (hA : Aᴴ * A = 1) (x : ι → ℝ) (y : κ → ℝ)
    (t : ℝ) :
    (homFrame A x y t)ᴴ * homFrame A x y t = 1 := by
  ext j j'
  rw [Matrix.mul_apply]
  calc ∑ r, (homFrame A x y t)ᴴ j r * homFrame A x y t r j'
      = ∑ r, E (y j - y j') t * (conj (A r j) * A r j') :=
        Finset.sum_congr rfl fun r _ => by
          rw [conjTranspose_conj]
          exact conj_homFrame_mul A x y t r j j'
    _ = E (y j - y j') t * (1 : Matrix κ κ ℂ) j j' := by rw [← Finset.mul_sum, gram_entry hA]
    _ = (1 : Matrix κ κ ℂ) j j' := by
        by_cases h : j = j'
        · rw [h, sub_self, E_zero_left, one_mul]
        · rw [Matrix.one_apply_ne h, mul_zero]

/-- `Aᴴ A = 1` and `Aᴴ X A = Y` give `F(t)ᴴ F'(t) = 0`: the frame is horizontal. -/
theorem homFrame_horizontal [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hA : Aᴴ * A = 1)
    (hH : Aᴴ * (diagonal (fun r => (x r : ℂ)) * A) = diagonal fun j => (y j : ℂ)) (t : ℝ) :
    (homFrame A x y t)ᴴ * homFrameDeriv A x y t = 0 := by
  ext j j'
  have hH' : ∑ r, conj (A r j) * ((x r : ℂ) * A r j') =
      (diagonal fun j => (y j : ℂ)) j j' := by
    rw [← hH, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.diagonal_mul, conjTranspose_conj]
  rw [Matrix.mul_apply, Matrix.zero_apply]
  calc ∑ r, (homFrame A x y t)ᴴ j r * homFrameDeriv A x y t r j'
      = ∑ r, Complex.I * E (y j - y j') t * (conj (A r j) * ((x r : ℂ) * A r j') -
          (y j' : ℂ) * (conj (A r j) * A r j')) :=
        Finset.sum_congr rfl fun r _ => by
          rw [conjTranspose_conj, homFrameDeriv_eq]
          linear_combination ((x r : ℂ) - (y j' : ℂ)) * Complex.I *
            conj_homFrame_mul A x y t r j j'
    _ = Complex.I * E (y j - y j') t * ((diagonal fun j => (y j : ℂ)) j j' -
          (y j' : ℂ) * (1 : Matrix κ κ ℂ) j j') := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hH', gram_entry hA]
    _ = 0 := by
        by_cases h : j = j'
        · rw [h, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          ring
        · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, mul_zero, sub_self, mul_zero]

/-- `exp (i x r) = 1` for every row gives `F(1) = F(0) · diag (exp (-i y j))`. -/
theorem homFrame_one [Fintype κ] [DecidableEq κ] (hx : ∀ r, E (x r) 1 = 1) (A : Matrix ι κ ℂ)
    (y : κ → ℝ) :
    homFrame A x y 1 = A * diagonal fun j => E (-(y j)) 1 := by
  ext r j
  rw [Matrix.mul_diagonal, homFrame, Matrix.of_apply, sub_eq_add_neg, E_add, hx, one_mul]

/-- The holonomy of the homogeneous frame is `diag (exp (-i y j))`. -/
theorem homFrame_holonomy [Fintype ι] [Finite κ] [DecidableEq κ] (hA : Aᴴ * A = 1)
    (hx : ∀ r, E (x r) 1 = 1) (y : κ → ℝ) :
    holonomy (homFrame A x y) = diagonal fun j => E (-(y j)) 1 := by
  have := Fintype.ofFinite κ
  rw [holonomy, homFrame_zero, homFrame_one hx, ← Matrix.mul_assoc, hA, Matrix.one_mul]

theorem homFrame_closed [Fintype κ] (hx : ∀ r, E (x r) 1 = 1) (A : Matrix ι κ ℂ) (y : κ → ℝ) :
    homFrame A x y 1 * (homFrame A x y 1)ᴴ = homFrame A x y 0 * (homFrame A x y 0)ᴴ := by
  classical
  have hD : (diagonal fun j => E (-(y j)) 1) * (diagonal fun j => E (-(y j)) 1)ᴴ =
      (1 : Matrix κ κ ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    change E (-(y j)) 1 * conj (E (-(y j)) 1) = 1
    rw [mul_comm]
    exact conj_E_mul _ _
  rw [homFrame_zero, homFrame_one hx, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), hD, Matrix.one_mul]

/-- **The homogeneous loop.** An isometry `A` whose compression of `X = diag x` is `Y = diag y`,
with `exp (i x r) = 1` for every row, gives a closed horizontal loop. -/
theorem homogeneous_loop [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hA : Aᴴ * A = 1)
    (hH : Aᴴ * (diagonal (fun r => (x r : ℂ)) * A) = diagonal fun j => (y j : ℂ))
    (hx : ∀ r, E (x r) 1 = 1) :
    HorizontalLoop (fun t => homFrame A x y t * (homFrame A x y t)ᴴ)
      (fun t => homFrameDeriv A x y t * (homFrame A x y t)ᴴ +
        homFrame A x y t * (homFrameDeriv A x y t)ᴴ)
      (homFrame A x y) (homFrameDeriv A x y) :=
  horizontalLoop_of_frame (homFrame A x y) (homFrameDeriv A x y) (hasDerivAt_homFrame A x y)
    (continuous_homFrameDeriv A x y) (homFrame_frame hA x y) (homFrame_horizontal hA hH)
    (homFrame_closed hx A y)

/-- The squared speed of the homogeneous frame, constant in time. -/
theorem homFrameDeriv_trace [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (x : ι → ℝ) (y : κ → ℝ)
    (t : ℝ) :
    ((homFrameDeriv A x y t)ᴴ * homFrameDeriv A x y t).trace.re =
      ∑ j, ∑ r, (x r - y j) ^ 2 * Complex.normSq (A r j) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : (homFrameDeriv A x y t)ᴴ j r * homFrameDeriv A x y t r j =
      (((x r - y j) ^ 2 * Complex.normSq (A r j) : ℝ) : ℂ) := by
    have hE := conj_E_mul (x r - y j) t
    rw [conjTranspose_conj]
    simp only [homFrameDeriv, Matrix.of_apply, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination
      (-((x r : ℂ) - (y j : ℂ)) ^ 2 * (conj (A r j) * A r j) * (Complex.I * Complex.I)) * hE -
        ((x r : ℂ) - (y j : ℂ)) ^ 2 * (conj (A r j) * A r j) * Complex.I_mul_I
  rw [h, Complex.ofReal_re]

/-- **The length of a homogeneous loop**: the square root of the constant squared speed. -/
theorem homogeneous_length [Fintype ι] [Fintype κ] [DecidableEq κ] {Q Q' : ℝ → Matrix ι ι ℂ}
    (hL : HorizontalLoop Q Q' (homFrame A x y) (homFrameDeriv A x y)) :
    length Q' = Real.sqrt (∑ j, ∑ r, (x r - y j) ^ 2 * Complex.normSq (A r j)) := by
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt ((1 / 2 : ℝ) * (Q' t * Q' t).trace.re) =
      Real.sqrt (∑ j, ∑ r, (x r - y j) ^ 2 * Complex.normSq (A r j)) := fun t ht => by
    rw [hL.speed_eq ht, homFrameDeriv_trace]
  rw [length, intervalIntegral.integral_congr
      (g := fun _ => Real.sqrt (∑ j, ∑ r, (x r - y j) ^ 2 * Complex.normSq (A r j)))
      (fun t ht => hspeed t (by rwa [uIcc_of_le zero_le_one] at ht)),
    intervalIntegral.integral_const, sub_zero, one_smul]

end Loop

end

end Isoholonomic.Frames.IsoholonomicHomogeneous
