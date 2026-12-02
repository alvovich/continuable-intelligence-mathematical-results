import LowRankFiltering.OjaUniqueness

/-! # The frame defect `W` of the lifted residual

The lifted residual `lifted_residual` contains the frame defect
`W = U̇ - (I - UUᵀ)AU`, written there as `Udot - (A * U - U * (Uᵀ * A * U))`.
For the Oja parameter `ε = 1` the Oja equation makes `W` vanish. In the example of
Theorem 1 the Oja frame stays at `e₁` for every `ε`, so `W = 0` again, while the lifted
noise term `U G_U G_Uᵀ Uᵀ` and `GGᵀ` differ.
-/

namespace LowRankFiltering

open Matrix Set

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]

/-- With `ε = 1` the Oja equation `ε U̇ = (I - UUᵀ)AU` gives `W = 0`. -/
theorem liftedDefect_eq_zero_of_oja_one (A : Matrix n n ℝ) (U Udot : Matrix n r ℝ) {ε : ℝ}
    (hε : ε = 1) (hOja : ε • Udot = (1 - U * Uᵀ) * A * U) :
    Udot - (A * U - U * (Uᵀ * A * U)) = 0 := by
  subst hε
  rw [one_smul] at hOja
  rw [hOja, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᵀ A,
    Matrix.mul_assoc U (Uᵀ * A) U, sub_self]

/-- In the example, for every Oja parameter `ε`, the right Oja frame started at `e₁` has
`W = 0` on the whole interval: its velocity is the Oja vector field, and `U = e₁` there. -/
theorem witness_liftedDefect_eq_zero {T ε : ℝ} (hT : 0 ≤ T) (x : ℝ → Column)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt x (ε⁻¹ • rankOneOjaRhs (plant t) (x t)) t)
    (h0 : x 0 = dominant) :
    ∀ t ∈ Icc 0 T,
      ε⁻¹ • rankOneOjaRhs (plant t) (x t) -
          (plant t * x t - x t * ((x t)ᵀ * plant t * x t)) = 0 := by
  intro t ht
  have hx : x t = dominant := rightOja_remains_dominant hT x hX h0 t ht
  have hrhs : rankOneOjaRhs (plant t) dominant = 0 := dominant_oja_rhs t
  rw [hx, hrhs, smul_zero, zero_sub, neg_eq_zero, Matrix.mul_assoc, plant_dominant,
    dominant_unit, Matrix.mul_one, sub_self]

/-- The reduced noise coefficient `G_U = (Yᵀ U)⁻¹ Yᵀ G` of the example with `U = Y = e₁`. -/
noncomputable def witnessReducedInput : Matrix (Fin 1) (Fin 1) ℝ :=
  (dominantᵀ * dominant)⁻¹ * (dominantᵀ * input)

theorem witnessReducedInput_eq_one : witnessReducedInput = 1 := by
  rw [witnessReducedInput, dominant_unit, dominant_input, inv_one, Matrix.one_mul]

/-- In the example the lifted noise term `U G_U G_Uᵀ Uᵀ` differs from `GGᵀ`:
their entries in position `(2,2)` are `0` and `1`. -/
theorem witness_noise_terms_differ :
    dominant * witnessReducedInput * witnessReducedInputᵀ * dominantᵀ ≠ input * inputᵀ := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [witnessReducedInput_eq_one] at h11
  norm_num [dominant, input, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_three] at h11

end LowRankFiltering
