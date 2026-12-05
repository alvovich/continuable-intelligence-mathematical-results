import ChebyshevRegularization.Exchange
import ChebyshevRegularization.Sanity

set_option autoImplicit false

/-!
# The exchange in the example of the TruReTuring dossier

`P = diag(1, 0)`, `Λ = (1/2, -1/2; 0, 1)`, `y = (1, 0) = Λ w` with `w = (2, 0)` and `ε = η = 1`.
The exchange of the two maps turns the data into the model map `Λ`, the observation `f ↦ f₁` and
the datum `2`. The feasible set of the original data has the Chebyshev center `(3/5, -1/5)`, the
exchanged one has the center `w - (3/5, -1/5) = (7/5, 1/5)`, and neither center is a limit of
regularizers.
-/

namespace ChebyshevRegularization

open Metric

section SwapExample

/-- The model map `diag(1, 0)` of the example. -/
noncomputable def swapP : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin !![1, 0; 0, 0]

/-- The observation map `(1/2, -1/2; 0, 1)` of the example. -/
noncomputable def swapΛ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin !![1 / 2, -1 / 2; 0, 1]

/-- The observation `f ↦ f₁` after the exchange. -/
noncomputable def swapObs : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  Matrix.toEuclideanLin !![1, 0]

/-- The datum `2` after the exchange. -/
noncomputable def swapDatum : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]

theorem swapP_apply_zero (f : EuclideanSpace ℝ (Fin 2)) : swapP f 0 = f 0 := by
  simp [swapP, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]

theorem swapP_apply_one (f : EuclideanSpace ℝ (Fin 2)) : swapP f 1 = 0 := by
  simp [swapP, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]

theorem swapΛ_apply_zero (f : EuclideanSpace ℝ (Fin 2)) : swapΛ f 0 = (f 0 - f 1) / 2 := by
  simp [swapΛ, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  ring

theorem swapΛ_apply_one (f : EuclideanSpace ℝ (Fin 2)) : swapΛ f 1 = f 1 := by
  simp [swapΛ, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]

theorem norm_sq_fin_two (f : EuclideanSpace ℝ (Fin 2)) : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem norm_swapP_sq (f : EuclideanSpace ℝ (Fin 2)) : ‖swapP f‖ ^ 2 = f 0 ^ 2 := by
  rw [norm_sq_fin_two, swapP_apply_zero, swapP_apply_one]; ring

theorem norm_swap_residual_sq (f : EuclideanSpace ℝ (Fin 2)) :
    ‖planePoint 1 0 - swapΛ f‖ ^ 2 = (1 - (f 0 - f 1) / 2) ^ 2 + f 1 ^ 2 := by
  rw [norm_sq_fin_two]
  simp only [PiLp.sub_apply, planePoint_zero, planePoint_one, swapΛ_apply_zero, swapΛ_apply_one]
  ring

theorem norm_swapΛ_sq (g : EuclideanSpace ℝ (Fin 2)) :
    ‖swapΛ g‖ ^ 2 = ((g 0 - g 1) / 2) ^ 2 + g 1 ^ 2 := by
  rw [norm_sq_fin_two, swapΛ_apply_zero, swapΛ_apply_one]

theorem norm_swapP_exchanged (g : EuclideanSpace ℝ (Fin 2)) :
    ‖swapP (planePoint 2 0) - swapP g‖ = ‖swapDatum - swapObs g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_fin_two, EuclideanSpace.norm_sq_eq]
  simp [PiLp.sub_apply, swapP_apply_zero, swapP_apply_one, swapObs, swapDatum,
    Matrix.toLpLin_apply, Matrix.vecHead]

theorem mem_swap (f : EuclideanSpace ℝ (Fin 2)) :
    f ∈ feasible swapP swapΛ (planePoint 1 0) 1 1 ↔
      f 0 ^ 2 ≤ 1 ∧ (1 - (f 0 - f 1) / 2) ^ 2 + f 1 ^ 2 ≤ 1 := by
  change (‖swapP f‖ ≤ 1 ∧ ‖planePoint 1 0 - swapΛ f‖ ≤ 1) ↔ _
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg _), norm_swapP_sq,
    norm_swap_residual_sq]

theorem swap_datum_eq : planePoint 1 0 = swapΛ (planePoint 2 0) := by
  ext i
  fin_cases i
  · simp [swapΛ_apply_zero]
  · simp [swapΛ_apply_one]

theorem swap_point_sub :
    planePoint 2 0 - planePoint (3 / 5) (-1 / 5) = planePoint (7 / 5) (1 / 5) := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- After the exchange the two forms of the observation agree: `‖P w - P g‖ = |2 - g₁|`. -/
theorem swap_feasible_eq :
    feasible swapΛ swapP (swapP (planePoint 2 0)) 1 1 = feasible swapΛ swapObs swapDatum 1 1 := by
  ext g
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [norm_swapP_exchanged]

theorem swap_regularizers_eq :
    regularizers swapΛ swapP (swapP (planePoint 2 0)) = regularizers swapΛ swapObs swapDatum := by
  have h : ∀ τ g, objective swapΛ swapP (swapP (planePoint 2 0)) τ g =
      objective swapΛ swapObs swapDatum τ g := by
    intro τ g
    simp only [objective, norm_swapP_exchanged]
  unfold regularizers
  simp only [h]

/-- The feasible set of the original data has the Chebyshev center `(3/5, -1/5)`: the three points
`(1, -1)`, `(1, 3/5)`, `(-1/5, -3/5)` of the set lie on the boundary circle, and the center is
their convex combination with the weights `1/4`, `5/12`, `1/3`. -/
theorem swap_center : IsChebyshevCenter (feasible swapP swapΛ (planePoint 1 0) 1 1)
    (planePoint (3 / 5) (-1 / 5)) := by
  have hd : ∀ f g : EuclideanSpace ℝ (Fin 2),
      ‖f - g‖ ^ 2 = (f 0 - g 0) ^ 2 + (f 1 - g 1) ^ 2 := by
    intro f g
    rw [norm_sq_fin_two]
    simp
  refine ⟨√(4 / 5), fun f hf => ?_, fun c' r' h => ?_⟩
  · rw [mem_swap] at hf
    obtain ⟨h1, h2⟩ := hf
    rw [mem_closedBall, dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hd]
    simp only [planePoint_zero, planePoint_one]
    have hf0 : 0 ≤ 1 - f 0 := by nlinarith
    have hlin : 0 ≤ 1 + 2 * f 0 + f 1 := by
      nlinarith [sq_nonneg (3 * (1 - (f 0 - f 1) / 2) + 4 * f 1)]
    nlinarith [mul_nonneg hf0 hlin]
  · have hp : ∀ a b : ℝ, planePoint a b ∈ feasible swapP swapΛ (planePoint 1 0) 1 1 →
        (a - c' 0) ^ 2 + (b - c' 1) ^ 2 ≤ r' ^ 2 := by
      intro a b hab
      have hb := mem_closedBall.1 (h hab)
      rw [dist_eq_norm] at hb
      have h0 : 0 ≤ ‖planePoint a b - c'‖ := norm_nonneg _
      have := pow_le_pow_left₀ h0 hb 2
      rwa [hd, planePoint_zero, planePoint_one] at this
    have h1 := hp 1 (-1) (by rw [mem_swap]; norm_num)
    have h2 := hp 1 (3 / 5) (by rw [mem_swap]; norm_num)
    have h3 := hp (-1 / 5) (-3 / 5) (by rw [mem_swap]; norm_num)
    have hm : planePoint 1 (-1) ∈ feasible swapP swapΛ (planePoint 1 0) 1 1 := by
      rw [mem_swap]; norm_num
    have hr : 0 ≤ r' := dist_nonneg.trans (mem_closedBall.1 (h hm))
    have hsq : 4 / 5 ≤ r' ^ 2 := by
      nlinarith [sq_nonneg (3 / 5 - c' 0), sq_nonneg (-1 / 5 - c' 1)]
    calc √(4 / 5) ≤ √(r' ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r' := Real.sqrt_sq hr

/-- Every regularizer of the original data lies on the line `f₀ - 5 f₁ = 2`: the derivative along
the kernel `(0, 1)` of `P` vanishes. -/
theorem swap_regularizer_line {c : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ regularizers swapP swapΛ (planePoint 1 0)) : c 0 - 5 * c 1 = 2 := by
  obtain ⟨τ, h0, h1, hmin⟩ := hc
  have h := hmin (planePoint (c 0) (c 1 - 2 / 5 * (1 - (c 0 - c 1) / 2 + 2 * c 1)))
  simp only [objective, norm_swapP_sq, norm_swap_residual_sq, planePoint_zero,
    planePoint_one] at h
  have key : τ * (1 - (c 0 - c 1) / 2 + 2 * c 1) ^ 2 ≤ 0 := by nlinarith [h]
  have hsq : (1 - (c 0 - c 1) / 2 + 2 * c 1) ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos h0 hcon]
  have hD := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  linarith

/-- Every regularizer of the exchanged data lies on the line `g₀ = 5 g₁`. -/
theorem swap_exchanged_line {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ regularizers swapΛ swapObs swapDatum) : g 0 = 5 * g 1 := by
  rw [← swap_regularizers_eq] at hg
  have hc : planePoint 2 0 - g ∈ regularizers swapP swapΛ (swapΛ (planePoint 2 0)) :=
    (regularizers_exchange swapP swapΛ (planePoint 2 0) (planePoint 2 0 - g)).2
      (by rwa [sub_sub_cancel])
  rw [← swap_datum_eq] at hc
  have h := swap_regularizer_line hc
  simp only [PiLp.sub_apply, planePoint_zero, planePoint_one] at h
  linarith

/-- The example of the TruReTuring dossier: `P = diag(1, 0)`, `Λ = (1/2, -1/2; 0, 1)`,
`y = (1, 0) = Λ w` with `w = (2, 0)`, `ε = η = 1`. The exchange of `prop:exchange`
(`feasible_exchange`, `regularizers_exchange`, `center_exchange`) gives the model map `Λ`, the
observation `f ↦ f₁` and the datum `2`, with the Chebyshev center `w - (3/5, -1/5) = (7/5, 1/5)`;
the center `(3/5, -1/5)` of the original set and the center `(7/5, 1/5)` of the exchanged set are
not limits of the regularizers of their data. -/
theorem swap_example :
    planePoint 1 0 = swapΛ (planePoint 2 0) ∧
    (∀ f, f ∈ feasible swapP swapΛ (planePoint 1 0) 1 1 ↔
      planePoint 2 0 - f ∈ feasible swapΛ swapObs swapDatum 1 1) ∧
    (∀ c, c ∈ regularizers swapP swapΛ (planePoint 1 0) ↔
      planePoint 2 0 - c ∈ regularizers swapΛ swapObs swapDatum) ∧
    IsChebyshevCenter (feasible swapP swapΛ (planePoint 1 0) 1 1) (planePoint (3 / 5) (-1 / 5)) ∧
    IsChebyshevCenter (feasible swapΛ swapObs swapDatum 1 1)
      (planePoint 2 0 - planePoint (3 / 5) (-1 / 5)) ∧
    planePoint 2 0 - planePoint (3 / 5) (-1 / 5) = planePoint (7 / 5) (1 / 5) ∧
    planePoint (3 / 5) (-1 / 5) ∉ closure (regularizers swapP swapΛ (planePoint 1 0)) ∧
    planePoint (7 / 5) (1 / 5) ∉ closure (regularizers swapΛ swapObs swapDatum) := by
  refine ⟨swap_datum_eq, fun f => ?_, fun c => ?_, swap_center, ?_, swap_point_sub, ?_, ?_⟩
  · rw [swap_datum_eq, feasible_exchange, swap_feasible_eq]
  · rw [swap_datum_eq, regularizers_exchange, swap_regularizers_eq]
  · have h := center_exchange swapP swapΛ (planePoint 2 0) (planePoint (3 / 5) (-1 / 5)) 1 1
      (swap_datum_eq ▸ swap_center)
    rwa [swap_feasible_eq] at h
  · intro h
    have hclosed : IsClosed {f : EuclideanSpace ℝ (Fin 2) | f 0 - 5 * f 1 = 2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h' : (3 / 5 : ℝ) - 5 * (-1 / 5) = 2 :=
      closure_minimal (fun f hf => swap_regularizer_line hf) hclosed h
    norm_num at h'
  · intro h
    have hclosed : IsClosed {g : EuclideanSpace ℝ (Fin 2) | g 0 = 5 * g 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h' : (7 / 5 : ℝ) = 5 * (1 / 5) :=
      closure_minimal (fun g hg => swap_exchanged_line hg) hclosed h
    norm_num at h'

end SwapExample

end ChebyshevRegularization
