import QuantumOutputControl.Cells
import QuantumOutputControl.FixedPoint

/-! # A fixed-cell reachability theorem with the ball fixed point discharged -/

namespace QuantumOutputControl

open Matrix
open scoped BigOperators Matrix

variable {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]

/-- Weighted physical amplitude energy equals the squared norm of orthonormal coordinates. -/
theorem physical_amplitude_energy (length : p → ℝ) (hlength : ∀ c, 0 < length c)
    (a : EuclideanSpace ℝ p) :
    (∑ c, length c * (a c / Real.sqrt (length c)) ^ 2) = ‖a‖ ^ 2 := by
  have hnorm := dot_self_norm a.ofLp
  rw [WithLp.toLp_ofLp] at hnorm
  rw [← hnorm, dotProduct]
  apply Finset.sum_congr rfl
  intro c _
  rw [div_pow, Real.sq_sqrt (hlength c).le, pow_two]
  field_simp [(hlength c).ne']

/-- The explicit matrix right inverse is continuous on the entire finite output space. -/
theorem continuous_cell_right_inverse (K : Matrix m p ℝ) :
    Continuous (fun z : EuclideanSpace ℝ m =>
      (WithLp.toLp 2 (rightInverse K z.ofLp) : EuclideanSpace ℝ p)) := by
  have hfun : (fun z : EuclideanSpace ℝ m =>
      (WithLp.toLp 2 (rightInverse K z.ofLp) : EuclideanSpace ℝ p)) =
      ⇑(Matrix.toEuclideanLin (Kᵀ * (gramian K)⁻¹)) := by
    funext z
    change WithLp.toLp 2 (Kᵀ *ᵥ ((gramian K)⁻¹ *ᵥ z.ofLp)) =
      WithLp.toLp 2 ((Kᵀ * (gramian K)⁻¹) *ᵥ z.ofLp)
    rw [Matrix.mulVec_mulVec]
  rw [hfun]
  exact LinearMap.continuous_of_finiteDimensional _

/-- A reachable output ball under separate cell-amplitude constraints. -/
theorem finite_cell_box_reachable (length : p → ℝ) (avg : m → p → ℝ)
    (F : EuclideanSpace ℝ p → EuclideanSpace ℝ m) (cap : p → ℝ) (C w r : ℝ)
    (hlength : ∀ c, 0 < length c) (hC : 0 ≤ C) (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix length avg) *ᵥ x))
    (hF : ∀ a : EuclideanSpace ℝ p, ‖F a -
      WithLp.toLp 2 (cellMatrix length avg *ᵥ a.ofLp)‖ ≤ C * ‖a‖ ^ 2)
    (hcont : Continuous F)
    (hcap : ∀ c, r * ‖(WithLp.toLp 2 ((gramian (cellMatrix length avg))⁻¹ *ᵥ
      fun i => avg i c) : EuclideanSpace ℝ m)‖ ≤ cap c)
    (y : EuclideanSpace ℝ m) (hy : ‖y‖ ≤ r - C * r ^ 2 / w) :
    ∃ a : EuclideanSpace ℝ p, F a = y ∧
      ∀ c, |a c / Real.sqrt (length c)| ≤ cap c :=
  cell_box_reachable length avg F cap C w r hlength hC hw hr hG hF
    (hcont.comp (continuous_cell_right_inverse (cellMatrix length avg)))
    (finite_euclidean_ball_fixed_point r hr) hcap y hy

end QuantumOutputControl
