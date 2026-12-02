import DominatedMatrixGames.Thickening
import Mathlib.Algebra.Field.GeomSum

namespace DominatedMatrixGames

open Set
open scoped BigOperators Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Geometrically decaying changes in the log norm increments imply a uniform lower comparison
for concatenation, including words of arbitrary length on the right. -/
theorem quasiProduct_of_logIncrement {K : Set (RealMatrix d)}
    (hunit : ∀ A ∈ K, IsUnit A) {D θ : ℝ} (hD : 0 ≤ D) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hstep : ∀ A ∈ K, ∀ p q : List (RealMatrix d),
      (∀ M ∈ p, M ∈ K) → (∀ M ∈ q, M ∈ K) →
      |(Real.log ‖A * p.prod * q.prod‖ - Real.log ‖p.prod * q.prod‖) -
        (Real.log ‖A * p.prod‖ - Real.log ‖p.prod‖)| ≤ D * θ ^ p.length) :
    ∀ p q : List (RealMatrix d), (∀ M ∈ p, M ∈ K) → (∀ M ∈ q, M ∈ K) →
      Real.exp (-D / (1 - θ)) * ‖p.prod‖ * ‖q.prod‖ ≤ ‖p.prod * q.prod‖ := by
  intro p q hp hq
  have hg (n : ℕ) : (∑ i ∈ Finset.range n, θ ^ i) ≤ (1 - θ)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (sub_pos.mpr hθ₁)).mpr
    rw [geom_sum_mul_of_le_one hθ₁.le]
    linarith [pow_nonneg hθ₀ n]
  have hlog (p : List (RealMatrix d)) (hp : ∀ M ∈ p, M ∈ K) :
      |Real.log ‖p.prod * q.prod‖ - Real.log ‖p.prod‖ - Real.log ‖q.prod‖| ≤
        D * ∑ i ∈ Finset.range p.length, θ ^ i := by
    induction p with
    | nil => simp
    | cons A p ih =>
      have hA := hp A (by simp)
      have hpr : ∀ M ∈ p, M ∈ K := fun M hM ↦ hp M (List.mem_cons_of_mem _ hM)
      have hinc := hstep A hA p q hpr hq
      have hi := ih hpr
      simp only [List.prod_cons, List.length_cons, Finset.sum_range_succ, mul_add]
      have heq : Real.log ‖A * p.prod * q.prod‖ - Real.log ‖A * p.prod‖ - Real.log ‖q.prod‖ =
          ((Real.log ‖A * p.prod * q.prod‖ - Real.log ‖p.prod * q.prod‖) -
            (Real.log ‖A * p.prod‖ - Real.log ‖p.prod‖)) +
              (Real.log ‖p.prod * q.prod‖ - Real.log ‖p.prod‖ - Real.log ‖q.prod‖) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith only [hinc, hi])
  have hp' : IsUnit p.prod := List.prod_isUnit fun A hA ↦ hunit A (hp A hA)
  have hq' : IsUnit q.prod := List.prod_isUnit fun A hA ↦ hunit A (hq A hA)
  have hlo := (abs_le.mp ((hlog p hp).trans (mul_le_mul_of_nonneg_left (hg _) hD))).1
  have hpn := norm_pos_iff.mpr hp'.ne_zero
  have hqn := norm_pos_iff.mpr hq'.ne_zero
  have hprod := norm_pos_iff.mpr (hp'.mul hq').ne_zero
  have hh : -D / (1 - θ) + Real.log ‖p.prod‖ + Real.log ‖q.prod‖ ≤
      Real.log ‖p.prod * q.prod‖ := by
    rw [neg_div, div_eq_mul_inv]
    linarith only [hlo]
  simpa only [Real.exp_add, Real.exp_log hpn, Real.exp_log hqn, Real.exp_log hprod] using
    Real.exp_le_exp.mpr hh

end DominatedMatrixGames
