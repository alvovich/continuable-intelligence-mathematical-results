import Ehrhard.Interface
import Ehrhard.Multi

/-!
# Lemma E
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace Ehrhard

/-- Sums of convex functions of independent standard Gaussian variables are Ehrhard concave; no
monotonicity, growth or smoothness is required. -/
theorem sum_convex {k : ℕ} {g : Fin k → ℝ → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i)) :
    EhrhardInterface.EhrhardConcave (EhrhardInterface.stdGaussian k) fun x => ∑ i, g i (x i) := by
  intro s t u v p hp0 hp1 hu hv
  refine ehrhard_sublevel ?_ ?_ hp0 hp1 hu hv
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hg i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  · refine Finset.measurable_sum _ fun i _ => ?_
    exact (continuousOn_univ.1 ((hg i).continuousOn isOpen_univ)).measurable.comp
      (measurable_pi_apply i)

/-- **Lemma E.** -/
theorem lemmaE : EhrhardInterface.LemmaE := by
  intro k g A B hg _ hB
  refine sum_convex fun i => ?_
  have h1 : ContDiff ℝ 1 (deriv (g i)) := by
    have := hg i
    exact ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa using! this)).2.2
  exact convexOn_univ_of_deriv2_nonneg ((hg i).differentiable (by norm_num))
    (h1.differentiable (by norm_num)) fun x => (hB i x).1

end Ehrhard
