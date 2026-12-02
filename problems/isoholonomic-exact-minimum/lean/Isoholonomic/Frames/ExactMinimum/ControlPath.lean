import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic

/-! Absolutely continuous paths for matrix control equations. -/

namespace Isoholonomic.ControlPath

open MeasureTheory Filter Set
open scoped Interval

/-- Absolute continuity passes through a distance majorant. -/
theorem ac_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hdom : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (g x) (g y) ≤ dist (f x) (f y)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (h E hE hlen)⟩
  exact Finset.sum_le_sum fun i hi => hdom _ (hE.1 i hi).1 _ (hE.1 i hi).2

/-- An integrable vector field has an absolutely continuous primitive. -/
theorem ac_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : ℝ → X} (hf : Integrable f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ s in a..x, f s) a b := by
  have hg : IntervalIntegrable (fun s => ‖f s‖) volume a b := hf.norm.intervalIntegrable
  have hJ := hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply ac_of_dist_le hJ
  have hxy (x y : ℝ) (h : x ≤ y) :
      dist (∫ s in a..y, f s) (∫ s in a..x, f s) ≤
        dist (∫ s in a..y, ‖f s‖) (∫ s in a..x, ‖f s‖) := by
    rw [dist_eq_norm, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable,
      intervalIntegral.integral_interval_sub_left hf.norm.intervalIntegrable
        hf.norm.intervalIntegrable]
    exact (intervalIntegral.norm_integral_le_integral_norm h).trans (le_abs_self _)
  intro x _ y _
  rcases le_total x y with h | h
  · rw [dist_comm, dist_comm (∫ s in a..x, ‖f s‖)]
    exact hxy x y h
  · exact hxy y x h

/-- Products of absolutely continuous paths in a normed ring are absolutely continuous. -/
theorem ac_mul {R : Type*} [NormedRing R] {f g : ℝ → R} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f t * g t) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let x := (I i).1
  let y := (I i).2
  have hx : x ∈ uIcc a b := (hI.1 i hi).1
  have hy : y ∈ uIcc a b := (hI.1 i hi).2
  calc
    dist (f x * g x) (f y * g y)
      ≤ dist (f x * g x) (f x * g y) + dist (f x * g y) (f y * g y) :=
        dist_triangle _ _ _
    _ ≤ C * dist (g x) (g y) + D * dist (f x) (f y) := by
      apply add_le_add
      · rw [dist_eq_norm, ← mul_sub, dist_eq_norm]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
      · rw [dist_eq_norm, ← sub_mul, dist_eq_norm, mul_comm D]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg _))


/-- The fundamental theorem for absolutely continuous paths with an
integrable almost-everywhere derivative. -/
theorem integral_eq_sub_of_ac {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Q f : ℝ → X} {a b : ℝ}
    (hQ : AbsolutelyContinuousOnInterval Q a b) (hf : Integrable f)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt Q (f t) t) :
    (∫ s in a..b, f s) = Q b - Q a := by
  let P : ℝ → X := fun t => ∫ s in a..t, f s
  have hP : AbsolutelyContinuousOnInterval P a b := ac_integral hf a b
  have hSub : AbsolutelyContinuousOnInterval (fun t => Q t - P t) a b := by
    change AbsolutelyContinuousOnInterval (Q - P) a b
    exact hQ.sub hP
  have hD0 : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (fun s => Q s - P s) 0 t := by
    filter_upwards [hD, (hf.intervalIntegrable (a := a) (b := b)).ae_hasDerivAt_integral] with
      t hQt hPt ht
    change HasDerivAt (Q - P) 0 t
    simpa only [sub_self] using (hQt ht).sub (hPt ht a left_mem_uIcc)
  obtain ⟨c, hc⟩ := hSub.const_of_ae_hasDerivAt_zero hD0
  have ha := hc a left_mem_uIcc
  have hb := hc b right_mem_uIcc
  have hPa : P a = 0 := by simp [P]
  rw [hPa, sub_zero] at ha
  change P b = Q b - Q a
  calc
    P b = Q b - (Q b - P b) := by abel
    _ = Q b - Q a := by rw [hb, ← ha]

/-- A skew-adjoint body control preserves the right unitary identity along
any absolutely continuous trajectory. -/
theorem right_unitary_of_skew_control {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R] [NormedStarGroup R]
    {Q u : ℝ → R} {a b : ℝ}
    (hQ : AbsolutelyContinuousOnInterval Q a b)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt Q (Q t * u t) t)
    (hu : ∀ᵐ t : ℝ, t ∈ uIcc a b → star (u t) = -u t)
    (hQ0 : Q a * star (Q a) = 1) :
    ∀ t ∈ uIcc a b, Q t * star (Q t) = 1 := by
  have hStar : AbsolutelyContinuousOnInterval (fun t => star (Q t)) a b := by
    apply ac_of_dist_le hQ
    intro x _ y _
    exact (dist_star_star _ _).le
  have hProduct := ac_mul hQ hStar
  have hD0 : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt (fun s => Q s * star (Q s)) 0 t := by
    filter_upwards [hD, hu] with t hDt hut ht
    have htD := hDt ht
    have hp := htD.mul htD.star
    have hz : (Q t * u t) * star (Q t) + Q t * star (Q t * u t) = 0 := by
      rw [star_mul, hut ht, neg_mul, mul_neg, mul_assoc, add_neg_cancel]
    rw [hz] at hp
    exact hp
  obtain ⟨c, hc⟩ := hProduct.const_of_ae_hasDerivAt_zero hD0
  intro t ht
  exact (hc t ht).trans ((hc a left_mem_uIcc).symm.trans hQ0)


/-- The body variation transported to the ambient frame has derivative
\(Q h Q^\dagger\). -/
theorem terminal_variation {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R] [NormedStarGroup R]
    [CompleteSpace R] {Q Y u h : ℝ → R} {a b : ℝ}
    (hQ : AbsolutelyContinuousOnInterval Q a b)
    (hY : AbsolutelyContinuousOnInterval Y a b)
    (hQ' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt Q (Q t * u t) t)
    (hY' : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt Y (Y t * u t + Q t * h t) t)
    (hu : ∀ᵐ t : ℝ, t ∈ uIcc a b → star (u t) = -u t)
    (hint : Integrable (fun t => Q t * h t * star (Q t)))
    (hY0 : Y a = 0) :
    Y b * star (Q b) = ∫ t in a..b, Q t * h t * star (Q t) := by
  have hStar : AbsolutelyContinuousOnInterval (fun t => star (Q t)) a b := by
    apply ac_of_dist_le hQ
    intro x _ y _
    exact (dist_star_star _ _).le
  have hAC := ac_mul hY hStar
  have hD : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt (fun s => Y s * star (Q s)) (Q t * h t * star (Q t)) t := by
    filter_upwards [hQ', hY', hu] with t hQt hYt hut ht
    have hp := (hYt ht).mul (hQt ht).star
    have hd : (Y t * u t + Q t * h t) * star (Q t) + Y t * star (Q t * u t) =
        Q t * h t * star (Q t) := by
      rw [star_mul, hut ht, neg_mul, mul_neg, add_mul]
      simp only [mul_assoc]
      abel
    rw [hd] at hp
    exact hp
  rw [integral_eq_sub_of_ac hAC hint hD, hY0, zero_mul, sub_zero]

end Isoholonomic.ControlPath

#print axioms Isoholonomic.ControlPath.ac_integral
#print axioms Isoholonomic.ControlPath.ac_mul

#print axioms Isoholonomic.ControlPath.integral_eq_sub_of_ac
#print axioms Isoholonomic.ControlPath.right_unitary_of_skew_control

#print axioms Isoholonomic.ControlPath.terminal_variation
