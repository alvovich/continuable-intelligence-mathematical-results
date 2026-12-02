import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fundamental solutions of linear equations with integrable coefficients

For a coefficient `A ∈ L¹([a, b])` with
values in a finite-dimensional normed real algebra (matrices, or operators on a
finite-dimensional space), this module constructs the fundamental solution `Φ` of `Φ' = −A Φ`,
`Φ(a) = 1`, together with its inverse `Ψ`, `Ψ' = Ψ A`: both are absolutely continuous on
`[a, b]`, satisfy their equations almost everywhere and in integral form, and
`Ψ Φ = Φ Ψ = 1`. The propagator is `V(t, s) = Φ(t) Ψ(s)`.

The construction is the Picard (Peano–Baker) iteration for the linear Volterra equation
`x(t) = x₀ + ∫_a^t L(r) x(r) dr` with `L ∈ L¹` operator-valued, controlled by
`‖x_{n+1}(t) − x_n(t)‖ ≤ ‖x₀‖ M(t)^{n+1} / (n+1)!`, `M(t) = ∫_a^t ‖L‖`
(`exists_linear_solution_of_integrable`). Invertibility: `Ψ Φ` is absolutely continuous with
zero derivative almost everywhere, hence constant
(`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`);
finite dimension turns the left inverse into a two-sided one.

Within this package, `QuantumOutputControl.SchrodingerFlow` imports this module, and the
Schrödinger propagators of the control modules are values of `FundamentalSolution` obtained from
`exists_fundamentalSolution`.
-/

namespace QuantumOutputControl

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

/-! ## Absolute continuity helpers for vector-valued functions -/

section AbsCont

variable {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G]

/-- Comparison: a function whose increments are dominated by those of two absolutely continuous
functions is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_of_dist_le {f : ℝ → E} {g : ℝ → F} {h : ℝ → G}
    {a b C D : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hle : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (f x) (f y) ≤ C * dist (g x) (g y) + D * dist (h x) (h y)) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at hg hh ⊢
  have hlim := (hg.const_mul C).add (hh.const_mul D)
  rw [mul_zero, mul_zero, add_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [eventually_inf_principal]
    filter_upwards with E hE
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => hle _ (hE.1 i hi).1 _ (hE.1 i hi).2

/-- Absolute continuity is preserved by a continuous linear map. -/
theorem AbsolutelyContinuousOnInterval.clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (ℓ : E →L[ℝ] F) :
    AbsolutelyContinuousOnInterval (fun t => ℓ (f t)) a b := by
  refine absolutelyContinuousOnInterval_of_dist_le (C := ‖ℓ‖) (D := 0) hf hf fun x _ y _ => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, zero_mul, add_zero]
  exact ℓ.le_opNorm _

/-- The indefinite integral of an interval-integrable vector-valued function is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b c : ℝ} (hf : IntervalIntegrable f volume a b)
    (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, f v) a b := by
  have hn : IntervalIntegrable (fun v => ‖f v‖) volume a b := hf.norm
  have hF := hn.absolutelyContinuousOnInterval_intervalIntegral hc
  refine absolutelyContinuousOnInterval_of_dist_le (C := 1) (D := 0) hF hF fun x hx y hy => ?_
  have hix : IntervalIntegrable f volume c x := hf.mono_set (uIcc_subset_uIcc hc hx)
  have hiy : IntervalIntegrable f volume c y := hf.mono_set (uIcc_subset_uIcc hc hy)
  have hnx : IntervalIntegrable (fun v => ‖f v‖) volume c x :=
    hn.mono_set (uIcc_subset_uIcc hc hx)
  have hny : IntervalIntegrable (fun v => ‖f v‖) volume c y :=
    hn.mono_set (uIcc_subset_uIcc hc hy)
  rw [dist_eq_norm, dist_eq_norm, integral_interval_sub_left hix hiy,
    integral_interval_sub_left hnx hny, one_mul, zero_mul, add_zero, Real.norm_eq_abs]
  exact norm_integral_le_abs_integral_norm

/-- The product of two absolutely continuous functions into a normed ring is absolutely
continuous (the ring need not be commutative and the norm only submultiplicative). -/
theorem AbsolutelyContinuousOnInterval.mul_ring {𝔸 : Type*} [NormedRing 𝔸] {f g : ℝ → 𝔸}
    {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f t * g t) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  refine absolutelyContinuousOnInterval_of_dist_le (C := C) (D := D) hg hf fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by
    noncomm_ring
  rw [hsplit]
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖
      ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ C * ‖g x - g y‖ + D * ‖f x - f y‖ := by
        rw [mul_comm ‖f x - f y‖]
        exact add_le_add (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hD y hy) (norm_nonneg _))

end AbsCont

/-! ## The factorial integral -/

section Factorial

/-- With `M(t) = ∫_a^t ρ`, `∫_a^t ρ(r) M(r)^n dr = M(t)^{n+1} / (n+1)` for `t ∈ [a, b]`. -/
theorem integral_mul_pow_primitive {ρ : ℝ → ℝ} {a b : ℝ}
    (hρ : IntervalIntegrable ρ volume a b) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ r in a..t, ρ r * (∫ s in a..r, ρ s) ^ n =
      (∫ s in a..t, ρ s) ^ (n + 1) / (n + 1) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ uIcc a b := left_mem_uIcc
  set M : ℝ → ℝ := fun r => ∫ s in a..r, ρ s with hM
  have hMac : AbsolutelyContinuousOnInterval M a b :=
    hρ.absolutelyContinuousOnInterval_intervalIntegral ha
  have hpow : ∀ k : ℕ, AbsolutelyContinuousOnInterval (fun r => M r ^ k) a b := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith
        (s := uIcc a b)).absolutelyContinuousOnInterval
    | succ k ih =>
      simpa only [pow_succ] using ih.fun_mul hMac
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc ha
    (by rw [uIcc_of_le hab]; exact ht)
  have hg : AbsolutelyContinuousOnInterval (fun r => M r ^ (n + 1)) a t :=
    (hpow (n + 1)).mono hsub
  have hftc := hg.integral_deriv_eq_sub
  have hMa : M a = 0 := integral_same
  rw [hMa, zero_pow (Nat.succ_ne_zero n), sub_zero] at hftc
  have hderiv : ∀ᵐ r, r ∈ uIoc a t →
      deriv (fun r => M r ^ (n + 1)) r = (n + 1) * (ρ r * M r ^ n) := by
    filter_upwards [hρ.ae_hasDerivAt_integral] with r hr hrt
    have hr' := hr (hsub (uIoc_subset_uIcc hrt)) a ha
    have h2 : HasDerivAt (fun r => M r ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * M r ^ n * ρ r) r := by
      have := (hasDerivAt_pow (n + 1) (M r)).comp r hr'
      simp only [Nat.add_sub_cancel] at this
      exact this
    rw [h2.deriv]
    push_cast
    ring
  have hcongr := integral_congr_ae (μ := volume) (a := a) (b := t) hderiv
  rw [hcongr, intervalIntegral.integral_const_mul] at hftc
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hn, mul_comm]
  exact hftc

end Factorial

/-! ## The linear Volterra equation with an integrable operator coefficient -/

section Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Applying an integrable operator coefficient to a continuous path gives an integrable path. -/
theorem intervalIntegrable_apply {L : ℝ → E →L[ℝ] E} {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hL : IntervalIntegrable L volume a b) (hx : ContinuousOn x (Icc a b)) :
    IntervalIntegrable (fun r => L r (x r)) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hL ⊢
  refine Integrable.mono' (hL.norm.mul_const C) ?_ ?_
  · exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      hL.aestronglyMeasurable ((hx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr => ?_
    exact (L r).le_opNorm_of_le (hC r (Ioc_subset_Icc_self hr))

/-- The Picard map `x ↦ x₀ + ∫_a^· L x`. -/
def picard (L : ℝ → E →L[ℝ] E) (a : ℝ) (x₀ : E) (x : ℝ → E) : ℝ → E :=
  fun t => x₀ + ∫ r in a..t, L r (x r)

/-- The Picard iterates, starting from the constant path `x₀`. -/
def picardIter (L : ℝ → E →L[ℝ] E) (a : ℝ) (x₀ : E) (n : ℕ) : ℝ → E :=
  (picard L a x₀)^[n] fun _ => x₀

theorem picardIter_succ (L : ℝ → E →L[ℝ] E) (a : ℝ) (x₀ : E) (n : ℕ) :
    picardIter L a x₀ (n + 1) = picard L a x₀ (picardIter L a x₀ n) :=
  Function.iterate_succ_apply' _ _ _

theorem continuousOn_picard {L : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hL : IntervalIntegrable L volume a b) (x₀ : E) {x : ℝ → E} (hx : ContinuousOn x (Icc a b)) :
    ContinuousOn (picard L a x₀ x) (Icc a b) := by
  have hi := intervalIntegrable_apply hab hL hx
  have hc := continuousOn_primitive_interval ((intervalIntegrable_iff').mp hi)
  rw [uIcc_of_le hab] at hc
  exact continuousOn_const.add hc

theorem continuousOn_picardIter {L : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hL : IntervalIntegrable L volume a b) (x₀ : E) (n : ℕ) :
    ContinuousOn (picardIter L a x₀ n) (Icc a b) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    rw [picardIter_succ]
    exact continuousOn_picard hab hL x₀ ih

/-- `M(t) = ∫_a^t ‖L‖`, the accumulated coefficient size. -/
def coeffMass (L : ℝ → E →L[ℝ] E) (a t : ℝ) : ℝ := ∫ r in a..t, ‖L r‖

theorem coeffMass_nonneg {L : ℝ → E →L[ℝ] E} {a t : ℝ} (hat : a ≤ t) : 0 ≤ coeffMass L a t :=
  integral_nonneg hat fun _ _ => norm_nonneg _

theorem coeffMass_le {L : ℝ → E →L[ℝ] E} {a b t : ℝ} (hL : IntervalIntegrable L volume a b)
    (ht : t ∈ Icc a b) : coeffMass L a t ≤ coeffMass L a b := by
  have hn : IntervalIntegrable (fun r => ‖L r‖) volume a b := hL.norm
  have h1 : IntervalIntegrable (fun r => ‖L r‖) volume a t :=
    hn.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht))
  have h2 : IntervalIntegrable (fun r => ‖L r‖) volume t b :=
    hn.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht) right_mem_uIcc)
  rw [coeffMass, coeffMass, ← integral_add_adjacent_intervals h1 h2]
  exact le_add_of_nonneg_right (integral_nonneg ht.2 fun _ _ => norm_nonneg _)

theorem continuousOn_coeffMass {L : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hL : IntervalIntegrable L volume a b) : ContinuousOn (coeffMass L a) (Icc a b) := by
  have hc := continuousOn_primitive_interval ((intervalIntegrable_iff').mp hL.norm)
  rw [uIcc_of_le hab] at hc
  exact hc

/-- Peano–Baker estimate `‖x_{n+1}(t) − x_n(t)‖ ≤ ‖x₀‖ M(t)^{n+1} / (n+1)!`. -/
theorem norm_picardIter_succ_sub_le {L : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hL : IntervalIntegrable L volume a b) (x₀ : E) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖picardIter L a x₀ (n + 1) t - picardIter L a x₀ n t‖ ≤
      ‖x₀‖ * coeffMass L a t ^ (n + 1) / (n + 1).factorial := by
  induction n generalizing t with
  | zero =>
    rw [picardIter_succ]
    simp only [picardIter, Function.iterate_zero, id_eq, picard, add_sub_cancel_left, zero_add,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hb : IntervalIntegrable (fun r => ‖L r‖ * ‖x₀‖) volume a t :=
      (hL.norm.mul_const _).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact ht))
    calc ‖∫ r in a..t, L r x₀‖ ≤ ∫ r in a..t, ‖L r‖ * ‖x₀‖ :=
          norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r _ => (L r).le_opNorm x₀) hb
      _ = ‖x₀‖ * coeffMass L a t := by
          rw [intervalIntegral.integral_mul_const, coeffMass, mul_comm]
  | succ n ih =>
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hab]; exact ht)
    have hi1 := (intervalIntegrable_apply hab hL
      (continuousOn_picardIter hab hL x₀ (n + 1))).mono_set hsub
    have hi0 := (intervalIntegrable_apply hab hL
      (continuousOn_picardIter hab hL x₀ n)).mono_set hsub
    have hdiff : picardIter L a x₀ (n + 2) t - picardIter L a x₀ (n + 1) t =
        ∫ r in a..t, L r (picardIter L a x₀ (n + 1) r - picardIter L a x₀ n r) := by
      have h2 : picardIter L a x₀ (n + 2) t =
          x₀ + ∫ r in a..t, L r (picardIter L a x₀ (n + 1) r) := by
        rw [picardIter_succ]
        rfl
      have h1 : picardIter L a x₀ (n + 1) t = x₀ + ∫ r in a..t, L r (picardIter L a x₀ n r) := by
        rw [picardIter_succ]
        rfl
      rw [h2, h1, add_sub_add_left_eq_sub, ← integral_sub hi1 hi0]
      simp only [map_sub]
    have hMc : ContinuousOn (fun r => coeffMass L a r ^ (n + 1)) (uIcc a t) :=
      ((continuousOn_coeffMass hab hL).pow (n + 1)).mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    have hb : IntervalIntegrable (fun r => ‖L r‖ * (‖x₀‖ * coeffMass L a r ^ (n + 1) /
        (n + 1).factorial)) volume a t := by
      have := ((hL.norm.mono_set hsub).mul_continuousOn hMc).const_mul
        (‖x₀‖ / (n + 1).factorial)
      refine this.congr fun r _ => ?_
      ring
    rw [hdiff]
    calc ‖∫ r in a..t, L r (picardIter L a x₀ (n + 1) r - picardIter L a x₀ n r)‖
        ≤ ∫ r in a..t, ‖L r‖ * (‖x₀‖ * coeffMass L a r ^ (n + 1) / (n + 1).factorial) := by
          refine norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r hr => ?_) hb
          have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans ht.2⟩
          exact (L r).le_opNorm_of_le (ih hr')
      _ = ‖x₀‖ / (n + 1).factorial * ∫ r in a..t, ‖L r‖ * coeffMass L a r ^ (n + 1) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          funext r
          ring
      _ = ‖x₀‖ * coeffMass L a t ^ (n + 2) / (n + 2).factorial := by
          rw [show (fun r => ‖L r‖ * coeffMass L a r ^ (n + 1)) =
              fun r => ‖L r‖ * (∫ s in a..r, ‖L s‖) ^ (n + 1) from rfl,
            integral_mul_pow_primitive hL.norm (n + 1) ht, Nat.factorial_succ (n + 1)]
          simp only [coeffMass]
          push_cast
          field_simp

/-- Telescoping form of the Picard iterates. -/
theorem picardIter_eq_add_sum (L : ℝ → E →L[ℝ] E) (a : ℝ) (x₀ : E) (N : ℕ) (t : ℝ) :
    picardIter L a x₀ N t =
      x₀ + ∑ n ∈ Finset.range N, (picardIter L a x₀ (n + 1) t - picardIter L a x₀ n t) := by
  rw [Finset.sum_range_sub (fun n => picardIter L a x₀ n t)]
  simp [picardIter]

variable [CompleteSpace E]

/-- **Existence for the linear Volterra equation with an integrable coefficient.** There is an
absolutely continuous `x` with `x(t) = x₀ + ∫_a^t L(r) x(r) dr` on `[a, b]`, `x' = L x` almost
everywhere on `[a, b]`, and `‖x(t)‖ ≤ ‖x₀‖ exp(∫_a^t ‖L‖)`. -/
theorem exists_linear_solution_of_integrable {L : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hL : IntervalIntegrable L volume a b) (x₀ : E) :
    ∃ x : ℝ → E, (∀ t ∈ Icc a b, x t = x₀ + ∫ r in a..t, L r (x r)) ∧
      AbsolutelyContinuousOnInterval x a b ∧
      (∀ᵐ t, t ∈ Icc a b → HasDerivAt x (L t (x t)) t) ∧
      ∀ t ∈ Icc a b, ‖x t‖ ≤ ‖x₀‖ * Real.exp (coeffMass L a t) := by
  set D : ℕ → ℝ → E := fun n t => picardIter L a x₀ (n + 1) t - picardIter L a x₀ n t with hDdef
  set Mb := coeffMass L a b
  set u : ℕ → ℝ := fun n => ‖x₀‖ * (Mb ^ (n + 1) / (n + 1).factorial)
  have hMb : 0 ≤ Mb := coeffMass_nonneg hab
  have hDle : ∀ n t, t ∈ Icc a b → ‖D n t‖ ≤ u n := by
    intro n t ht
    refine (norm_picardIter_succ_sub_le hab hL x₀ n ht).trans ?_
    rw [mul_div_assoc]
    change _ ≤ ‖x₀‖ * (Mb ^ (n + 1) / (n + 1).factorial)
    gcongr
    · exact coeffMass_nonneg ht.1
    · exact coeffMass_le hL ht
  have hu : Summable u := by
    have h := (Real.summable_pow_div_factorial Mb).comp_injective (add_left_injective 1)
    exact h.mul_left ‖x₀‖
  -- uniform limit of the iterates
  set z : ℝ → E := fun t => x₀ + ∑' n, D n t
  have hU : TendstoUniformlyOn (fun N => picardIter L a x₀ N) z atTop (Icc a b) := by
    have h := tendstoUniformlyOn_tsum_nat hu hDle
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with N hN t ht
    rw [picardIter_eq_add_sum, dist_add_left]
    exact hN t ht
  have hzc : ContinuousOn z (Icc a b) :=
    hU.continuousOn (Frequently.of_forall fun n => continuousOn_picardIter hab hL x₀ n)
  have hzi : IntervalIntegrable (fun r => L r (z r)) volume a b :=
    intervalIntegrable_apply hab hL hzc
  -- the limit solves the integral equation
  have hzeq : ∀ t ∈ Icc a b, z t = x₀ + ∫ r in a..t, L r (z r) := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hab]; exact ht)
    have h1 : Tendsto (fun n => picardIter L a x₀ (n + 1) t) atTop (𝓝 (z t)) :=
      (hU.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => picardIter L a x₀ (n + 1) t) atTop
        (𝓝 (x₀ + ∫ r in a..t, L r (z r))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < ε / (Mb + 1) := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hU) _ hε')
      refine ⟨N, fun n hn => ?_⟩
      rw [picardIter_succ]
      change dist (x₀ + ∫ r in a..t, L r (picardIter L a x₀ n r)) _ < ε
      rw [dist_add_left, dist_eq_norm, ← integral_sub
        ((intervalIntegrable_apply hab hL (continuousOn_picardIter hab hL x₀ n)).mono_set hsub)
        (hzi.mono_set hsub)]
      have hb : IntervalIntegrable (fun r => ‖L r‖ * (ε / (Mb + 1))) volume a t :=
        (hL.norm.mul_const _).mono_set hsub
      calc ‖∫ r in a..t, L r (picardIter L a x₀ n r) - L r (z r)‖
          ≤ ∫ r in a..t, ‖L r‖ * (ε / (Mb + 1)) := by
            refine norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r hr => ?_) hb
            rw [← map_sub]
            refine (L r).le_opNorm_of_le ?_
            have := hN n hn r ⟨hr.1.le, hr.2.trans ht.2⟩
            rw [dist_comm, dist_eq_norm] at this
            exact this.le
        _ = coeffMass L a t * (ε / (Mb + 1)) := by
            rw [intervalIntegral.integral_mul_const, coeffMass]
        _ ≤ Mb * (ε / (Mb + 1)) := by
            gcongr
            exact coeffMass_le hL ht
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    exact tendsto_nhds_unique h1 h2
  -- the exponential bound
  have hzbound : ∀ t ∈ Icc a b, ‖z t‖ ≤ ‖x₀‖ * Real.exp (coeffMass L a t) := by
    intro t ht
    set m := coeffMass L a t
    have hexp : HasSum (fun n => m ^ (n + 1) / (n + 1).factorial) (Real.exp m - 1) := by
      have h := NormedSpace.expSeries_div_hasSum_exp m
      rw [← Real.exp_eq_exp_ℝ] at h
      have h' := (hasSum_nat_add_iff' 1).mpr h
      simpa using h'
    have hsum : Summable fun n => ‖D n t‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hDle n t ht) hu
    have hle : ∑' n, ‖D n t‖ ≤ ‖x₀‖ * (Real.exp m - 1) := by
      rw [← (hexp.mul_left ‖x₀‖).tsum_eq]
      refine hsum.tsum_le_tsum (fun n => ?_) (hexp.mul_left ‖x₀‖).summable
      have := norm_picardIter_succ_sub_le hab hL x₀ n ht
      rw [mul_div_assoc] at this
      exact this
    calc ‖z t‖ ≤ ‖x₀‖ + ‖∑' n, D n t‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ∑' n, ‖D n t‖ := add_le_add le_rfl (norm_tsum_le_tsum_norm hsum)
      _ ≤ ‖x₀‖ + ‖x₀‖ * (Real.exp m - 1) := add_le_add le_rfl hle
      _ = ‖x₀‖ * Real.exp m := by ring
  -- the indefinite-integral representative
  set y : ℝ → E := fun t => x₀ + ∫ r in a..t, L r (z r)
  have hyz : ∀ t ∈ Icc a b, y t = z t := fun t ht => (hzeq t ht).symm
  refine ⟨y, fun t ht => ?_, ?_, ?_, fun t ht => (hyz t ht).symm ▸ hzbound t ht⟩
  · have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    change x₀ + ∫ r in a..t, L r (z r) = x₀ + ∫ r in a..t, L r (y r)
    congr 1
    refine integral_congr fun r hr => ?_
    rw [hyz r (hsub hr)]
  · have hac := absolutelyContinuousOnInterval_integral hzi (c := a) left_mem_uIcc
    refine absolutelyContinuousOnInterval_of_dist_le (C := 1) (D := 0) hac hac fun s _ r _ => ?_
    simp only [y, dist_add_left, one_mul, zero_mul, add_zero, le_refl]
  · filter_upwards [hzi.ae_hasDerivAt_integral] with t h htI
    have htu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact htI
    have hd := (h htu a left_mem_uIcc).const_add x₀
    rw [hyz t htI]
    exact hd

end Volterra

/-! ## Fundamental solutions in a finite-dimensional normed algebra -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Left multiplication `X ↦ −A X` as an operator coefficient. -/
def leftCoeff (A : ℝ → 𝔸) (r : ℝ) : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 (-A r)

/-- Right multiplication `X ↦ X A` as an operator coefficient. -/
def rightCoeff (A : ℝ → 𝔸) (r : ℝ) : 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.mul ℝ 𝔸).flip (A r)

theorem leftCoeff_apply (A : ℝ → 𝔸) (r : ℝ) (X : 𝔸) : leftCoeff A r X = -(A r * X) := by
  simp [leftCoeff]

theorem rightCoeff_apply (A : ℝ → 𝔸) (r : ℝ) (X : 𝔸) : rightCoeff A r X = X * A r := rfl

theorem intervalIntegrable_leftCoeff {A : ℝ → 𝔸} {a b : ℝ}
    (hA : IntervalIntegrable A volume a b) : IntervalIntegrable (leftCoeff A) volume a b :=
  ⟨(ContinuousLinearMap.mul ℝ 𝔸).integrable_comp hA.1.neg,
    (ContinuousLinearMap.mul ℝ 𝔸).integrable_comp hA.2.neg⟩

theorem intervalIntegrable_rightCoeff {A : ℝ → 𝔸} {a b : ℝ}
    (hA : IntervalIntegrable A volume a b) : IntervalIntegrable (rightCoeff A) volume a b :=
  ⟨(ContinuousLinearMap.mul ℝ 𝔸).flip.integrable_comp hA.1,
    (ContinuousLinearMap.mul ℝ 𝔸).flip.integrable_comp hA.2⟩

theorem norm_leftCoeff_le (A : ℝ → 𝔸) (r : ℝ) : ‖leftCoeff A r‖ ≤ ‖A r‖ := by
  simp [leftCoeff]

theorem norm_rightCoeff_le (A : ℝ → 𝔸) (r : ℝ) : ‖rightCoeff A r‖ ≤ ‖A r‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X => by
    rw [rightCoeff_apply, mul_comm ‖A r‖]
    exact norm_mul_le _ _

/-- In a finite-dimensional algebra a left inverse is a two-sided inverse. -/
theorem mul_eq_one_comm_of_finiteDimensional [FiniteDimensional ℝ 𝔸] {x y : 𝔸}
    (h : y * x = 1) : x * y = 1 := by
  have hinj : Function.Injective (LinearMap.mulLeft ℝ x) := by
    intro z w hzw
    have hzw' : x * z = x * w := hzw
    calc z = y * x * z := by rw [h, one_mul]
      _ = y * x * w := by rw [mul_assoc, hzw', ← mul_assoc]
      _ = w := by rw [h, one_mul]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  have hw' : x * w = 1 := hw
  have hyw : y = w := by
    calc y = y * (x * w) := by rw [hw', mul_one]
      _ = w := by rw [← mul_assoc, h, one_mul]
  rw [hyw, hw']

/-- The fundamental solution of `Φ' = −A Φ`, `Φ(a) = 1`, on `[a, b]`, with its inverse `Ψ`. -/
structure FundamentalSolution (A : ℝ → 𝔸) (a b : ℝ) where
  /-- The fundamental solution `Φ`. -/
  sol : ℝ → 𝔸
  /-- The inverse solution `Ψ = Φ⁻¹`. -/
  inv : ℝ → 𝔸
  sol_eq : ∀ t ∈ Icc a b, sol t = 1 - ∫ r in a..t, A r * sol r
  inv_eq : ∀ t ∈ Icc a b, inv t = 1 + ∫ r in a..t, inv r * A r
  sol_absCont : AbsolutelyContinuousOnInterval sol a b
  inv_absCont : AbsolutelyContinuousOnInterval inv a b
  sol_hasDerivAt : ∀ᵐ t, t ∈ Icc a b → HasDerivAt sol (-(A t * sol t)) t
  inv_hasDerivAt : ∀ᵐ t, t ∈ Icc a b → HasDerivAt inv (inv t * A t) t
  inv_mul_sol : ∀ t ∈ Icc a b, inv t * sol t = 1
  sol_mul_inv : ∀ t ∈ Icc a b, sol t * inv t = 1
  norm_sol_le : ∀ t ∈ Icc a b, ‖sol t‖ ≤ ‖(1 : 𝔸)‖ * Real.exp (∫ r in a..t, ‖A r‖)
  norm_inv_le : ∀ t ∈ Icc a b, ‖inv t‖ ≤ ‖(1 : 𝔸)‖ * Real.exp (∫ r in a..t, ‖A r‖)

theorem coeffMass_le_integral_norm {A : ℝ → 𝔸} {L : ℝ → 𝔸 →L[ℝ] 𝔸} {a b t : ℝ}
    (hA : IntervalIntegrable A volume a b) (hL : IntervalIntegrable L volume a b)
    (hLA : ∀ r, ‖L r‖ ≤ ‖A r‖) (ht : t ∈ Icc a b) :
    coeffMass L a t ≤ ∫ r in a..t, ‖A r‖ := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht)
  exact integral_mono_on ht.1 (hL.norm.mono_set hsub) (hA.norm.mono_set hsub)
    fun r _ => hLA r

/-- **Existence of the fundamental solution** for an integrable coefficient
(the Peano–Baker propagator of an `L¹` coefficient is invertible and absolutely
continuous). -/
theorem exists_fundamentalSolution [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] {A : ℝ → 𝔸}
    {a b : ℝ} (hab : a ≤ b)
    (hA : IntervalIntegrable A volume a b) : Nonempty (FundamentalSolution A a b) := by
  obtain ⟨Φ, hΦeq, hΦac, hΦd, hΦb⟩ :=
    exists_linear_solution_of_integrable hab (intervalIntegrable_leftCoeff hA) (1 : 𝔸)
  obtain ⟨Ψ, hΨeq, hΨac, hΨd, hΨb⟩ :=
    exists_linear_solution_of_integrable hab (intervalIntegrable_rightCoeff hA) (1 : 𝔸)
  have hΦa : Φ a = 1 := by
    rw [hΦeq a ⟨le_rfl, hab⟩, integral_same, add_zero]
  have hΨa : Ψ a = 1 := by
    rw [hΨeq a ⟨le_rfl, hab⟩, integral_same, add_zero]
  have hW : ∀ t ∈ Icc a b, Ψ t * Φ t = 1 := by
    have hac := AbsolutelyContinuousOnInterval.mul_ring hΨac hΦac
    have hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t => Ψ t * Φ t) 0 t := by
      filter_upwards [hΦd, hΨd] with t h1 h2 ht
      rw [uIcc_of_le hab] at ht
      have := (h2 ht).mul (h1 ht)
      rw [rightCoeff_apply, leftCoeff_apply] at this
      have h0 : Ψ t * A t * Φ t + Ψ t * -(A t * Φ t) = 0 := by noncomm_ring
      rw [h0] at this
      exact this
    obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hd
    intro t ht
    have h1 := hC t (by rw [uIcc_of_le hab]; exact ht)
    have h2 := hC a left_mem_uIcc
    rw [hΨa, hΦa, one_mul] at h2
    exact h1.trans h2.symm
  refine ⟨{
    sol := Φ
    inv := Ψ
    sol_eq := fun t ht => by
      rw [hΦeq t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      simp only [leftCoeff_apply]
    inv_eq := fun t ht => by
      rw [hΨeq t ht]
      rfl
    sol_absCont := hΦac
    inv_absCont := hΨac
    sol_hasDerivAt := by
      filter_upwards [hΦd] with t h ht
      simpa only [leftCoeff_apply] using h ht
    inv_hasDerivAt := by
      filter_upwards [hΨd] with t h ht
      exact h ht
    inv_mul_sol := hW
    sol_mul_inv := fun t ht => mul_eq_one_comm_of_finiteDimensional (hW t ht)
    norm_sol_le := fun t ht => (hΦb t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (coeffMass_le_integral_norm hA (intervalIntegrable_leftCoeff hA)
        (norm_leftCoeff_le A) ht)) (norm_nonneg _))
    norm_inv_le := fun t ht => (hΨb t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (coeffMass_le_integral_norm hA (intervalIntegrable_rightCoeff hA)
        (norm_rightCoeff_le A) ht)) (norm_nonneg _)) }⟩

namespace FundamentalSolution

variable {A : ℝ → 𝔸} {a b : ℝ}

/-- The propagator `V(t, s) = Φ(t) Ψ(s)`. -/
def propagator (Φ : FundamentalSolution A a b) (t s : ℝ) : 𝔸 := Φ.sol t * Φ.inv s

theorem propagator_self (Φ : FundamentalSolution A a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Φ.propagator t t = 1 :=
  Φ.sol_mul_inv t ht

/-- The composition law `V(t, s) V(s, r) = V(t, r)`. -/
theorem propagator_mul (Φ : FundamentalSolution A a b) (t : ℝ) {s : ℝ} (hs : s ∈ Icc a b)
    (r : ℝ) : Φ.propagator t s * Φ.propagator s r = Φ.propagator t r := by
  simp only [propagator]
  rw [mul_assoc, ← mul_assoc (Φ.inv s), Φ.inv_mul_sol s hs, one_mul]

/-- `∂_t V(t, s) = −A(t) V(t, s)` almost everywhere. -/
theorem propagator_hasDerivAt_left (Φ : FundamentalSolution A a b) (s : ℝ) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt (fun t => Φ.propagator t s) (-(A t * Φ.propagator t s)) t := by
  filter_upwards [Φ.sol_hasDerivAt] with t h ht
  have := (h ht).mul_const (Φ.inv s)
  simpa only [propagator, neg_mul, mul_assoc] using this

/-- `∂_s V(t, s) = V(t, s) A(s)` almost everywhere. -/
theorem propagator_hasDerivAt_right (Φ : FundamentalSolution A a b) (t : ℝ) :
    ∀ᵐ s, s ∈ Icc a b → HasDerivAt (fun s => Φ.propagator t s) (Φ.propagator t s * A s) s := by
  filter_upwards [Φ.inv_hasDerivAt] with s h hs
  have := (h hs).const_mul (Φ.sol t)
  simpa only [propagator, mul_assoc] using this

end FundamentalSolution

end Algebra

end

end QuantumOutputControl
