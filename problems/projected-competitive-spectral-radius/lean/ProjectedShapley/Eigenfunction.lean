import ProjectedShapley.DirectedClass
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Additive eigenfunctions for a compact normalized game -/

open Set Filter
open scoped NNReal Topology BoundedContinuousFunction

namespace ProjectedShapley

variable {A B X : Type*} [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
private theorem directed_equicontinuous {I : Type*} (v : I → X →ᵇ ℝ) (D : X → X → ℝ)
    (hc : Continuous fun xy : X × X => D xy.1 xy.2) (hdiag : ∀ x, D x x = 0)
    (hv : ∀ i, DirectedBound D (v i)) :
    Equicontinuous fun i x => v i x := by
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  have hxl : ∀ᶠ y in 𝓝 x, D x y < ε := by
    have h : Continuous (fun y => D x y) := hc.comp
      ((continuous_const : Continuous (fun _ : X => x)).prodMk continuous_id)
    exact (h.continuousAt (x := x)).eventually_lt continuousAt_const (hdiag x ▸ hε)
  have hxr : ∀ᶠ y in 𝓝 x, D y x < ε := by
    have h : Continuous (fun y => D y x) := hc.comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => x)))
    exact (h.continuousAt (x := x)).eventually_lt continuousAt_const (hdiag x ▸ hε)
  filter_upwards [hxl, hxr] with y hl hr
  intro i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hv i x y, hv i y x]

omit [CompactSpace X] in
private theorem normalized_discount_equation
    (F : (X →ᵇ ℝ) → (X →ᵇ ℝ))
    (hs : ∀ w c, F (w + BoundedContinuousFunction.const X c) =
      F w + BoundedContinuousFunction.const X c)
    (u : X →ᵇ ℝ) (x₀ : X) (r : ℝ) (hf : F (r • u) = u) :
    let w := u - BoundedContinuousFunction.const X (u x₀)
    ∀ x, F (r • w) x = w x + F (r • w) x₀ := by
  intro w x
  have hprove : r • u = r • w + BoundedContinuousFunction.const X (r * u x₀) := by
    ext y
    simp only [w, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply,
      BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.add_apply, smul_eq_mul]
    ring
  rw [hprove, hs] at hf
  have hx := congrArg (fun f : X →ᵇ ℝ => f x) hf
  have hx₀ := congrArg (fun f : X →ᵇ ℝ => f x₀) hf
  change (F (r • w)) x + r * u x₀ = u x at hx
  change (F (r • w)) x₀ + r * u x₀ = u x₀ at hx₀
  change (F (r • w)) x = u x - u x₀ + (F (r • w)) x₀
  linarith

private noncomputable def discount (n : ℕ) : ℝ≥0 := ⟨1 - 1 / ((n : ℝ) + 1), by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  linarith [(div_le_one (zero_lt_one.trans_le h)).mpr h]⟩

private theorem discount_lt (n : ℕ) : discount n < 1 := by
  change 1 - 1 / ((n : ℝ) + 1) < (1 : ℝ)
  linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]

private theorem tendsto_discount : Tendsto (fun n : ℕ => (discount n : ℝ)) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Vanishing discount produces an additive eigenfunction in the original directed class. -/
theorem exists_directed_additive_eigenfunction (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : A → B → C(X, ℝ))
    (next : A → B → C(X, X)) (x₀ : X) (D : X → X → ℝ)
    (hcont : Continuous fun xy : X × X => D xy.1 xy.2)
    (hdiag : ∀ x, D x x = 0) (hn : ∀ x y, 0 ≤ D x y)
    (hT : ∀ x y a, a ∈ as → ∀ b, b ∈ bs →
      reward a b x - reward a b y + D (next a b x) (next a b y) ≤ D x y) :
    ∃ v : X →ᵇ ℝ, ∃ ρ : ℝ,
      (∀ x, boundedShapley as bs ha hb reward next v x = v x + ρ) ∧ DirectedBound D v := by
  let F := boundedShapley as bs ha hb reward next
  let u := fun n => discountedValue as bs ha hb reward next (discount n) (discount_lt n)
  let w := fun n => u n - BoundedContinuousFunction.const X (u n x₀)
  have hdir (n : ℕ) : DirectedBound D (w n) := by
    intro x y
    change (u n x - u n x₀) - (u n y - u n x₀) ≤ D x y
    linarith [discountedValue_directedBound as bs ha hb reward next D hn hT
      (discount n) (discount_lt n) x y]
  have hw (n : ℕ) : w n x₀ = 0 := by change u n x₀ - u n x₀ = 0; simp
  obtain ⟨M, hM⟩ := (isCompact_range hcont).bddAbove
  have bound (x y : X) : D x y ≤ M := hM (mem_range_self (x, y))
  have ran (n : ℕ) (x : X) : w n x ∈ Icc (-M) M := by
    have h₁ := hdir n x x₀
    have h₂ := hdir n x₀ x
    rw [hw] at h₁ h₂
    exact ⟨by linarith [bound x₀ x], by linarith [bound x x₀]⟩
  let W := range w
  let index (f : W) := Classical.choose f.property
  have hindex (f : W) : w (index f) = f.val := Classical.choose_spec f.property
  have hequi : Equicontinuous ((↑) : W → X → ℝ) := by
    have he : ((↑) : W → X → ℝ) = (fun n x => w n x) ∘ index := by
      funext f x
      change f.val x = w (index f) x
      rw [hindex]
    rw [he]
    exact (directed_equicontinuous w D hcont hdiag hdir).comp index
  have hcompact := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc W
    (fun f x hf => by obtain ⟨n, rfl⟩ := hf; exact ran n x) hequi
  obtain ⟨v, _, ψ, hψ, hv⟩ := hcompact.isSeqCompact (x := w)
    (fun n => subset_closure (mem_range_self n))
  have hd := tendsto_discount.comp hψ.tendsto_atTop
  have hscaled : Tendsto (fun n => (discount (ψ n) : ℝ) • w (ψ n)) atTop (𝓝 v) := by
    simpa only [one_smul, Function.comp_apply] using hd.smul hv
  have hF := (boundedShapley_lipschitz as bs ha hb reward next).continuous
  have hlim : Tendsto (fun n => F ((discount (ψ n) : ℝ) • w (ψ n))) atTop (𝓝 (F v)) :=
    (hF.tendsto v).comp hscaled
  refine ⟨v, F v x₀, fun x => ?_, (isClosed_directedBound D).mem_of_tendsto hv
    (Eventually.of_forall fun n => hdir (ψ n))⟩
  have left :=
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto _).comp hlim
  have right :=
    (((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto _).comp hv).add
    (((BoundedContinuousFunction.lipschitz_eval_const x₀).continuous.tendsto _).comp hlim)
  apply tendsto_nhds_unique left
  refine right.congr fun i => ?_
  exact (normalized_discount_equation F (boundedShapley_shift as bs ha hb reward next)
    (u (ψ i)) x₀ _ (discountedValue_eq as bs ha hb reward next _ (discount_lt (ψ i))) x).symm

end ProjectedShapley
