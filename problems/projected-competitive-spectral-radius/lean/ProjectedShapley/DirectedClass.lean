import ProjectedShapley.DiscountedGame

/-! # Directed continuation bounds preserved by vanishing discount -/

open Filter Set
open scoped Topology NNReal BoundedContinuousFunction

namespace ProjectedShapley

variable {A B X : Type*} [TopologicalSpace X] [CompactSpace X]

abbrev DirectedBound (D : X → X → ℝ) (v : X →ᵇ ℝ) : Prop :=
  ∀ x y, v x - v y ≤ D x y

omit [CompactSpace X] in
theorem isClosed_directedBound (D : X → X → ℝ) :
    IsClosed {v : X →ᵇ ℝ | DirectedBound D v} := by
  have heq : {v : X →ᵇ ℝ | DirectedBound D v} =
      ⋂ x : X, ⋂ y : X, {v : X →ᵇ ℝ | v x - v y ≤ D x y} := by
    ext v
    simp [DirectedBound]
  rw [heq]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le ?_ continuous_const
  exact ((BoundedContinuousFunction.lipschitz_eval_const x).continuous).sub
    ((BoundedContinuousFunction.lipschitz_eval_const y).continuous)

theorem discountedShapley_preserves_bound (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : A → B → C(X, ℝ))
    (next : A → B → C(X, X)) (D : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ D x y)
    (hT : ∀ x y a, a ∈ as → ∀ b, b ∈ bs →
      reward a b x - reward a b y + D (next a b x) (next a b y) ≤ D x y)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) {v : X →ᵇ ℝ} (hv : DirectedBound D v) :
    DirectedBound D (boundedShapley as bs ha hb reward next (d • v)) := by
  intro x y
  apply sub_le_iff_le_add.mpr
  rw [add_comm (D x y)]
  rw [boundedShapley_apply, boundedShapley_apply, ← orderedValue_shift]
  refine orderedValue_mono fun a hA b hB => ?_
  simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hv (next a b x) (next a b y)) hd
  have h₂ := mul_le_of_le_one_left (hn (next a b x) (next a b y)) hd₁
  linarith [hT x y a hA b hB]

noncomputable def discountedValue (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : A → B → C(X, ℝ))
    (next : A → B → C(X, X)) (d : ℝ≥0) (hd : d < 1) : X →ᵇ ℝ :=
  ContractingWith.fixedPoint _ (discountedShapley_contracting as bs ha hb reward next d hd)

theorem discountedValue_eq (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : A → B → C(X, ℝ))
    (next : A → B → C(X, X)) (d : ℝ≥0) (hd : d < 1) :
    let v := discountedValue as bs ha hb reward next d hd
    boundedShapley as bs ha hb reward next ((d : ℝ) • v) = v :=
  (discountedShapley_contracting as bs ha hb reward next d hd).fixedPoint_isFixedPt

theorem discountedValue_directedBound (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : A → B → C(X, ℝ))
    (next : A → B → C(X, X)) (D : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ D x y)
    (hT : ∀ x y a, a ∈ as → ∀ b, b ∈ bs →
      reward a b x - reward a b y + D (next a b x) (next a b y) ≤ D x y)
    (d : ℝ≥0) (hd : d < 1) :
    DirectedBound D (discountedValue as bs ha hb reward next d hd) := by
  let F := fun v : X →ᵇ ℝ => boundedShapley as bs ha hb reward next ((d : ℝ) • v)
  have hc : ContractingWith d F := discountedShapley_contracting as bs ha hb reward next d hd
  have hMap : MapsTo F {v | DirectedBound D v} {v | DirectedBound D v} := by
    intro v hv
    exact discountedShapley_preserves_bound as bs ha hb reward next D hn hT d.coe_nonneg
      (by exact_mod_cast hd.le) hv
  have hzero : (0 : X →ᵇ ℝ) ∈ {v | DirectedBound D v} := by
    intro x y
    simpa using hn x y
  exact (isClosed_directedBound D).mem_of_tendsto (hc.tendsto_iterate_fixedPoint 0)
    (Eventually.of_forall fun n => hMap.iterate n hzero)

end ProjectedShapley
