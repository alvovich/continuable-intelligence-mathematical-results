import ProjectedShapley.Comparison
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Normed.MulAction

/-! # Discounted ordered games on compact state spaces -/

open Filter Set
open scoped Topology NNReal BoundedContinuousFunction

namespace ProjectedShapley

variable {A B X Y : Type*} [TopologicalSpace X] [CompactSpace X]

theorem continuous_orderedValue [TopologicalSpace Y] (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (f : A → B → Y → ℝ)
    (h : ∀ a ∈ as, ∀ b ∈ bs, Continuous (f a b)) :
    Continuous (fun y => orderedValue as bs ha hb fun a b => f a b y) := by
  exact Continuous.finset_inf'_apply ha (fun a hA =>
    Continuous.finset_sup'_apply hb fun b hB => h a hA b hB)

noncomputable def boundedShapley (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (reward : A → B → C(X, ℝ)) (next : A → B → C(X, X))
    (w : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => orderedValue as bs ha hb fun a b =>
    reward a b x + w (next a b x), continuous_orderedValue as bs ha hb _ fun a _ b _ =>
      (reward a b).continuous.add (w.continuous.comp (next a b).continuous)⟩

theorem boundedShapley_apply (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (reward : A → B → C(X, ℝ)) (next : A → B → C(X, X)) (w : X →ᵇ ℝ) (x : X) :
    boundedShapley as bs ha hb reward next w x =
      orderedValue as bs ha hb fun a b => reward a b x + w (next a b x) := rfl

theorem boundedShapley_shift (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (reward : A → B → C(X, ℝ)) (next : A → B → C(X, X)) (w : X →ᵇ ℝ) (c : ℝ) :
    boundedShapley as bs ha hb reward next (w + BoundedContinuousFunction.const X c) =
      boundedShapley as bs ha hb reward next w + BoundedContinuousFunction.const X c := by
  ext x
  simp only [boundedShapley_apply, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.const_apply, ← add_assoc, orderedValue_shift]

theorem boundedShapley_lipschitz (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (reward : A → B → C(X, ℝ)) (next : A → B → C(X, X)) :
    LipschitzWith 1 (boundedShapley as bs ha hb reward next) := by
  apply LipschitzWith.mk_one
  intro v w
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro x
  rw [Real.dist_eq]
  apply abs_sub_le_iff.mpr
  have h (v w : X →ᵇ ℝ) :
      boundedShapley as bs ha hb reward next v x ≤
        boundedShapley as bs ha hb reward next w x + dist v w := by
    rw [boundedShapley_apply, boundedShapley_apply, ← orderedValue_shift]
    apply orderedValue_mono
    intro a _ b _
    have hbnd := BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) (next a b x)
    rw [Real.dist_eq] at hbnd
    linarith [le_abs_self (v (next a b x) - w (next a b x))]
  constructor
  · linarith [h v w]
  · linarith [h w v, dist_comm v w]

theorem discountedShapley_contracting (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (reward : A → B → C(X, ℝ)) (next : A → B → C(X, X))
    (d : ℝ≥0) (hd : d < 1) :
    ContractingWith d (fun w : X →ᵇ ℝ => boundedShapley as bs ha hb reward next ((d : ℝ) • w)) := by
  refine ⟨hd, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro v w
  calc
    _ ≤ dist ((d : ℝ) • v) ((d : ℝ) • w) := by
      simpa only [NNReal.coe_one, one_mul] using
        (boundedShapley_lipschitz as bs ha hb reward next).dist_le_mul
          ((d : ℝ) • v) ((d : ℝ) • w)
    _ ≤ (d : ℝ) * dist v w := by
      apply (BoundedContinuousFunction.dist_le (mul_nonneg d.coe_nonneg dist_nonneg)).mpr
      intro x
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, Real.dist_eq,
        ← mul_sub, abs_mul, abs_of_nonneg d.coe_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.dist_eq] using
          BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) x) d.coe_nonneg

end ProjectedShapley
