import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.Star

/-! # Positive extension from a real unital self-adjoint subspace -/

namespace WignerDilation.OperatorProofs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The real normed space of self-adjoint elements of the ambient C-star algebra. -/
abbrev RealSelfAdjoint (A : Type*) [CStarAlgebra A] :=
  ↥(selfAdjoint.submodule ℝ A)

/-- The same identity regarded as an element of the real self-adjoint space. -/
def realSelfAdjointUnit : RealSelfAdjoint A := ⟨1, IsSelfAdjoint.one A⟩

omit [PartialOrder A] [StarOrderedRing A] in
private theorem realSelfAdjoint_unit_smul (r : ℝ) :
    ((r • realSelfAdjointUnit : RealSelfAdjoint A) : A) = algebraMap ℝ A r :=
  (Algebra.algebraMap_eq_smul_one r).symm

/-- A positive functional on any real self-adjoint subspace containing the unit
extends to a positive functional on the whole real self-adjoint part. -/
theorem extend_positive_realSelfAdjoint
    (S : Submodule ℝ (RealSelfAdjoint A)) (hS : realSelfAdjointUnit ∈ S)
    (f : S →ₗ[ℝ] ℝ) (hf : ∀ x : S, 0 ≤ ((x : RealSelfAdjoint A) : A) → 0 ≤ f x) :
    ∃ g : RealSelfAdjoint A →L[ℝ] ℝ,
      (∀ x : S, g x = f x) ∧ ∀ x : RealSelfAdjoint A, 0 ≤ (x : A) → 0 ≤ g x := by
  let e : S := ⟨realSelfAdjointUnit, hS⟩
  have hfe : 0 ≤ f e := hf e (show 0 ≤ (1 : A) from zero_le_one)
  have hfMono (x y : S) (h : ((x : RealSelfAdjoint A) : A) ≤ ((y : RealSelfAdjoint A) : A)) :
      f x ≤ f y := by
    have hsub : 0 ≤ ((y - x : S) : RealSelfAdjoint A).val := sub_nonneg.mpr h
    simpa only [map_sub, sub_nonneg] using hf (y - x) hsub
  have hfBound (x : S) : ‖f x‖ ≤ f e * ‖x‖ := by
    let r := ‖x‖
    have hx : IsSelfAdjoint ((x : RealSelfAdjoint A) : A) := x.val.property
    have hi : ((r • e : S) : RealSelfAdjoint A).val = algebraMap ℝ A r :=
      realSelfAdjoint_unit_smul r
    have hu := hfMono x (r • e) (hi ▸ by exact hx.le_algebraMap_norm_self)
    have hl := hfMono (- (r • e)) x (by
      change -((r • e : S) : RealSelfAdjoint A).val ≤ _
      rw [hi]
      exact hx.neg_algebraMap_norm_le_self)
    rw [map_smul, smul_eq_mul] at hu
    rw [map_neg, map_smul, smul_eq_mul] at hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let F : S →L[ℝ] ℝ := f.mkContinuous (f e) hfBound
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq S F
  have hN := hn.trans_le (F.opNorm_le_bound hfe hfBound)
  have hge : g realSelfAdjointUnit = f e := hg e
  refine ⟨g, hg, fun x hx => ?_⟩
  let z : RealSelfAdjoint A := ‖x‖ • realSelfAdjointUnit - x
  have hz : 0 ≤ (z : A) := by
    change 0 ≤ (‖x‖ • realSelfAdjointUnit : RealSelfAdjoint A).val - x.val
    rw [realSelfAdjoint_unit_smul, sub_nonneg]
    exact (IsSelfAdjoint.of_nonneg hx).le_algebraMap_norm_self
  have hzle : (z : A) ≤ algebraMap ℝ A ‖x‖ := by
    change (‖x‖ • realSelfAdjointUnit : RealSelfAdjoint A).val - x.val ≤ _
    rw [realSelfAdjoint_unit_smul]
    exact sub_le_self _ hx
  have hzNorm : ‖z‖ ≤ ‖x‖ :=
    (CStarAlgebra.norm_le_iff_le_algebraMap (z : A) (norm_nonneg _) hz).mpr hzle
  have hgz : g z ≤ f e * ‖x‖ :=
    (Real.le_norm_self _).trans ((g.le_opNorm z).trans
      (mul_le_mul hN hzNorm (norm_nonneg _) hfe))
  rw [show z = ‖x‖ • realSelfAdjointUnit - x from rfl, map_sub, map_smul,
    smul_eq_mul, hge] at hgz
  linarith

end WignerDilation.OperatorProofs
