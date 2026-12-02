import WignerDilation.OperatorProofs.ExactBounds
import WignerDilation.OperatorProofs.Support.FiniteMatrixDuality
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Sequences

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter Finset MatrixTracePairing HermitianTraceDuality
open HermitianPositiveCone FiniteMatrixDuality
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {Q ι κ J : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype κ]

omit [Fintype Q] [DecidableEq Q] [Fintype κ] in
/-- The range of a finite positive moment cone is closed when it retains the total mass. -/
theorem positiveMomentRange_isClosed [Finite Q] [Finite κ] (a : κ → J → ℝ) (k₀ : κ)
    (ha : ∀ j, a k₀ j = 1) :
    IsClosed (momentMap (Q := Q) a '' (productCone (Q := Q) J : Set (J → Herm Q))) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite κ
  let C : Set (J → Herm Q) := productCone (Q := Q) J
  let A := momentMap (Q := Q) a
  have hC : IsClosed C := by
    change IsClosed {W : J → Herm Q | ∀ i, (W i : Matrix Q Q ℂ).PosSemidef}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ PositiveMoments.isClosed_positive.preimage
      (continuous_subtype_val.comp (continuous_apply i))
  apply IsSeqClosed.isClosed
  intro u b hu hlim
  choose W hW hWu using fun n ↦ hu n
  have ht : Tendsto (fun n ↦ hermTrace (u n k₀)) atTop (𝓝 (hermTrace (b k₀))) :=
    (hermTrace (Q := Q)).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      ((continuous_apply k₀).continuousAt.tendsto.comp hlim)
  obtain ⟨T, hT⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hT₀ : 0 ≤ T := (norm_nonneg (hermTrace (u 0 k₀))).trans (hT _ ⟨0, rfl⟩)
  have hWb (n : ℕ) : W n ∈ Metric.closedBall (0 : J → Herm Q) T := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hT₀]
    intro j
    have hsum : ∑ i, W n i = u n k₀ := by
      simpa only [momentMap_apply, ha, one_smul] using congrFun (hWu n) k₀
    have hp (i : J) : 0 ≤ hermTrace (W n i) :=
      (RCLike.nonneg_iff.mp (hW n i).trace_nonneg).1
    have htrace : hermTrace (W n j) ≤ hermTrace (u n k₀) := by
      rw [← hsum, map_sum]
      exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
    exact (PositiveMatrixGeometry.norm_le_trace _ (hW n j)).trans (htrace.trans
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hT _ ⟨n, rfl⟩)))
  obtain ⟨V, _, s, hs, hVs⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hWb
  have hVC : V ∈ C := hC.mem_of_tendsto hVs (Eventually.of_forall fun n ↦ hW (s n))
  refine ⟨V, hVC, ?_⟩
  have ht₁ : Tendsto (fun n ↦ A (W (s n))) atTop (𝓝 (A V)) :=
    A.continuous_of_finiteDimensional.continuousAt.tendsto.comp hVs
  have ht₂ : Tendsto (fun n ↦ A (W (s n))) atTop (𝓝 b) := by
    simp_rw [A, hWu]
    exact hlim.comp hs.tendsto_atTop
  exact tendsto_nhds_unique ht₁ ht₂

/-- Coefficients of total mass and signs for the finite moment equations. -/
def signMomentCoefficients : Option ι → Signs ι → ℝ
  | none, _ => 1
  | some i, ε => sign ε i

/-- The total and signed moments of the specified tuple, as Hermitian matrices. -/
def signMomentTarget (Y : ι → Herm Q) : Option ι → Herm Q
  | none => ⟨1, Matrix.isHermitian_one⟩
  | some i => Y i

/-- The signed test at a vertex, with the constant coordinate included. -/
def signPencil (T : Option ι → Herm Q) (ε : Signs ι) : Matrix Q Q ℂ :=
  ∑ k, signMomentCoefficients k ε • (T k : Matrix Q Q ℂ)

/-- If every positive sign pencil has nonnegative pairing at the actual tuple, a
normalized positive sign joint family exists. The contrapositive is strict separation
of the closed image of the finite product of PSD cones. -/
theorem joint_of_nonnegative_signPencils (Y : ι → Herm Q)
    (hY : ∀ T : Option ι → Herm Q, (∀ ε, (signPencil T ε).PosSemidef) →
      0 ≤ ∑ k, dualMap (T k) (signMomentTarget Y k)) :
    ∃ E, Joint (fun i ↦ (Y i : Matrix Q Q ℂ)) E := by
  let a : Option ι → Signs ι → ℝ := signMomentCoefficients
  let A := momentMap (Q := Q) a
  let C := (productCone (Q := Q) (Signs ι)).map A
  let b := signMomentTarget Y
  have hclosed : IsClosed (C : Set (Option ι → Herm Q)) :=
    positiveMomentRange_isClosed a none (fun _ ↦ rfl)
  have hb : b ∈ C := by
    by_contra h
    obtain ⟨f, u, hbu, huC⟩ := geometric_hahn_banach_point_closed C.convex hclosed h
    have h₀ : (0 : Option ι → Herm Q) ∈ C := by
      exact ⟨0, fun _ ↦ Matrix.PosSemidef.zero, map_zero A⟩
    have hu : u < 0 := by simpa using huC 0 h₀
    have hp (x : Option ι → Herm Q) (hx : x ∈ C) : 0 ≤ f x := by
      by_contra! hn
      let r : ℝ := (u - 1) / f x
      have hr : 0 < r := div_pos_of_neg_of_neg (by linarith) hn
      have hu' := huC (r • x) (C.smul_mem hr hx)
      rw [map_smul, smul_eq_mul] at hu'
      have hr' : r * f x = u - 1 := by dsimp [r]; exact div_mul_cancel₀ _ hn.ne
      linarith
    obtain ⟨T, hT⟩ := represent_functional f.toLinearMap
    have hcert : ∀ ε : Signs ι, (signPencil T ε).PosSemidef := by
      have htest : ∀ W : Signs ι → Herm Q, W ∈ productCone (Signs ι) →
          (∑ k, dualMap ((-T) k) (momentMap a W k)) ≤ cost (fun _ ↦ 0) W := by
        intro W hW
        have hh := hp (A W) ⟨W, hW, rfl⟩
        rw [show f (A W) = ∑ k, dualMap (T k) (A W k) from hT (A W)] at hh
        simpa only [Pi.neg_apply, map_neg, LinearMap.neg_apply, Finset.sum_neg_distrib,
          cost_apply, zero_mul, Finset.sum_const_zero, neg_nonpos] using hh
      have hc := (certificate_iff a (fun _ ↦ 0) (-T)).mp htest
      intro ε
      simpa only [signPencil, a, Pi.neg_apply, Submodule.coe_neg, smul_neg,
        Finset.sum_neg_distrib, zero_smul, sub_neg_eq_add, zero_add] using hc ε
    have hf := hY T hcert
    rw [show f b = ∑ k, dualMap (T k) (signMomentTarget Y k) from hT b] at hbu
    linarith
  obtain ⟨W, hW, hEq⟩ := hb
  refine ⟨fun ε ↦ (W ε : Matrix Q Q ℂ), hW, ?_, ?_⟩
  · have he : ∑ ε, W ε = b none := by
      simpa only [A, momentMap_apply, a, signMomentCoefficients, one_smul] using congrFun hEq none
    simpa only [Submodule.coe_sum, b, signMomentTarget] using
      congrArg (fun z : Herm Q ↦ (z : Matrix Q Q ℂ)) he
  · intro i
    have he : ∑ ε, sign ε i • W ε = b (some i) := by
      simpa only [A, momentMap_apply, a, signMomentCoefficients] using congrFun hEq (some i)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, b, signMomentTarget] using
      congrArg (fun z : Herm Q ↦ (z : Matrix Q Q ℂ)) he

end

end WignerDilation.OperatorProofs
