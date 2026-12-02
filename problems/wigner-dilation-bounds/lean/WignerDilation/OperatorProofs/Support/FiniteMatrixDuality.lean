import WignerDilation.OperatorProofs.Support.HermitianPositiveCone
import WignerDilation.OperatorProofs.Support.ConicEqualityDuality

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Finite normalized matrix moment programs and attained matrix duality -/

namespace WignerDilation.OperatorProofs.Support.FiniteMatrixDuality

open Matrix MatrixTracePairing HermitianTraceDuality HermitianPositiveCone
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {Q ι κ : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [Fintype κ]

/-- The real trace on the actual Hermitian subspace. -/
def hermTrace : Herm Q →ₗ[ℝ] ℝ := tr.comp (Herm Q).subtype

omit [DecidableEq Q] in
@[simp] theorem hermTrace_apply (A : Herm Q) : hermTrace A = tr (A : Matrix Q Q ℂ) := rfl

/-- Scalar-coefficient Hermitian moment equations. -/
def momentMap (a : κ → ι → ℝ) : (ι → Herm Q) →ₗ[ℝ] (κ → Herm Q) :=
  LinearMap.pi fun k => ∑ i, a k i • LinearMap.proj i

omit [Fintype Q] [DecidableEq Q] [Fintype κ] in
@[simp] theorem momentMap_apply (a : κ → ι → ℝ) (W : ι → Herm Q) (k : κ) :
    momentMap a W k = ∑ i, a k i • W i := by simp [momentMap]

/-- The weighted trace objective. -/
def cost (c : ι → ℝ) : (ι → Herm Q) →ₗ[ℝ] ℝ :=
  ∑ i, c i • hermTrace.comp (LinearMap.proj i)

omit [DecidableEq Q] in
@[simp] theorem cost_apply (c : ι → ℝ) (W : ι → Herm Q) :
    cost c W = ∑ i, c i * hermTrace (W i) := by simp [cost]

/-- A real functional on a matrix family has ordinary Hermitian coordinate representatives. -/
theorem represent_functional (f : (κ → Herm Q) →ₗ[ℝ] ℝ) :
    ∃ Y : κ → Herm Q, ∀ B, f B = ∑ k, dualMap (Y k) (B k) := by
  classical
  have hex (k : κ) := dualMap_bijective.surjective
    (f.comp (LinearMap.single ℝ (fun _ : κ => Herm Q) k))
  choose Y hY using hex
  refine ⟨Y, fun B => ?_⟩
  calc
    f B = f (∑ k, Pi.single k (B k)) := by rw [Finset.univ_sum_single]
    _ = ∑ k, dualMap (Y k) (B k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact (congrArg (fun g : Module.Dual ℝ (Herm Q) => g (B k)) (hY k)).symm

/-- Feasibility retains the actual PSD constraints. -/
def feasible (a : κ → ι → ℝ) (b : κ → Herm Q) : Set (ι → Herm Q) :=
  {W | (∀ i, (W i : Matrix Q Q ℂ).PosSemidef) ∧ momentMap a W = b}

omit [Fintype Q] [DecidableEq Q] [Fintype κ] in
/-- The normalized positive moment fiber is compact. -/
theorem feasible_isCompact [Finite Q] [Finite κ] (a : κ → ι → ℝ) (b : κ → Herm Q)
    (k₀ : κ) (ha : ∀ i, a k₀ i = 1) : IsCompact (feasible a b) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite κ
  apply Metric.isCompact_of_isClosed_isBounded
  · have hp : IsClosed {W : ι → Herm Q | ∀ i, (W i : Matrix Q Q ℂ).PosSemidef} := by
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      exact PositiveMoments.isClosed_positive.preimage
        (continuous_subtype_val.comp (continuous_apply i))
    exact hp.inter (isClosed_eq (momentMap a).continuous_of_finiteDimensional continuous_const)
  · let q := max 0 (hermTrace (b k₀))
    apply (Metric.isBounded_closedBall (x := (0 : ι → Herm Q)) (r := q)).subset
    intro W hW
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    have hsum : ∑ j, W j = b k₀ := by
      have h := congrFun hW.2 k₀
      simpa only [momentMap_apply, ha, one_smul] using h
    have hpos (j : ι) : 0 ≤ hermTrace (W j) :=
      (RCLike.nonneg_iff.mp (hW.1 j).trace_nonneg).1
    have htrace : hermTrace (W i) ≤ hermTrace (b k₀) := by
      rw [← hsum, map_sum]
      exact Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
    exact (PositiveMatrixGeometry.norm_le_trace _ (hW.1 i)).trans
      (htrace.trans (le_max_right _ _))

omit [DecidableEq Q] [Fintype κ] in
/-- Every nonempty normalized finite matrix moment fiber has an attained weighted minimum. -/
theorem minimum_attained [Finite κ] (a : κ → ι → ℝ) (b : κ → Herm Q) (c : ι → ℝ)
    (k₀ : κ) (ha : ∀ i, a k₀ i = 1) (hne : (feasible a b).Nonempty) :
    ∃ W ∈ feasible a b, ∀ V ∈ feasible a b, cost c W ≤ cost c V :=
  (feasible_isCompact a b k₀ ha).exists_isMinOn hne
    (cost c).continuous_of_finiteDimensional.continuousOn

/-- A family certificate is equivalent to its finitely many actual PSD slacks. -/
theorem certificate_iff (a : κ → ι → ℝ) (c : ι → ℝ) (Y : κ → Herm Q) :
    (∀ W : ι → Herm Q, W ∈ productCone ι →
      (∑ k, dualMap (Y k) (momentMap a W k)) ≤ cost c W) ↔
    ∀ i, (c i • (1 : Matrix Q Q ℂ) - ∑ k, a k i • (Y k : Matrix Q Q ℂ)).PosSemidef := by
  classical
  have hslack (i : ι) :
      (c i • (1 : Matrix Q Q ℂ) - ∑ k, a k i • (Y k : Matrix Q Q ℂ)).IsHermitian := by
    apply Matrix.IsHermitian.sub
    · exact Matrix.isHermitian_one.smul (show IsSelfAdjoint (c i) from rfl)
    · change (∑ k, a k i • (Y k : Matrix Q Q ℂ)).conjTranspose = _
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact (hermitian (Y k)).smul (show IsSelfAdjoint (a k i) from rfl)
  let D : ι → Herm Q := fun i => ⟨_, hslack i⟩
  have gap (W : ι → Herm Q) :
      cost c W - ∑ k, dualMap (Y k) (momentMap a W k) = ∑ i, dualMap (D i) (W i) := by
    simp only [cost_apply, momentMap_apply, map_sum, map_smul, smul_eq_mul,
      dualMap_apply, D, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mul,
      map_sub, hermTrace_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib]
  constructor
  · intro h i
    apply (positive_iff_pair_nonnegative (D i)).mpr
    intro B hB
    have hp : Pi.single i B ∈ productCone ι := by
      intro j
      by_cases hji : j = i
      · subst j; simpa using hB
      · simp [Pi.single_eq_of_ne hji, cone, Matrix.PosSemidef.zero]
    have hg := sub_nonneg.mpr (h (Pi.single i B) hp)
    rw [gap] at hg
    simpa only [Pi.single_apply, apply_ite, map_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using hg
  · intro h W hW
    apply sub_nonneg.mp
    rw [gap]
    exact Finset.sum_nonneg fun i _ =>
      (positive_iff_pair_nonnegative (D i)).mp (h i) (W i) (hW i)

/-- A normalized finite matrix program with a genuine strictly positive feasible point has
an attained matrix dual, obtained from conic separation rather than assumed SDP duality. -/
theorem attained_matrix_dual (a : κ → ι → ℝ) (b : κ → Herm Q) (c : ι → ℝ)
    (k₀ : κ) (ha : ∀ i, a k₀ i = 1) (hsurj : Function.Surjective (momentMap (Q := Q) a))
    (W₀ : ι → Herm Q) (hW₀ : momentMap a W₀ = b)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ i, ε • (1 : Matrix Q Q ℂ) ≤ (W₀ i : Matrix Q Q ℂ)) :
    ∃ W ∈ feasible a b, ∃ Y : κ → Herm Q,
      cost c W = ∑ k, dualMap (Y k) (b k) ∧
      (∀ i, (c i • (1 : Matrix Q Q ℂ) -
        ∑ k, a k i • (Y k : Matrix Q Q ℂ)).PosSemidef) ∧
      ∀ V ∈ feasible a b, cost c W ≤ cost c V := by
  have hi := product_mem_interior W₀ ε hε hmargin
  have hp : W₀ ∈ productCone ι := interior_subset hi
  obtain ⟨W, hW, hmin⟩ := minimum_attained a b c k₀ ha ⟨W₀, hp, hW₀⟩
  obtain ⟨f, hf, hbound⟩ := ConicEqualityDuality.attained_dual
    (productCone (Q := Q) ι)
    (show (0 : ι → Herm Q) ∈ productCone ι from fun _ => Matrix.PosSemidef.zero)
    (momentMap a) (cost c) hsurj b
    W₀ hi hW₀ W hW.1 hW.2 (fun V hV he => hmin V ⟨hV, he⟩)
  obtain ⟨Y, hY⟩ := represent_functional f
  refine ⟨W, hW, Y, ?_, ?_, hmin⟩
  · exact hf.symm.trans (hY b)
  · apply (certificate_iff a c Y).mp
    intro V hV
    rw [← hY]
    exact hbound V hV

end

end WignerDilation.OperatorProofs.Support.FiniteMatrixDuality
