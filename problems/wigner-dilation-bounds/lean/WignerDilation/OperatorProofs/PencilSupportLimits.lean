import WignerDilation.OperatorProofs.PencilSupportCone
import WignerDilation.OperatorProofs.PencilOrderLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Norm convergence gives support convergence for the actual pencils -/

open Filter Metric Set TopologicalSpace
open scoped Topology CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

open HermitianTraceDuality FiniteMatrixDuality MatrixTracePairing

variable {ι Q A : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
  {Aseq : ℕ → Type*} [∀ k, CStarAlgebra (Aseq k)] [∀ k, PartialOrder (Aseq k)]
  [∀ k, StarOrderedRing (Aseq k)] [∀ k, Nontrivial (Aseq k)]

omit [Nontrivial A] in
/-- Pointwise affine pencil norm convergence preserves the convergence after varying only
the constant coefficient through a convergent sequence. The scalar embedding is isometric. -/
theorem tendsto_varying_constant_pencil_norm {Y : (k : ℕ) → ι → Aseq k} {Z : ι → A}
    (norms : ∀ v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ), Tendsto (fun k => ‖supportPencil (Y k) v‖)
      atTop (𝓝 ‖supportPencil Z v‖))
    {φ : ℕ → ℕ} (hs : StrictMono φ) {B : ℕ → Herm Q} {D : Herm Q}
    (hB : Tendsto B atTop (𝓝 D)) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    Tendsto (fun j => ‖supportPencil (Y (φ j)) (B j, f)‖) atTop (𝓝 ‖supportPencil Z (D, f)‖) := by
  have h₁ := (norms (D, f)).comp hs.tendsto_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  have H := (Metric.tendsto_nhds.mp h₁) (ε / 2) he
  have bound := (Metric.tendsto_nhds.mp hB) (ε / 2) he
  filter_upwards [H, bound] with j hj hb
  let c := ‖supportPencil Z (D, f)‖
  calc
    dist ‖supportPencil (Y (φ j)) (B j, f)‖ c ≤
        dist ‖supportPencil (Y (φ j)) (B j, f)‖ ‖supportPencil (Y (φ j)) (D, f)‖ +
        dist ‖supportPencil (Y (φ j)) (D, f)‖ c := dist_triangle _ _ _
    _ ≤ ‖B j - D‖ + dist ‖supportPencil (Y (φ j)) (D, f)‖ c := by
      gcongr
      rw [Real.dist_eq]
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [supportPencil_sub_const, scalarMatrixBlock_norm]
      rfl
    _ < ε := by
      change dist (B j) D < _ at hb
      rw [dist_eq_norm] at hb
      change dist ‖supportPencil (Y (φ j)) (D, f)‖ c < _ at hj
      linarith

private theorem shift_sub_supportPencil {S : Type*} [CStarAlgebra S] (Y : ι → S)
    (r : ℝ) (B : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    algebraMap ℝ (CStarMatrix Q Q S) r - supportPencil Y (B, f) =
      supportPencil Y (r • (⟨1, Matrix.isHermitian_one⟩ : Herm Q) - B, -f) := by
  rw [← supportPencil_algebraMap (ι := ι) Y, ← map_sub]
  simp

private theorem shift_add_supportPencil {S : Type*} [CStarAlgebra S] (Y : ι → S)
    (r : ℝ) (B : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    supportPencil Y (B + r • (⟨1, Matrix.isHermitian_one⟩ : Herm Q), f) =
      supportPencil Y (B, f) + algebraMap ℝ (CStarMatrix Q Q S) r := by
  rw [← supportPencil_algebraMap (ι := ι) Y, ← map_add]
  simp

private theorem exact_pencil_support {S : Type*} [CStarAlgebra S] [PartialOrder S]
    [StarOrderedRing S] [Nontrivial S] {X : ι → S} (selfX : ∀ i, IsSelfAdjoint (X i))
    {D : NonemptyCompacts (ι → Herm Q)} (setD : (D : Set (ι → Herm Q)) =
      dualFeasible (pencilSupportCone (Q := Q) X))
    (f : (ι → Herm Q) →L[ℝ] ℝ) (r : ℝ) :
    levelSupport D f ≤ r ↔ ∃ B : Herm Q, 0 ≤ supportPencil X (B, f) ∧ hermTrace B ≤ r := by
  let C := pencilSupportCone (Q := Q) X
  have closed : IsClosed (C : Set (((ι → Herm Q) →L[ℝ] ℝ) × ℝ)) :=
    pencilSupportCone_isClosed selfX
  have eq : C.closure = C := ConvexCone.closure_eq.mpr closed.closure_eq
  have hset : dualFeasible C = (D : Set (ι → Herm Q)) := setD.symm
  have iffSupport := mem_supportCone_closure_iff C (zero_mem_pencilSupportCone X)
    (vertical_mem_pencilSupportCone X) (exists_direction_pencilSupportCone selfX) f r
  rw [eq, hset] at iffSupport
  have hBound : (∀ x ∈ (D : Set (ι → Herm Q)), f x ≤ r) ↔ levelSupport D f ≤ r :=
    ⟨levelSupport_le, fun h x hx => (apply_le_levelSupport hx f).trans h⟩
  exact (iffSupport.trans hBound).symm

set_option maxHeartbeats 500000 in
-- This test uses two shifted norm limits across the dependent sequence of algebras.
omit [Nontrivial A] in
private theorem preserve_varying_pencil_positivity
    {Y : (k : ℕ) → ι → Aseq k} {Z : ι → A} (selfZ : ∀ i, IsSelfAdjoint (Z i))
    (norms : ∀ v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ), Tendsto (fun k => ‖supportPencil (Y k) v‖)
      atTop (𝓝 ‖supportPencil Z v‖))
    (f : (ι → Herm Q) →L[ℝ] ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (B : ℕ → Herm Q) (D : Herm Q) (conv : Tendsto B atTop (𝓝 D))
    (pos : ∀ᶠ j in atTop, 0 ≤ supportPencil (Y (φ j)) (B j, f)) :
    0 ≤ supportPencil Z (D, f) := by
  let r := ‖supportPencil Z (D, f)‖ + 1
  have hbound := (tendsto_varying_constant_pencil_norm norms hφ conv f).eventually_lt_const
    (show ‖supportPencil Z (D, f)‖ < r by dsimp [r]; linarith)
  let unit : Herm Q := ⟨1, Matrix.isHermitian_one⟩
  have shift : Tendsto (fun j => ‖algebraMap ℝ (CStarMatrix Q Q (Aseq (φ j))) r -
      supportPencil (Y (φ j)) (B j, f)‖) atTop
      (𝓝 ‖algebraMap ℝ (CStarMatrix Q Q A) r - supportPencil Z (D, f)‖) := by
    simp only [shift_sub_supportPencil]
    exact tendsto_varying_constant_pencil_norm norms hφ
      (tendsto_const_nhds (x := r • unit) |>.sub conv) (-f)
  exact pencil_nonneg_of_occasionally_nonneg
    (Aseq := fun j => CStarMatrix Q Q (Aseq (φ j))) (supportPencil_selfAdjoint selfZ (D, f))
    (hbound.mono fun _ h => h.le) pos.frequently shift

set_option maxHeartbeats 500000 in
-- The coefficient shift is elaborated in several amplified ambient algebras.
omit [Nontrivial A] [∀ k, Nontrivial (Aseq k)] in
private theorem recover_positive_pencil
    {Y : (k : ℕ) → ι → Aseq k} {Z : ι → A} (selfY : ∀ k i, IsSelfAdjoint (Y k i))
    (norms : ∀ v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ), Tendsto (fun k => ‖supportPencil (Y k) v‖)
      atTop (𝓝 ‖supportPencil Z v‖))
    (f : (ι → Herm Q) →L[ℝ] ℝ) (B : Herm Q) (hB : 0 ≤ supportPencil Z (B, f))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : Herm Q, 0 ≤ supportPencil (Y k) (D, f) ∧
      hermTrace D < hermTrace B + ε := by
  let r := ‖supportPencil Z (B, f)‖
  let δ := ε / (Fintype.card Q + 1 : ℝ)
  have pos : 0 < δ := div_pos hε (by positivity)
  let unit : Herm Q := ⟨1, Matrix.isHermitian_one⟩
  have shift : Tendsto (fun k => ‖algebraMap ℝ (CStarMatrix Q Q (Aseq k)) r -
      supportPencil (Y k) (B, f)‖) atTop
      (𝓝 ‖algebraMap ℝ (CStarMatrix Q Q A) r - supportPencil Z (B, f)‖) := by
    simp only [shift_sub_supportPencil]
    exact norms (r • unit - B, -f)
  have hP := eventually_positive_pencil_shift (Aseq := fun k => CStarMatrix Q Q (Aseq k))
    (fun k => supportPencil_selfAdjoint (selfY k) (B, f)) hB (le_rfl (a := r)) pos shift
  filter_upwards [hP] with k hk
  refine ⟨B + δ • unit, by rwa [shift_add_supportPencil], ?_⟩
  have traceUnit : hermTrace unit = (Fintype.card Q : ℝ) := by
    simp [unit, hermTrace_apply, tr_apply]
  rw [map_add, map_smul, smul_eq_mul, traceUnit]
  have eq : ε / (Fintype.card Q + 1 : ℝ) * (Fintype.card Q + 1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  have lt : (Fintype.card Q : ℝ) < Fintype.card Q + 1 := by linarith
  have ratio := (mul_lt_mul_of_pos_left lt pos).trans_eq eq
  exact add_lt_add_right ratio _

private theorem tendsto_levelSupport_for_pencil_sets
    {Y : (k : ℕ) → ι → Aseq k} {Z : ι → A}
    (selfY : ∀ k i, IsSelfAdjoint (Y k i)) (selfZ : ∀ i, IsSelfAdjoint (Z i))
    (norms : ∀ v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ), Tendsto (fun k => ‖supportPencil (Y k) v‖)
      atTop (𝓝 ‖supportPencil Z v‖))
    {K : ℕ → NonemptyCompacts (ι → Herm Q)} {L : NonemptyCompacts (ι → Herm Q)}
    (setK : ∀ k, (K k : Set (ι → Herm Q)) = dualFeasible (pencilSupportCone (Q := Q) (Y k)))
    (setL : (L : Set (ι → Herm Q)) = dualFeasible (pencilSupportCone (Q := Q) Z))
    (f : (ι → Herm Q) →L[ℝ] ℝ) :
    Tendsto (fun n => levelSupport (K n) f) atTop (𝓝 (levelSupport L f)) := by
  apply tendsto_levelSupport_of_certificates f hermTrace
    (hermTrace (Q := Q)).continuous_of_finiteDimensional
    (fun k B => 0 ≤ supportPencil (Y k) (B, f)) (fun B => 0 ≤ supportPencil Z (B, f))
    (fun k => exact_pencil_support (selfY k) (setK k) f)
    (exact_pencil_support selfZ setL f)
  · intro T
    let r := ‖supportPencil Z (0, f)‖ + 1
    let C := closedBall (0 : Herm Q) (T + (Fintype.card Q + 1 : ℝ) * r)
    refine ⟨C, isCompact_closedBall _ _, ?_⟩
    have hbound : ∀ᶠ k in atTop, ‖supportPencil (Y k) (0, f)‖ < r :=
      (norms (0, f)).eventually_lt_const (by dsimp [r]; linarith)
    exact hbound.mono fun k hk B hB htr => mem_closedBall_zero_iff.mpr
      (supportPencil_norm_bound (selfY k) hk.le hB htr)
  · exact preserve_varying_pencil_positivity selfZ norms f
  · exact recover_positive_pencil selfY norms f

/-- Fixed-level convergence from all fixed affine matrix pencil norms. The range
membership premise is the exact positive-pencil duality, with no interior hypothesis. -/
theorem tendsto_pencil_sets_of_affine_norms
    {Y : (k : ℕ) → ι → Aseq k} {Z : ι → A}
    (selfY : ∀ k i, IsSelfAdjoint (Y k i)) (selfZ : ∀ i, IsSelfAdjoint (Z i))
    (norms : ∀ v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ), Tendsto (fun k => ‖supportPencil (Y k) v‖)
      atTop (𝓝 ‖supportPencil Z v‖))
    {K : ℕ → NonemptyCompacts (ι → Herm Q)} {L : NonemptyCompacts (ι → Herm Q)}
    (setK : ∀ k, (K k : Set (ι → Herm Q)) = dualFeasible (pencilSupportCone (Q := Q) (Y k)))
    (setL : (L : Set (ι → Herm Q)) = dualFeasible (pencilSupportCone (Q := Q) Z))
    {W : Set (ι → Herm Q)} (compact : IsCompact W) (bounded : ∀ k, (K k : Set _) ⊆ W) :
    Tendsto K atTop (𝓝 L) := by
  apply tendsto_of_levelSupport compact bounded
    (fun k => by rw [setK]; exact dualFeasible_convex _)
    (by rw [setL]; exact dualFeasible_convex _)
  exact tendsto_levelSupport_for_pencil_sets selfY selfZ norms setK setL

end WignerDilation.OperatorProofs
