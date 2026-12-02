import WignerDilation.OperatorProofs.SupportPencils
import WignerDilation.OperatorProofs.ScalarMatrixBlock
import WignerDilation.OperatorProofs.CertificateLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The closed support cone of an actual tuple -/

open Filter Finset Metric Set TopologicalSpace
open scoped Topology CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

open HermitianTraceDuality FiniteMatrixDuality MatrixTracePairing

variable {ι Q A : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
theorem supportPencil_continuous (Y : ι → A) : Continuous (supportPencil (Q := Q) Y) :=
  (supportPencil (Q := Q) Y).continuous_of_finiteDimensional

omit [PartialOrder A] [StarOrderedRing A] in
theorem supportPencil_const (Y : ι → A) (B : Herm Q) :
    supportPencil Y (B, 0) = scalarMatrixBlock (A := A) B.val := by
  ext i j
  change affineMatrixPencil Y (supportCoefficients (B, 0)) i j = _
  simp [affineMatrixPencil_apply, supportCoefficients, scalarMatrixBlock_apply]

omit [PartialOrder A] [StarOrderedRing A] in
theorem supportPencil_split (Y : ι → A) (B : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    supportPencil Y (B, f) = scalarMatrixBlock (A := A) B.val + supportPencil Y (0, f) := by
  have h : (B, f) = (B, 0) + (0, f) := by simp
  rw [h, map_add, supportPencil_const]

omit [PartialOrder A] [StarOrderedRing A] in
theorem supportPencil_sub_const (Y : ι → A) (B D : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    supportPencil Y (B, f) - supportPencil Y (D, f) =
      scalarMatrixBlock (A := A) (B - D : Herm Q).val := by
  rw [supportPencil_split Y B f, supportPencil_split Y D f, Submodule.coe_sub,
    map_sub, add_sub_add_right_eq_sub]

omit [PartialOrder A] [StarOrderedRing A] in
/-- A real scalar constant coefficient gives exactly that scalar times the amplified unit. -/
theorem supportPencil_algebraMap (Y : ι → A) (r : ℝ) :
    supportPencil Y (r • (⟨1, Matrix.isHermitian_one⟩ : Herm Q), 0) =
      algebraMap ℝ (CStarMatrix Q Q A) r := by
  rw [supportPencil_const]
  change scalarMatrixBlock (A := A) (r • (1 : Matrix Q Q ℂ)) = _
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ((scalarMatrixBlock (A := A) (Q := Q)).restrictScalars ℝ).commutes r

/-- The natural support epigraph presentation uses one Hermitian constant as a witness. -/
noncomputable def pencilSupportCone (Y : ι → A) :
    ConvexCone ℝ (((ι → Herm Q) →L[ℝ] ℝ) × ℝ) where
  carrier := {p | ∃ B : Herm Q, 0 ≤ supportPencil Y (B, p.1) ∧ hermTrace B ≤ p.2}
  smul_mem' r hr p := by
    rintro ⟨B, hB, tr⟩
    refine ⟨r • B, ?_, ?_⟩
    · change 0 ≤ supportPencil Y (r • (B, p.1))
      rw [map_smul]
      exact smul_nonneg hr.le hB
    · change hermTrace (r • B) ≤ r * p.2
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left tr hr.le
  add_mem' p hp q hq := by
    obtain ⟨B, hB, trB⟩ := hp
    obtain ⟨D, hD, trD⟩ := hq
    refine ⟨B + D, ?_, ?_⟩
    · change 0 ≤ supportPencil Y ((B, p.1) + (D, q.1))
      rw [map_add]
      exact add_nonneg hB hD
    · change hermTrace (B + D) ≤ p.2 + q.2
      rw [map_add]
      exact add_le_add trB trD

theorem zero_mem_pencilSupportCone (Y : ι → A) :
    (0 : ((ι → Herm Q) →L[ℝ] ℝ) × ℝ) ∈ pencilSupportCone Y :=
  ⟨0, by
    change 0 ≤ supportPencil Y (0 : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ))
    rw [map_zero], by simp⟩

theorem vertical_mem_pencilSupportCone (Y : ι → A) :
    ((0, 1) : ((ι → Herm Q) →L[ℝ] ℝ) × ℝ) ∈ pencilSupportCone Y :=
  ⟨0, by
    change 0 ≤ supportPencil Y (0 : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ))
    rw [map_zero], by simp⟩

theorem exists_direction_pencilSupportCone {Y : ι → A} (self : ∀ i, IsSelfAdjoint (Y i))
    (f : (ι → Herm Q) →L[ℝ] ℝ) :
    ∃ r, (f, r) ∈ pencilSupportCone Y := by
  let V := supportPencil Y (0, f)
  let B : Herm Q := ‖V‖ • ⟨1, Matrix.isHermitian_one⟩
  use hermTrace B
  refine ⟨B, ?_, le_rfl⟩
  have s : (B, f) = (B, 0) + (0, f) := by simp
  change 0 ≤ supportPencil Y (B, f)
  rw [s, map_add, supportPencil_algebraMap]
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp
    ((supportPencil_selfAdjoint self (0, f)).neg_algebraMap_norm_le_self)

theorem supportPencil_norm_bound [Nontrivial A] {Y : ι → A} (self : ∀ i, IsSelfAdjoint (Y i))
    {B : Herm Q} {f : (ι → Herm Q) →L[ℝ] ℝ} {r T : ℝ}
    (hV : ‖supportPencil Y (0, f)‖ ≤ r) (hB : 0 ≤ supportPencil Y (B, f))
    (htr : hermTrace B ≤ T) :
    ‖B‖ ≤ T + (Fintype.card Q + 1 : ℝ) * r := by
  rw [supportPencil_split] at hB
  exact constant_block_norm_bound B.property (supportPencil_selfAdjoint self (0, f)) hV hB htr

/-- Projection to the support epigraph is closed, because a bounded positive test
direction and bounded upper trace force bounded constant blocks. -/
theorem pencilSupportCone_isClosed [Nontrivial A] {Y : ι → A} (self : ∀ i, IsSelfAdjoint (Y i)) :
    IsClosed (pencilSupportCone (Q := Q) Y : Set (((ι → Herm Q) →L[ℝ] ℝ) × ℝ)) := by
  apply IsSeqClosed.isClosed
  intro p b hp converges
  choose B hB htr using hp
  let V n := supportPencil Y (0, (p n).1)
  have cV : Tendsto V atTop (𝓝 (supportPencil Y (0, b.1))) :=
    (supportPencil_continuous Y).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp converges))
  obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto _ cV).exists_norm_le
  have snd : Tendsto (fun n => (p n).2) atTop (𝓝 b.2) :=
    continuous_snd.continuousAt.tendsto.comp converges
  obtain ⟨T, hT⟩ := (Metric.isBounded_range_of_tendsto _ snd).exists_norm_le
  have cap (n : ℕ) : ‖B n‖ ≤ T + (Fintype.card Q + 1 : ℝ) * r :=
    supportPencil_norm_bound self (hr _ ⟨n, rfl⟩) (hB n)
      ((htr n).trans ((Real.le_norm_self _).trans (hT _ ⟨n, rfl⟩)))
  let R := Metric.closedBall (0 : Herm Q) (T + (Fintype.card Q + 1 : ℝ) * r)
  obtain ⟨B₀, _, s, hs, ht⟩ := (isCompact_closedBall (0 : Herm Q) _).tendsto_subseq
    (fun n => show B n ∈ R from mem_closedBall_zero_iff.mpr (cap n))
  have hp' := converges.comp hs.tendsto_atTop
  have hTest : Tendsto (fun n => supportPencil Y (B (s n), (p (s n)).1)) atTop
      (𝓝 (supportPencil Y (B₀, b.1))) :=
    (supportPencil_continuous Y).continuousAt.tendsto.comp
      (ht.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hp'))
  have pos : 0 ≤ supportPencil Y (B₀, b.1) :=
    CStarAlgebra.isClosed_nonneg.mem_of_tendsto hTest (Eventually.of_forall fun n => hB (s n))
  have cTrace := (hermTrace (Q := Q)).continuous_of_finiteDimensional.continuousAt.tendsto.comp ht
  exact ⟨B₀, pos, le_of_tendsto_of_tendsto cTrace (snd.comp hs.tendsto_atTop)
    (Eventually.of_forall fun n => htr (s n))⟩


/-- The level set cut out by the actual positive pencils is nonempty. -/
theorem dualFeasible_pencilSupportCone_nonempty [Nontrivial A] {Y : ι → A}
    (self : ∀ i, IsSelfAdjoint (Y i)) :
    (dualFeasible (pencilSupportCone (Q := Q) Y)).Nonempty := by
  let C := pencilSupportCone (Q := Q) Y
  have hC : IsClosed (C : Set (((ι → Herm Q) →L[ℝ] ℝ) × ℝ)) := pencilSupportCone_isClosed self
  have eq : C.closure = C := ConvexCone.closure_eq.mpr hC.closure_eq
  by_contra no
  have bound : ∀ x ∈ dualFeasible C, (0 : (ι → Herm Q) →L[ℝ] ℝ) x ≤ -1 :=
    fun x hx => (no ⟨x, hx⟩).elim
  have cert := (mem_supportCone_closure_iff C (zero_mem_pencilSupportCone Y)
    (vertical_mem_pencilSupportCone Y) (exists_direction_pencilSupportCone self) 0 (-1)).mpr bound
  rw [eq] at cert
  obtain ⟨B, pos, trace⟩ := cert
  change 0 ≤ supportPencil Y (B, 0) at pos
  rw [supportPencil_const] at pos
  have bpos := (scalarMatrixBlock_nonneg_iff (A := A) B.property).mp pos
  have htrace : 0 ≤ hermTrace B := by
    exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp bpos).trace_nonneg).1
  change hermTrace B ≤ -1 at trace
  linarith

end WignerDilation.OperatorProofs
