import AdiabaticPositivity.ResetReference
import AdiabaticPositivity.SemigroupTools
import AdiabaticPositivity.CompressionShift

/-! # Direct-sum generator tests for actual semigroups -/

namespace AdiabaticPositivity

open Matrix Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {I : Type*} {d : I → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

omit [Fintype I] in
theorem choi_zero {m n : Type*} [DecidableEq m] :
    choi (0 : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) = 0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rfl

@[simp]
theorem choiComponent_eq (G : BlockEnd d) (i j : I) :
    choiComponent i j G = choi (component G.toLinearMap i j) := rfl

@[simp]
theorem choiComponent_one_offDiag {i j : I} (h : j ≠ i) :
    choiComponent (d := d) i j 1 = 0 := by
  rw [choiComponent_eq]
  change choi (component (LinearMap.id : BlockAlg d →ₗ[ℂ] BlockAlg d) i j) = 0
  rw [component_id_of_ne h, choi_zero]

theorem choiComponent_one_diag (i : I) :
    choiComponent (d := d) i i 1 =
      choi (LinearMap.id : Matrix (d i) (d i) ℂ →ₗ[ℂ] Matrix (d i) (d i) ℂ) := by
  rw [choiComponent_eq]
  change choi (component (LinearMap.id : BlockAlg d →ₗ[ℂ] BlockAlg d) i i) = _
  rw [component_id_same]

/-- The diagonal Choi test after projection off the normalized identity. -/
noncomputable def compressedComponent (i : I) :
    BlockEnd d →L[ℂ] Matrix (d i × d i) (d i × d i) ℂ :=
  let Q := identityComplement (n := d i)
  (LinearMap.toContinuousLinearMap
    ((mulRightLinearMap (d i × d i) ℂ Q).comp (mulLeftLinearMap (d i × d i) ℂ Q))).comp
      (choiComponent i i)

@[simp]
theorem compressedComponent_eq (G : BlockEnd d) (i : I) :
    compressedComponent i G =
      identityComplement * choiComponent i i G * identityComplement := rfl

@[simp]
theorem compressedComponent_one (i : I) : compressedComponent (d := d) i 1 = 0 := by
  rw [compressedComponent_eq, choiComponent_one_diag,
    ← card_smul_identityProjection, mul_smul_comm, complement_mul_projection, smul_zero,
    Matrix.zero_mul]

/-- Choi tests, with Hermiticity and trace-annihilation as exact affine conditions. -/
def GeneratorTests (G : BlockEnd d) : Prop :=
  (∀ X, totalTrace (G X) = 0) ∧
  (∀ i j, (choiComponent i j G).IsHermitian) ∧
  (∀ i j, j ≠ i → (choiComponent i j G).PosSemidef) ∧
  (∀ i, (compressedComponent i G).PosSemidef)

/-- Forward-time maps of the actual exponential are completely positive and preserve trace. -/
def IsCPTPSemigroupGenerator (G : BlockEnd d) : Prop :=
  ∀ t ≥ (0 : ℝ),
    BlockCP (NormedSpace.exp (t • G)).toLinearMap ∧
     (∀ X, totalTrace (NormedSpace.exp (t • G) X) = totalTrace X)

noncomputable def traceFunctional (X : BlockAlg d) : BlockEnd d →L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap (totalTrace (d := d))).comp
    (ContinuousLinearMap.apply ℂ (BlockAlg d) X)

omit [DecidableEq I] in
@[simp]
theorem traceFunctional_eq (X : BlockAlg d) (G : BlockEnd d) :
    traceFunctional X G = totalTrace (G X) := rfl

omit [DecidableEq I] in
set_option linter.unusedFintypeInType false in
theorem exp_preserves_trace_of_annihilating (G : BlockEnd d)
    (hG : ∀ X, totalTrace (G X) = 0) (t : ℝ) (X : BlockAlg d) :
    totalTrace (NormedSpace.exp (t • G) X) = totalTrace X := by
  let f := fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • G) ^ n
  have hsum : HasSum f (NormedSpace.exp (t • G)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (t • G)).hasSum
  have hm := (traceFunctional X).hasSum hsum
  change traceFunctional X (NormedSpace.exp (t • G)) = totalTrace X
  rw [← hm.tsum_eq, tsum_eq_single 0]
  · simp [f]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change totalTrace
      (( ((Nat.succ n).factorial : ℝ)⁻¹ • (t • G) ^ (Nat.succ n) : BlockEnd d) X) = 0
    rw [pow_succ']
    simp [hG]

set_option maxHeartbeats 900000 in
-- Many continuous-linear and matrix scalar restrictions are elaborated in the four tests.
theorem tests_of_cptpSemigroup (G : BlockEnd d)
    (hG : IsCPTPSemigroupGenerator G) : GeneratorTests G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    have h := exp_derivative_mem_positive_cone G ((traceFunctional X).restrictScalars ℝ)
      (isClosed_singleton (x := (0 : ℂ))) ?_ ?_
    · exact h
    · intro a ha r _
      change a = 0 at ha
      simp [ha]
    · intro t ht
      change totalTrace (NormedSpace.exp (t • G) X) - totalTrace X = 0
      rw [(hG t ht.le).2, sub_self]
  · intro i j
    have hm : IsClosed {M : Matrix (d i × d j) (d i × d j) ℂ | M.IsHermitian} :=
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    refine exp_derivative_mem_positive_cone G ((choiComponent (d := d) i j).restrictScalars ℝ)
      (S := {M : Matrix (d i × d j) (d i × d j) ℂ | M.IsHermitian}) hm ?_ ?_
    · intro M hM a _
      exact IsSelfAdjoint.smul (IsSelfAdjoint.all a) hM
    · intro t ht
      exact (((blockCP_iff_choi _).1 (hG t ht.le).1 i j).1).sub
        (((blockCP_iff_choi _).1 (by change BlockCP LinearMap.id; exact BlockCP.id) i j).1)
  · intro i j hij
    refine exp_derivative_mem_positive_cone G ((choiComponent (d := d) i j).restrictScalars ℝ)
      (S := {M : Matrix (d i × d j) (d i × d j) ℂ | M.PosSemidef}) isClosed_matrixPSD
      (fun _ hM _ ha => Matrix.PosSemidef.smul hM ha) ?_
    intro t ht
    change (choiComponent i j (NormedSpace.exp (t • G)) - choiComponent i j 1).PosSemidef
    rw [choiComponent_one_offDiag hij, sub_zero]
    exact (blockCP_iff_choi _).1 (hG t ht.le).1 i j
  · intro i
    refine exp_derivative_mem_positive_cone G ((compressedComponent (d := d) i).restrictScalars ℝ)
      (S := {M : Matrix (d i × d i) (d i × d i) ℂ | M.PosSemidef}) isClosed_matrixPSD
      (fun _ hM _ ha => Matrix.PosSemidef.smul hM ha) ?_
    intro t ht
    change (compressedComponent i (NormedSpace.exp (t • G)) - compressedComponent i 1).PosSemidef
    rw [compressedComponent_one, sub_zero, compressedComponent_eq]
    have hc := (blockCP_iff_choi _).1 (hG t ht.le).1 i i
    simpa only [identityComplement_hermitian.eq, choiComponent_eq] using
      hc.mul_mul_conjTranspose_same identityComplement

end AdiabaticPositivity
