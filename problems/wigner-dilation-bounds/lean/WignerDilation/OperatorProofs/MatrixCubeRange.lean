import WignerDilation.OperatorProofs.MatrixAmplification
import WignerDilation.OperatorProofs.FockNorm

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open HermitianTraceDuality

variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {Y : ι → A} {n : ℕ}

theorem GeneratedUCP.map_nonneg (φ : GeneratedUCP Y n) {a : generatedCStar Y}
    (ha : 0 ≤ (a : A)) : 0 ≤ φ.toLinearMap a := by
  let M : CStarMatrix (Fin 1) (Fin 1) (generatedCStar Y) :=
    CStarMatrix.ofMatrix fun _ _ ↦ a
  have h := φ.map_matrix_nonneg 1 M
    (by
      change 0 ≤ CStarMatrix.toOneByOne (Fin 1) ℂ A (a : A)
      exact _root_.map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom ha)
  let e := (CStarMatrix.toOneByOne (Fin 1) ℂ (Matrix (Fin n) (Fin n) ℂ)).symm
  exact _root_.map_nonneg e.toNonUnitalStarAlgHom h

/-- A UCP image of a self-adjoint coordinate is Hermitian. -/
theorem GeneratedUCP.map_hermitian (φ : GeneratedUCP Y n) {a : generatedCStar Y}
    (ha : IsSelfAdjoint (a : A)) : (φ.toLinearMap a).IsHermitian := by
  let r := ‖(a : A)‖
  have hp : 0 ≤ ((r • (1 : generatedCStar Y) - a : generatedCStar Y) : A) := by
    change 0 ≤ r • (1 : A) - a
    rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
    exact ha.le_algebraMap_norm_self
  have h := Matrix.nonneg_iff_posSemidef.mp (φ.map_nonneg hp) |>.isHermitian
  simp only [map_sub, LinearMap.map_smul_of_tower, φ.unital] at h
  have h1 : (r • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all r)
  simpa only [sub_sub_cancel] using h1.sub h

variable [Fintype ι] [DecidableEq ι]

/-- The literal generated matrix range of a tuple with a positive sign parent is
contained in the minimal matrix cube, witnessed by the actual finite parent at each level. -/
theorem generatedMatrixRange_joint_of_operatorJoint {E : Signs ι → A}
    (hE : OperatorJoint Y E) (hY : ∀ i, IsSelfAdjoint (Y i))
    {X : ι → Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ generatedMatrixRange Y n) :
    ∃ F, Joint X F := by
  obtain ⟨φ, hφ⟩ := hX
  let Xh (i : ι) : Herm (Fin n) := ⟨X i, by
    rw [← hφ i]
    exact φ.map_hermitian (hY i)⟩
  exact joint_of_nonnegative_signPencils Xh
    (generatedUCP_signPencil_nonnegative hE φ Xh hφ)

/-- The normalized Fock tuple has a joint parent at every point of every matrix level. -/
theorem semicircular_generatedMatrixRange_joint
    {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ generatedMatrixRange (fun i ↦ (2 : ℝ)⁻¹ • semicircular i) n) :
    ∃ F, Joint X F := by
  apply generatedMatrixRange_joint_of_operatorJoint fockEffects_joint _ hX
  intro i
  let t : ℝ := 2⁻¹
  change IsSelfAdjoint ((t : ℂ) • semicircular i)
  have h : IsSelfAdjoint (t : ℂ) := Complex.conj_ofReal t
  exact h.smul (IsSelfAdjoint.add_star_self (creation i))

end WignerDilation.OperatorProofs
