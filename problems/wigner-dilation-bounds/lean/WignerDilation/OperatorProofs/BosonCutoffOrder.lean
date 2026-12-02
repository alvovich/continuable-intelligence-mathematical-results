import WignerDilation.OperatorProofs.BosonAnnihilatorColumn
import WignerDilation.OperatorProofs.TwoSidedSpectrum

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Weighted comparison of the cut-off bosonic pencil -/

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace WignerDilation.OperatorProofs

section MatrixOrder

private theorem rectangular_star_mono {U V : Type*} [Fintype U] [Finite V]
    {A B : Matrix U U ℂ} (h : A ≤ B)
    (E : Matrix U V ℂ) : Eᴴ * A * E ≤ Eᴴ * B * E := by
  rw [Matrix.le_iff] at h ⊢
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same E

private theorem kronecker_le_identity_right {I U : Type*} [Finite I] [Finite U] [DecidableEq U]
    {A B : Matrix I I ℂ} (h : A ≤ B) :
    A ⊗ₖ (1 : Matrix U U ℂ) ≤ B ⊗ₖ (1 : Matrix U U ℂ) := by
  rw [Matrix.le_iff] at h ⊢
  have eq : (B - A) ⊗ₖ (1 : Matrix U U ℂ) =
      B ⊗ₖ (1 : Matrix U U ℂ) - A ⊗ₖ (1 : Matrix U U ℂ) := by
    ext a b
    simp [Matrix.kroneckerMap_apply, sub_mul]
  exact eq ▸ h.kronecker Matrix.PosSemidef.one

private theorem kronecker_le_identity_left {I V : Type*} [Finite I] [Finite V] [DecidableEq I]
    {A B : Matrix V V ℂ} (h : A ≤ B) :
    (1 : Matrix I I ℂ) ⊗ₖ A ≤ (1 : Matrix I I ℂ) ⊗ₖ B := by
  rw [Matrix.le_iff] at h ⊢
  have eq : (1 : Matrix I I ℂ) ⊗ₖ (B - A) =
      (1 : Matrix I I ℂ) ⊗ₖ B - (1 : Matrix I I ℂ) ⊗ₖ A := by
    ext a b
    simp [Matrix.kroneckerMap_apply, mul_sub]
  exact eq ▸ Matrix.PosSemidef.one.kronecker h

/-- Either the Hermitian upper or the lower bound can be written with a scalar matrix. -/
theorem hermitian_le_smul_one_of_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (self : A.IsHermitian)
    {r : ℝ} (bound : ‖A‖ ≤ r) : A ≤ r • (1 : Matrix I I ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (show IsSelfAdjoint A from self).le_algebraMap_norm_self.trans
    (algebraMap_mono (Matrix I I ℂ) bound)

end MatrixOrder

variable {ι I U V : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I] [Fintype U] [Finite V] [DecidableEq V]

set_option maxHeartbeats 800000 in
-- Rectangular Kronecker products elaborate on three independent product index types.
/-- The right edge estimate on an actual finite cutoff is reduced to the scalar-pencil
weight inequality and the norm of the finite reversed covariance blocks. -/
theorem cutoff_boson_pencil_le
    (C Z D : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (self : ∀ i, (B i).IsHermitian)
    (cre ann : ι → Matrix U V ℂ) (J : Matrix U V ℂ)
    (hJ : Jᴴ * J = 1) (hz : Z.PosSemidef) (hd : D.IsHermitian)
    (zd : Z * D = 1) (dz : D * Z = 1)
    (ccr : ∀ i j, (cre i)ᴴ * cre j = (ann j)ᴴ * ann i +
      if i = j then (1 : Matrix V V ℂ) else 0)
    {r p δ : ℝ} (number : ∑ i, (ann i)ᴴ * ann i ≤ p • (1 : Matrix V V ℂ))
    (cert : D + C + ∑ i, B i * Z * B i ≤ r • (1 : Matrix I I ℂ))
    (err : Matrix (ι × I) (ι × I) ℂ)
    (errEntry : ∀ i j x y, err (i, x) (j, y) = (B j * Z * B i) x y)
    (errNorm : ‖err‖ ≤ δ) :
    C ⊗ₖ (1 : Matrix V V ℂ) +
      ((1 : Matrix I I ℂ) ⊗ₖ J)ᴴ * cutoffCreatorMatrix B cre +
      (cutoffCreatorMatrix B cre)ᴴ * ((1 : Matrix I I ℂ) ⊗ₖ J) ≤
      (r + δ * p) • (1 : Matrix (I × V) (I × V) ℂ) := by
  classical
  let L := cutoffCreatorMatrix B cre
  let E := (1 : Matrix I I ℂ) ⊗ₖ J
  let K := ∑ i, B i * Z * B i
  let W := cutoffAnnihilatorColumn (I := I) ann
  have positive : (Z ⊗ₖ (1 : Matrix U U ℂ)).PosSemidef := hz.kronecker Matrix.PosSemidef.one
  have pd : (D ⊗ₖ (1 : Matrix U U ℂ)).IsHermitian := by
    change (D ⊗ₖ (1 : Matrix U U ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, hd.eq, Matrix.conjTranspose_one]
  have mulLR :
      (Z ⊗ₖ (1 : Matrix U U ℂ)) * (D ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, zd, Matrix.mul_one, Matrix.one_kronecker_one]
  have mulRL :
      (D ⊗ₖ (1 : Matrix U U ℂ)) * (Z ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, dz, Matrix.mul_one, Matrix.one_kronecker_one]
  have inverse_pullback :
      Eᴴ * (D ⊗ₖ (1 : Matrix U U ℂ)) * E = D ⊗ₖ (1 : Matrix V V ℂ) := by
    dsimp only [E]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hJ]
  have identity : Lᴴ * (Z ⊗ₖ (1 : Matrix U U ℂ)) * L =
      K ⊗ₖ (1 : Matrix V V ℂ) + Wᴴ * (err ⊗ₖ (1 : Matrix U U ℂ)) * W := by
    rw [cutoffAnnihilatorColumn_block_pullback, cutoffCreatorMatrix_normal_order B self _ _ _ ccr]
    have slices (i j : ι) : coefficientSlice err i j = B j * Z * B i := by
      ext x y
      exact errEntry i j x y
    simp_rw [slices]
    rfl
  have δnonneg := (norm_nonneg err).trans errNorm
  have errSelf : err.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    rw [Matrix.conjTranspose_apply, errEntry, ← Matrix.conjTranspose_apply,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (self i).eq,
      (self j).eq, hz.isHermitian.eq]
    calc
      (B j * (Z * B i)) x y = (B j * Z * B i) x y :=
        congrArg (fun M : Matrix I I ℂ => M x y) (Matrix.mul_assoc (B j) Z (B i)).symm
      _ = _ := (errEntry i j x y).symm
  have eUpper : err ⊗ₖ (1 : Matrix U U ℂ) ≤
      δ • (1 : Matrix ((ι × I) × U) ((ι × I) × U) ℂ) := by
    have e := kronecker_le_identity_right (U := U)
      (hermitian_le_smul_one_of_norm_le errSelf errNorm)
    rwa [Matrix.smul_kronecker, Matrix.one_kronecker_one] at e
  have gram : Wᴴ * W ≤ p • (1 : Matrix (I × V) (I × V) ℂ) := by
    have g := kronecker_le_identity_left (I := I) number
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one] at g
    exact (cutoffAnnihilatorColumn_gram (I := I) ann).trans_le g
  have tail : Wᴴ * (err ⊗ₖ (1 : Matrix U U ℂ)) * W ≤
      (δ * p) • (1 : Matrix (I × V) (I × V) ℂ) := by
    have a := rectangular_star_mono eUpper W
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at a
    have g : δ • (Wᴴ * W) ≤ δ • (p • (1 : Matrix (I × V) (I × V) ℂ)) := by
      rw [Matrix.le_iff] at gram ⊢
      rw [← smul_sub]
      exact gram.smul δnonneg
    exact a.trans (g.trans_eq (smul_smul _ _ _))
  have young := weightedYoung_compression E L _ _ positive pd mulLR mulRL
  rw [inverse_pullback, identity] at young
  have cBound := kronecker_le_identity_right (U := V) cert
  rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.add_kronecker,
    Matrix.add_kronecker] at cBound
  have hp := add_le_add cBound tail
  have hj := add_le_add_left young (C ⊗ₖ (1 : Matrix V V ℂ))
  change C ⊗ₖ (1 : Matrix V V ℂ) + Eᴴ * L + Lᴴ * E ≤ _
  calc
    _ = (Eᴴ * L + Lᴴ * E) + C ⊗ₖ (1 : Matrix V V ℂ) := by abel
    _ ≤ _ := hj
    _ = (D ⊗ₖ (1 : Matrix V V ℂ) + C ⊗ₖ (1 : Matrix V V ℂ) + K ⊗ₖ (1 : Matrix V V ℂ)) +
        Wᴴ * (err ⊗ₖ (1 : Matrix U U ℂ)) * W := by abel
    _ ≤ _ := hp
    _ = _ := (add_smul _ _ _).symm

end WignerDilation.OperatorProofs
