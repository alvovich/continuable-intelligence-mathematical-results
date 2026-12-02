import WignerDilation.OperatorProofs.BosonCutoffOrder
import WignerDilation.OperatorProofs.BosonCCR
import WignerDilation.OperatorProofs.BosonSquare
import WignerDilation.OperatorProofs.FockSchur
import WignerDilation.OperatorProofs.GUECommutator

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # A uniform cutoff bound for the literal affine GUE coefficients -/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

noncomputable section

private theorem bosonSquare_eq_compression {ι I : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (hB : ∀ i, (B i).IsHermitian) (p : ℕ) :
    let E : Matrix (I × BosonOccupation ι (p + 1)) (I × BosonOccupation ι p) ℂ :=
      (1 : Matrix I I ℂ) ⊗ₖ bosonInclusion
    let L : Matrix (I × BosonOccupation ι (p + 1)) (I × BosonOccupation ι p) ℂ :=
      cutoffCreatorMatrix B bosonCreate
    bosonSquare C B p = C ⊗ₖ (1 : Matrix (BosonOccupation ι p) _ ℂ) + Eᴴ * L + Lᴴ * E := by
  intro E L
  have left : Eᴴ * L = ∑ q, B q ⊗ₖ ((bosonInclusion (p := p))ᴴ * bosonCreate q) := by
    dsimp only [E, L, cutoffCreatorMatrix]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_sum]
    simp_rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rfl
  have right : Lᴴ * E = ∑ q, B q ⊗ₖ ((bosonCreate q)ᴴ * bosonInclusion (p := p)) := by
    dsimp only [E, L, cutoffCreatorMatrix]
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    simp_rw [Matrix.conjTranspose_kronecker, fun i => (hB i).eq,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rfl
  rw [left, right, bosonSquare]
  simp_rw [Matrix.kronecker_add, Finset.sum_add_distrib, add_assoc]
  rfl

private theorem bosonSquare_isHermitian {ι I : Type*} [Fintype ι] [DecidableEq ι]
    [Finite I] (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (hC : C.IsHermitian) (hB : ∀ i, (B i).IsHermitian) (p : ℕ) :
    (bosonSquare C B p).IsHermitian := by
  classical
  let := Fintype.ofFinite I
  let E : Matrix (I × BosonOccupation ι (p + 1)) (I × BosonOccupation ι p) ℂ :=
    (1 : Matrix I I ℂ) ⊗ₖ bosonInclusion
  let L : Matrix (I × BosonOccupation ι (p + 1)) (I × BosonOccupation ι p) ℂ :=
    cutoffCreatorMatrix B bosonCreate
  let C₀ := C ⊗ₖ (1 : Matrix (BosonOccupation ι p) (BosonOccupation ι p) ℂ)
  have heq : bosonSquare C B p = C₀ + Eᴴ * L + Lᴴ * E := bosonSquare_eq_compression C B hB p
  have hc₀ : C₀ᴴ = C₀ := by
    simp [C₀, Matrix.conjTranspose_kronecker, hC.eq]
  rw [heq, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add, hc₀,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  abel

private theorem neg_tensor {X Y Z W : Type*} (M : Matrix X Y ℂ) (L : Matrix Z W ℂ) :
    (-M) ⊗ₖ L = -(M ⊗ₖ L) := by
  ext x y
  exact neg_mul _ _

private theorem bosonSquare_neg {ι I : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) :
    bosonSquare (-C) (-B) p = -bosonSquare C B p := by
  simp only [bosonSquare, Pi.neg_apply, neg_tensor, Finset.sum_neg_distrib, neg_add_rev]
  abel

variable {d k N : ℕ}

private theorem fockAffinePencil_neg (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) :
    fockAffinePencil (-C) (-A) = -fockAffinePencil C A := by
  rw [fockAffinePencil, fockAffinePencil, ← map_neg]
  congr 1
  funext j
  cases j <;> rfl

private theorem guePencilCoefficient_neg (A : Fin d → Matrix (Fin k) (Fin k) ℂ) :
    guePencilCoefficient (N := N) (-A) = -(guePencilCoefficient A) := by
  funext q x y
  change -(A q.1 x.1 y.1) * gueEntryCoeff q.2 x.2 y.2 =
    -(A q.1 x.1 y.1 * gueEntryCoeff q.2 x.2 y.2)
  exact neg_mul _ _

open scoped CStarAlgebra

set_option maxHeartbeats 800000 in
-- The exact coefficient matrices carry finite product indices through multiple Kronecker lifts.
/-- A free vacuum weight supplies a uniform one-sided bound on all normalized GUE cutoffs. -/
theorem bosonSquare_gue_le (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (hC : C.IsHermitian)
    (hA : ∀ i, (A i).IsHermitian) {r : ℝ} (hr : ‖fockAffinePencil C A‖ < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ), 0 < N → ∀ p : ℕ,
      bosonSquare (C ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) (guePencilCoefficient A) p ≤
        (r + K * (N : ℝ)⁻¹ * p) • 1 := by
  classical
  obtain ⟨Z, D, hZ, hD, hzd, hdz, cert⟩ := fockAffinePencil_vacuum_weight hC hA hr
  refine ⟨‖coefficientCommutator A Z‖, norm_nonneg _, fun N hN p => ?_⟩
  let U : Matrix (Fin N) (Fin N) ℂ := 1
  let B := guePencilCoefficient (N := N) A
  let V := BosonOccupation (Fin d × (Fin N × Fin N)) p
  have liftedWeight : (Z ⊗ₖ U).PosSemidef := hZ.kronecker Matrix.PosSemidef.one
  have liftedInv : (D ⊗ₖ U).IsHermitian := by
    change (D ⊗ₖ U)ᴴ = D ⊗ₖ U
    simp [U, Matrix.conjTranspose_kronecker, hD.eq]
  have zd : (Z ⊗ₖ U) * (D ⊗ₖ U) = 1 := by
    simp [U, ← Matrix.mul_kronecker_mul, hzd]
  have dz : (D ⊗ₖ U) * (Z ⊗ₖ U) = 1 := by
    simp [U, ← Matrix.mul_kronecker_mul, hdz]
  have number : ∑ i, (bosonAnnihilate (p := p) i)ᴴ * bosonAnnihilate i ≤
      (p : ℝ) • (1 : Matrix V V ℂ) := by
    have e : (p : ℂ) • (1 : Matrix V V ℂ) = (p : ℝ) • (1 : Matrix V V ℂ) := by
      ext x y
      simp [Matrix.smul_apply, Complex.real_smul]
    rw [← e]
    exact boson_annihilate_sum_gram_le
  have liftedCert : (D ⊗ₖ U) + (C ⊗ₖ U) + ∑ q, B q * (Z ⊗ₖ U) * B q =
      r • (1 : Matrix (Fin k × Fin N) _ ℂ) := by
    rw [show (∑ q, B q * (Z ⊗ₖ U) * B q) = (∑ i, A i * Z * A i) ⊗ₖ U from
      sum_guePencilCoefficient_weight_mul hN A Z]
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, cert, Matrix.smul_kronecker]
    rw [show U = 1 from rfl, Matrix.one_kronecker_one]
  have bSelf := guePencilCoefficient_hermitian (N := N) hA
  have h := cutoff_boson_pencil_le (C ⊗ₖ U) (Z ⊗ₖ U) (D ⊗ₖ U) B bSelf
    (bosonCreate (p := p)) bosonAnnihilate bosonInclusion bosonInclusion_gram
    liftedWeight liftedInv zd dz boson_create_annihilate_ccr number liftedCert.le
    (coefficientCommutator B (Z ⊗ₖ U)) (fun _ _ _ _ => rfl)
    (norm_guePencilCommutator_le hN A Z)
  rw [bosonSquare_eq_compression _ _ bSelf]
  exact h

set_option maxHeartbeats 400000 in
-- Resolving the C-star and operator norm instances on occupation products is nontrivial.
/-- The exact bosonic cutoff for a normalized GUE pencil approaches the free norm from above
with a coefficient depending only on the fixed affine pencil and chosen comparison radius. -/
theorem norm_bosonSquare_gue_le (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (hC : C.IsHermitian)
    (hA : ∀ i, (A i).IsHermitian) {r : ℝ} (hr : ‖fockAffinePencil C A‖ < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ), 0 < N → ∀ p : ℕ,
      ‖bosonSquare (C ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) (guePencilCoefficient A) p‖ ≤
        r + K * (N : ℝ)⁻¹ * p := by
  obtain ⟨Kp, Kpn, hp⟩ := bosonSquare_gue_le C A hC hA hr
  have hr' : ‖fockAffinePencil (-C) (-A)‖ < r := by
    rwa [fockAffinePencil_neg, norm_neg]
  obtain ⟨Km, _, hm⟩ := bosonSquare_gue_le (-C) (-A) hC.neg (fun i => (hA i).neg) hr'
  refine ⟨max Kp Km, Kpn.trans (le_max_left _ _), fun N hn p => ?_⟩
  let U : Matrix (Fin N) (Fin N) ℂ := 1
  have hU : (C ⊗ₖ U).IsHermitian := by
    change (C ⊗ₖ U)ᴴ = C ⊗ₖ U
    simp [U, Matrix.conjTranspose_kronecker, hC.eq]
  have hHerm := bosonSquare_isHermitian (C ⊗ₖ U) (guePencilCoefficient A) hU
    (guePencilCoefficient_hermitian hA) p
  have hpn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hpr : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have rk : 0 ≤ r + max Kp Km * (N : ℝ)⁻¹ * p :=
    add_nonneg ((norm_nonneg _).trans hr.le)
      (mul_nonneg (mul_nonneg (Kpn.trans (le_max_left _ _)) hpn) hpr)
  have lift {s : ℝ} (hs : s ≤ max Kp Km) :
      r + s * (N : ℝ)⁻¹ * p ≤ r + max Kp Km * (N : ℝ)⁻¹ * p :=
    add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hpn) hpr) r
  refine opNorm_le_of_two_sided (show IsSelfAdjoint _ from hHerm) rk ?_ ?_
  · have h := hp N hn p
    rw [← Algebra.algebraMap_eq_smul_one] at h
    exact h.trans (algebraMap_mono _ (lift (le_max_left _ _)))
  · have m := hm N hn p
    rw [neg_tensor, guePencilCoefficient_neg, bosonSquare_neg] at m
    rw [← Algebra.algebraMap_eq_smul_one] at m
    exact m.trans (algebraMap_mono _ (lift (le_max_right _ _)))

end

end WignerDilation.OperatorProofs
