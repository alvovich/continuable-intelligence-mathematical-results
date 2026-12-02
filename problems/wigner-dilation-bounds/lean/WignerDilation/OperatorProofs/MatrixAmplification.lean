import WignerDilation.OperatorProofs.MatrixRanges
import WignerDilation.OperatorProofs.ParentSeparation

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset MatrixTracePairing HermitianTraceDuality

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

/-- The scalar matrix tensored with one element of a C-star algebra. -/
noncomputable def scalarTensor (C : Matrix Q Q ℂ) (a : A) : CStarMatrix Q Q A :=
  CStarMatrix.ofMatrix fun i j ↦ C i j • a

omit [DecidableEq Q] [PartialOrder A] [StarOrderedRing A] in
private theorem scalarTensor_star_mul (C : Matrix Q Q ℂ) (a : A) :
    scalarTensor (star C * C) (star a * a) =
      star (scalarTensor C a) * scalarTensor C a := by
  ext i j
  change (∑ k, star (C k i) * C k j) • (star a * a) =
    ∑ k, star (C k i • a) * (C k j • a)
  simp only [star_smul, smul_mul_smul_comm, Finset.sum_smul]

omit [DecidableEq Q] in
/-- Tensoring a positive scalar matrix with a positive algebra element is positive. -/
theorem scalarTensor_nonneg {C : Matrix Q Q ℂ} (hC : C.PosSemidef) {a : A} (ha : 0 ≤ a) :
    0 ≤ scalarTensor C a := by
  classical
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [hD, hb, scalarTensor_star_mul]
  exact star_mul_self_nonneg _

omit [DecidableEq Q] in
private theorem sum_swap_pairs {R : Type*} [AddCommMonoid R] (f : Q → Q → Q → Q → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ x : Q × Q, ∑ y : Q × Q, f x.1 x.2 y.1 y.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ y : Q × Q, ∑ x : Q × Q, f x.1 x.2 y.1 y.2 := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

omit [DecidableEq Q] in
private theorem blockDiagonal_square_nonneg (R : CStarMatrix Q Q (Matrix Q Q ℂ)) :
    0 ≤ (∑ i, ∑ j, (star R * R) i j i j).re := by
  have hh (i j : Q) :
      (star R * R) i j i j = ∑ k, ∑ l, star (R k i l i) * R k j l j := by
    change (∑ k, (star (R k i)) * R k j) i j = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.star_apply]
  have h (k l : Q) : (∑ i, ∑ j, star (R k i l i) * R k j l j) =
      star (∑ i, R k i l i) * (∑ j, R k j l j) := by
    rw [star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  simp only [hh]
  rw [sum_swap_pairs]
  simp_rw [h]
  simp only [Complex.re_sum]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    (Complex.nonneg_iff.mp (star_mul_self_nonneg _)).1

/-- Evaluating an amplified positive matrix at the diagonal vector is nonnegative. -/
theorem blockDiagonal_sum_nonneg {P : CStarMatrix Q Q (Matrix Q Q ℂ)} (hP : 0 ≤ P) :
    0 ≤ (∑ i, ∑ j, P i j i j).re := by
  refine AddSubmonoid.closure_induction
    (motive := fun M _ ↦ 0 ≤ (∑ i, ∑ j, M i j i j).re) ?_ ?_ ?_
    (StarOrderedRing.nonneg_iff.mp hP)
  · rintro _ ⟨R, rfl⟩
    exact blockDiagonal_square_nonneg R
  · simp
  · intro X Y _ _ hX hY
    simpa only [CStarMatrix.add_apply, Matrix.add_apply, Finset.sum_add_distrib, Complex.add_re]
      using add_nonneg hX hY

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Complete positivity on the literal generated algebra transfers a positive pencil
to a nonnegative Hermitian moment pairing. The ambient positive family can live
outside the generated algebra because the pencil itself has entries in it. -/
theorem generatedUCP_signPencil_nonnegative {Y : ι → A} {E : Signs ι → A}
    (hE : OperatorJoint Y E) (φ : GeneratedUCP Y n)
    (X : ι → Herm (Fin n))
    (hφ : ∀ i, φ.toLinearMap (generatedCoordinate Y i) = (X i : Matrix (Fin n) (Fin n) ℂ))
    (T : Option ι → Herm (Fin n)) (hT : ∀ ε, (signPencil T ε).PosSemidef) :
    0 ≤ ∑ k, dualMap (T k) (signMomentTarget X k) := by
  let z : Option ι → generatedCStar Y
    | none => 1
    | some i => generatedCoordinate Y i
  let M : CStarMatrix (Fin n) (Fin n) (generatedCStar Y) :=
    CStarMatrix.ofMatrix fun i j ↦ ∑ k, (T k : Matrix (Fin n) (Fin n) ℂ) j i • z k
  have hM : M.map (fun a ↦ (a : A)) =
      ∑ ε, scalarTensor (signPencil T ε).transpose (E ε) := by
    ext i j
    let C := (generatedCStar Y).subtype.toAlgHom.toLinearMap
    change C (∑ k, (T k : Matrix (Fin n) (Fin n) ℂ) j i • z k) =
      (∑ ε, Matrix.of (fun a b ↦ (signPencil T ε).transpose a b • E ε)) i j
    rw [map_sum, Matrix.sum_apply]
    simp only [map_smul, Matrix.of_apply, Matrix.transpose_apply, signPencil,
      Matrix.sum_apply, Matrix.smul_apply]
    have hm (r : ℝ) (c : ℂ) (E : A) : (r • c) • E = c • (r • E) :=
      (smul_assoc r c E).trans (smul_comm r c E)
    simp_rw [Finset.sum_smul, hm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.smul_sum]
    cases k with
    | none => simp [C, z, signMomentCoefficients, hE.total]
    | some k =>
      exact congrArg (fun a : A ↦ (T (some k) : Matrix (Fin n) (Fin n) ℂ) j i • a)
        (hE.moment k).symm
  have hMpos : 0 ≤ M.map (fun a ↦ (a : A)) := by
    rw [hM]
    exact Finset.sum_nonneg fun ε _ ↦ scalarTensor_nonneg (hT ε).transpose (hE.positive ε)
  have hp := blockDiagonal_sum_nonneg (φ.map_matrix_nonneg n M hMpos)
  have hzi (k : Option ι) :
      φ.toLinearMap (z k) = (signMomentTarget X k : Matrix (Fin n) (Fin n) ℂ) := by
    cases k with
    | none => exact φ.unital
    | some i => exact hφ i
  change 0 ≤ (∑ i, ∑ j, φ.toLinearMap
    (∑ k, (T k : Matrix (Fin n) (Fin n) ℂ) j i • z k) i j).re at hp
  simp only [map_sum, map_smul, hzi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hp
  have hs :
      (∑ i, ∑ j, ∑ k, (T k : Matrix (Fin n) (Fin n) ℂ) j i *
        (signMomentTarget X k : Matrix (Fin n) (Fin n) ℂ) i j).re =
      ∑ k, dualMap (T k) (signMomentTarget X k) := by
    let f (i j : Fin n) (k : Option ι) :=
      (T k : Matrix (Fin n) (Fin n) ℂ) j i *
        (signMomentTarget X k : Matrix (Fin n) (Fin n) ℂ) i j
    change (∑ i, ∑ j, ∑ k, f i j k).re = _
    calc
      _ = (∑ p : Fin n × Fin n, ∑ k, f p.1 p.2 k).re := by simp [Fintype.sum_prod_type]
      _ = (∑ k, ∑ p : Fin n × Fin n, f p.1 p.2 k).re := congrArg Complex.re Finset.sum_comm
      _ = _ := by
        simp only [Fintype.sum_prod_type, Complex.re_sum, dualMap_apply, tr_apply,
          Matrix.trace, Matrix.diag, Matrix.mul_apply, f]
        exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  exact hs ▸ hp

end WignerDilation.OperatorProofs
