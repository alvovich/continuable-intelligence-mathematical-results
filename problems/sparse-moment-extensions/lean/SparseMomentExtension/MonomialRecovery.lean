import SparseMomentExtension.MonomialRelations
import SparseMomentExtension.IntegerTriangular
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Recovery of real monomial parameters from an integral splitting
-/

open LinearMap

namespace SparseMomentExtension

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Add the projective scalar coefficient to every exponent row. -/
def homogenizedExponent (a : ι → κ → ℕ) (i : ι) : Option κ → ℤ :=
  fun
  | none => 1
  | some j => (a i j : ℤ)

/-- Interpret integer coefficient vectors multiplicatively in the nonzero reals. -/
noncomputable def exponentCharacter (p : ι → ℝˣ) : (ι → ℤ) →ₗ[ℤ] Additive ℝˣ where
  toFun w := ∑ i, w i • Additive.ofMul (p i)
  map_add' u v := by
    simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  map_smul' r w := by simp [Pi.smul_apply, Finset.smul_sum, smul_smul]

theorem exponentCharacter_toMul (p : ι → ℝˣ) (z : ι → ℤ) :
    (exponentCharacter p z).toMul = ∏ i, p i ^ z i := by
  simp [exponentCharacter, toMul_sum, toMul_zsmul]

private theorem natSum_eq_of_intSum_eq_zero (w : ι → ℕ) (z : ι → ℤ)
    (hz : (∑ i, (w i : ℤ) * z i) = 0) :
    (∑ i, w i * (z i).toNat) = ∑ i, w i * (-z i).toNat := by
  apply Int.ofNat_inj.mp
  apply sub_eq_zero.mp
  simpa only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub,
    Int.toNat_sub_toNat_neg] using hz

omit [Fintype κ] in
private theorem homogeneous_relations_ker_le (a : ι → κ → ℕ) (p : ι → ℝˣ)
    (hrelations : ∀ (u v : ι → ℕ), (∑ i, u i) = ∑ i, v i →
      (∀ j, (∑ i, a i j * u i) = ∑ i, a i j * v i) →
      (∏ i, (p i : ℝ) ^ u i) = ∏ i, (p i : ℝ) ^ v i) :
    (rowSynthesis (homogenizedExponent a)).ker ≤ (exponentCharacter p).ker := by
  intro z hz
  have hz0 := mem_ker.mp hz
  rw [rowSynthesis_eq_sum] at hz0
  let u i := (z i).toNat
  let v i := (-z i).toNat
  have hn (j : Option κ) :
      (∑ i, homogenizedExponent a i j * z i) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using
      congrFun hz0 j
  have htotal : (∑ i, u i) = ∑ i, v i := by
    simpa [u, v] using natSum_eq_of_intSum_eq_zero (fun _ ↦ 1) z (by
      simpa [homogenizedExponent] using hn none)
  have hweighted (j : κ) : (∑ i, a i j * u i) = ∑ i, a i j * v i := by
    apply natSum_eq_of_intSum_eq_zero
    exact hn (some j)
  have hnat : exponentCharacter p (fun i ↦ (u i : ℤ)) =
      exponentCharacter p (fun i ↦ (v i : ℤ)) := by
    change (exponentCharacter p (fun i ↦ (u i : ℤ))).toMul =
      (exponentCharacter p (fun i ↦ (v i : ℤ))).toMul
    apply Units.ext
    simpa [exponentCharacter_toMul, Units.val_pow_eq_pow_val] using hrelations u v htotal hweighted
  have hzdecomp : z = (fun i ↦ (u i : ℤ)) - fun i ↦ (v i : ℤ) := by
    ext i
    exact (Int.toNat_sub_toNat_neg (z i)).symm
  exact mem_ker.mpr (by rw [hzdecomp, map_sub, hnat, sub_self])

/-- The character on the integral row lattice extends along its chosen direct complement.
The result produces actual nonzero real monomial and projective scale parameters. -/
theorem nonzero_parameters_of_binomial_and_split
    (a : ι → κ → ℕ) (p : ι → ℝˣ) (Q : Submodule ℤ (Option κ → ℤ))
    (hQ : IsCompl (rowSynthesis (homogenizedExponent a)).range Q)
    (hrelations : ∀ (u v : ι → ℕ), (∑ i, u i) = ∑ i, v i →
      (∀ j, (∑ i, a i j * u i) = ∑ i, a i j * v i) →
      (∏ i, (p i : ℝ) ^ u i) = ∏ i, (p i : ℝ) ^ v i) :
    ∃ (c : ℝˣ) (x : κ → ℝˣ), ∀ i, p i = c * evalPowers a x i := by
  classical
  let B := rowSynthesis (homogenizedExponent a)
  let χ := exponentCharacter p
  have hkernel : B.ker ≤ χ.ker := homogeneous_relations_ker_le a p hrelations
  let φ : B.range →ₗ[ℤ] Additive ℝˣ :=
    (B.ker.liftQ χ hkernel).comp B.quotKerEquivRange.symm.toLinearMap
  let g : (Option κ → ℤ) →ₗ[ℤ] Additive ℝˣ :=
    φ.comp (B.range.projectionOnto Q hQ)
  have hgb (w : ι → ℤ) : g (B w) = χ w := by
    change φ (B.range.projectionOnto Q hQ (B w)) = _
    rw [show B.range.projectionOnto Q hQ (B w) = B.rangeRestrict w from
      Submodule.projectionOnto_apply_left hQ (B.rangeRestrict w)]
    change B.ker.liftQ χ hkernel (B.quotKerEquivRange.symm (B.rangeRestrict w)) = _
    have heq : B.quotKerEquivRange (Submodule.Quotient.mk w) = B.rangeRestrict w :=
      Subtype.ext (B.quotKerEquivRange_apply_mk w)
    rw [← heq, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  let r (j : Option κ) : ℝˣ := (g (Pi.single j 1)).toMul
  refine ⟨r none, fun j ↦ r (some j), fun i => ?_⟩
  have hg (y : Option κ → ℤ) : (g y).toMul = ∏ j, r j ^ y j := by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum, toMul_sum]
    apply Finset.prod_congr rfl
    intro j _
    have hs : (Pi.single j (y j) : Option κ → ℤ) = (y j) • Pi.single j (1 : ℤ) := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hs, map_smul, toMul_zsmul]
  have hBi : B (Pi.single i (1 : ℤ)) = homogenizedExponent a i := by
    rw [rowSynthesis_eq_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hχi : (χ (Pi.single i (1 : ℤ))).toMul = p i := by
    rw [exponentCharacter_toMul, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  calc
    p i = (g (homogenizedExponent a i)).toMul := by rw [← hBi, hgb, hχi]
    _ = ∏ j, r j ^ homogenizedExponent a i j := hg _
    _ = r none * evalPowers a (fun j ↦ r (some j)) i := by
      rw [Fintype.prod_option]
      simp [homogenizedExponent, evalPowers]

end

end SparseMomentExtension
