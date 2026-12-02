import WignerDilation.OperatorProofs.FaithfulMomentEdge
import WignerDilation.OperatorProofs.FockVacuumFunctional

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

private abbrev MP (ι : Type*) (k : ℕ) := CStarMatrix (Fin k) (Fin k) (FockOperator ι)

private noncomputable def amplifiedFockGenerated (ι : Type*) [DecidableEq ι] (k : ℕ) :
    StarSubalgebra ℂ (MP ι k) where
  carrier := {P | ∀ i j, P i j ∈ generatedCStar (semicircular (ι := ι))}
  zero_mem' := fun _ _ ↦ (generatedCStar (semicircular (ι := ι))).zero_mem
  one_mem' := by
    intro i j
    change (if i = j then (1 : FockOperator ι) else 0) ∈
      generatedCStar (semicircular (ι := ι))
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := fun hp hq i j ↦ (generatedCStar (semicircular (ι := ι))).add_mem (hp i j) (hq i j)
  mul_mem' := by
    intro P Q hP hQ i j
    change (∑ l, P i l * Q l j) ∈ generatedCStar (semicircular (ι := ι))
    exact (generatedCStar (semicircular (ι := ι))).sum_mem fun l _ ↦ mul_mem (hP i l) (hQ l j)
  algebraMap_mem' := by
    intro c i j
    rw [Algebra.algebraMap_eq_smul_one]
    change c • (if i = j then (1 : FockOperator ι) else 0) ∈
      generatedCStar (semicircular (ι := ι))
    split_ifs <;> exact (generatedCStar (semicircular (ι := ι))).smul_mem (by simp) _
  star_mem' := fun hP i j ↦ star_mem (hP j i)

private theorem amplifiedFockGenerated_closed :
    IsClosed ((amplifiedFockGenerated ι k : StarSubalgebra ℂ (MP ι k)) : Set (MP ι k)) := by
  have hEntry (i j : Fin k) : Continuous (fun T : MP ι k ↦ T i j) := by
    let L : MP ι k →ₗ[ℂ] FockOperator ι :=
      { toFun := fun P ↦ P i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (L.mkContinuous 1 fun P ↦ by
      change ‖P i j‖ ≤ 1 * ‖P‖
      rw [one_mul]
      exact CStarMatrix.norm_entry_le_norm).continuous
  have hGen : IsClosed (generatedCStar (semicircular (ι := ι)) : Set (FockOperator ι)) :=
    StarSubalgebra.isClosed_topologicalClosure _
  change IsClosed {P : MP ι k | ∀ i j : Fin k, P i j ∈ generatedCStar (semicircular (ι := ι))}
  rw [show {P : MP ι k | ∀ i j : Fin k, P i j ∈ generatedCStar (semicircular (ι := ι))} =
    ⋂ i : Fin k, ⋂ j : Fin k, (fun P : MP ι k ↦ P i j) ⁻¹'
      (generatedCStar (semicircular (ι := ι)) : Set (FockOperator ι)) by ext P; simp]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ hGen.preimage (hEntry i j)

set_option maxHeartbeats 700000 in
-- Synthesize the ambient functional calculus through the full Fock operator norm.
/-- The vacuum moments detect every strict lower edge of the actual self-adjoint
amplified free semicircular model. -/
theorem exists_even_fock_vacuum_moment_gt {P : MP ι k} (hk : 0 < k)
    (hP : ∀ i j : Fin k, P i j ∈ generatedCStar (semicircular (ι := ι)))
    (hs : IsSelfAdjoint P) {r : ℝ} (hr : 0 ≤ r) (hroot : r < ‖P‖) :
    ∃ p : ℕ, r ^ (2 * p) < fockMatrixVacuumFunctional (P ^ (2 * p)) := by
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let : Nontrivial (MP ι k) := ⟨⟨0, 1, by
    intro he
    let i : Fin k := ⟨0, hk⟩
    have h := congrArg (fun T : MP ι k ↦ T i i vacuumVector) he
    have hV : (0 : WordFock ι) = vacuumVector := by
      simpa [CStarMatrix.zero_apply, CStarMatrix.one_apply] using h
    have hn := congrArg norm hV
    simp [norm_vacuumVector] at hn⟩⟩
  let : CStarAlgebra (MP ι k) := inferInstance
  let : PartialOrder (MP ι k) := inferInstance
  let : StarOrderedRing (MP ι k) := inferInstance
  let hComplex : IsometricContinuousFunctionalCalculus ℂ (MP ι k) IsStarNormal :=
    IsStarNormal.instIsometricContinuousFunctionalCalculus
  let : ContinuousFunctionalCalculus ℂ (MP ι k) IsStarNormal :=
    hComplex.toContinuousFunctionalCalculus
  let : ContinuousFunctionalCalculus ℝ (MP ι k) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let hNonUnital : NonUnitalIsometricContinuousFunctionalCalculus ℂ (MP ι k) IsStarNormal :=
    IsStarNormal.instNonUnitalIsometricContinuousFunctionalCalculus
  let : NonUnitalContinuousFunctionalCalculus ℂ (MP ι k) IsStarNormal :=
    hNonUnital.toNonUnitalContinuousFunctionalCalculus
  let : NonUnitalContinuousFunctionalCalculus ℝ (MP ι k) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
  let : NonnegSpectrumClass ℝ (MP ι k) := CStarAlgebra.instNonnegSpectrumClass
  let : StarModule ℝ (MP ι k) :=
    ⟨fun r P ↦ by
      apply CStarMatrix.ext
      intro i j
      change star (r • P j i) = star r • star (P j i)
      rw [star_trivial r, RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul]
      change (starRingEnd ℂ) (r : ℂ) • star (P j i) = (r : ℂ) • star (P j i)
      rw [Complex.conj_ofReal]⟩
  let S := amplifiedFockGenerated ι k
  let : IsClosed (S : Set (MP ι k)) := amplifiedFockGenerated_closed
  have hFaith (X : MP ι k) (hx : X ∈ S) (hxPos : 0 ≤ X) (hx0 : X ≠ 0) :
      0 < fockMatrixVacuumFunctional X := by
    let U := CFC.sqrt X
    have hU : U ∈ S := by
      change CFC.sqrt X ∈ S
      rw [CFC.sqrt_eq_real_sqrt X hxPos]
      exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt hx
    have hSquare : star U * U = X := by
      have hSelf := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)
      rw [show star U = U from hSelf.star_eq]
      exact CFC.sqrt_mul_sqrt_self X hxPos
    have hU0 : U ≠ 0 := by
      intro hz
      apply hx0
      simpa [hz] using hSquare.symm
    rw [← hSquare]
    exact fockMatrixVacuumFunctional_star_mul_pos hk hU0 hU
  exact exists_even_moment_gt_under_faithful_positive fockMatrixVacuumFunctional hFaith
    (S := S) hP hs hr hroot

end WignerDilation.OperatorProofs
