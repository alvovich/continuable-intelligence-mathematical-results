import WignerDilation.OperatorProofs.FockOperators
import Mathlib.Tactic.NoncommRing

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive effects for the scaled free creation-plus-annihilation tuple. -/
noncomputable def fockEffects (ε : Signs ι) : FockOperator ι :=
  let C := operatorSignedSum (creation (ι := ι)) ε
  (2 * cubeCard ι)⁻¹ • ((1 + C) * star (1 + C) + vacuumProjection)

/-- The variance-one tuple in the full Fock representation. -/
noncomputable def semicircular (i : ι) : FockOperator ι :=
  creation i + star (creation i)

private theorem star_operatorSignedSum (ε : Signs ι) :
    star (operatorSignedSum (creation (ι := ι)) ε) =
      operatorSignedSum (fun i : ι ↦ star (creation i)) ε := by
  simp only [operatorSignedSum, star_sum, star_smul, star_trivial]

/-- The explicit Fock effects give a normalized parent at scale one. -/
theorem fockEffects_joint :
    OperatorJoint (fun i : ι ↦ (2 : ℝ)⁻¹ • semicircular i) (fockEffects (ι := ι)) := by
  let L := creation (ι := ι)
  let S := fun i : ι ↦ star (L i)
  let f (ε : Signs ι) : FockOperator ι :=
    (1 + operatorSignedSum L ε) * star (1 + operatorSignedSum L ε) + vacuumProjection
  have hpos : 0 < 2 * cubeCard ι := mul_pos (by norm_num) cubeCard_pos
  have he (ε : Signs ι) :
    f ε = 1 + operatorSignedSum L ε + operatorSignedSum S ε +
      operatorSignedSum L ε * operatorSignedSum S ε + vacuumProjection := by
    dsimp only [f, L, S]
    rw [star_add, star_one, star_operatorSignedSum]
    noncomm_ring
  have ht : ∑ ε, f ε = (2 * cubeCard ι) • (1 : FockOperator ι) := by
    have hL : ∑ ε : Signs ι, operatorSignedSum L ε = 0 := BinarySigns.sum_combination L
    have hS : ∑ ε : Signs ι, operatorSignedSum S ε = 0 := BinarySigns.sum_combination S
    have hLS : ∑ i, L i * S i = 1 - vacuumProjection := creation_sum_range
    simp only [he, Finset.sum_add_distrib, hL, hS, add_zero, sum_const_op,
      sum_opSignedSum_mul, hLS]
    rw [add_assoc]
    have hz : cubeCard ι • (1 - vacuumProjection (ι := ι)) +
        cubeCard ι • vacuumProjection = cubeCard ι • (1 : FockOperator ι) := by
      simpa only [sub_add_cancel] using
        (smul_add (cubeCard ι) (1 - vacuumProjection (ι := ι)) vacuumProjection).symm
    exact (congrArg (fun Q : FockOperator ι ↦ cubeCard ι • (1 : FockOperator ι) + Q) hz).trans
      ((add_smul (cubeCard ι) (cubeCard ι) (1 : FockOperator ι)).symm.trans
        (congrArg (fun r : ℝ ↦ r • (1 : FockOperator ι)) (two_mul _).symm))
  have hm (i : ι) : ∑ ε, sign ε i • f ε = cubeCard ι • semicircular i := by
    have hL : ∑ ε : Signs ι, sign ε i • operatorSignedSum L ε = cubeCard ι • L i :=
      BinarySigns.sum_sign_combination L i
    have hS : ∑ ε : Signs ι, sign ε i • operatorSignedSum S ε = cubeCard ι • S i :=
      BinarySigns.sum_sign_combination S i
    have hLS : ∑ ε : Signs ι, sign ε i • (operatorSignedSum L ε * operatorSignedSum S ε) = 0 :=
      sum_sign_smul_opSignedSum_mul L S i
    simp only [he, smul_add, Finset.sum_add_distrib, hL, hS, hLS,
      ← Finset.sum_smul, sum_sign, zero_smul, zero_add, add_zero]
    exact (smul_add _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · intro ε
    apply operator_real_smul_nonneg (inv_nonneg.mpr hpos.le)
    exact add_nonneg (mul_star_self_nonneg _) vacuumProjection_positive
  · change (∑ ε, (2 * cubeCard ι)⁻¹ • f ε) = 1
    rw [← Finset.smul_sum, ht, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  · intro i
    change (∑ ε, sign ε i • ((2 * cubeCard ι)⁻¹ • f ε)) = _
    simp_rw [smul_comm (sign _ i) ((2 * cubeCard ι)⁻¹)]
    rw [← Finset.smul_sum, hm, smul_smul]
    have hc := (cubeCard_pos (ι := ι)).ne'
    congr 1
    field_simp

end WignerDilation.OperatorProofs
