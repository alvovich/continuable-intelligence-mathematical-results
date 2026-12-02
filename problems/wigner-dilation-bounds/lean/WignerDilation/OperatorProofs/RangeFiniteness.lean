import WignerDilation.OperatorProofs.VectorStateRange
import WignerDilation.OperatorProofs.DirectedLower

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators Topology ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {X : ι → A} {n : ℕ}

private theorem GeneratedUCP.norm_le_three_mul (φ : GeneratedUCP X n) {a : generatedCStar X}
    (ha : IsSelfAdjoint (a : A)) : ‖φ.toLinearMap a‖ ≤ 3 * ‖(a : A)‖ := by
  let r := ‖(a : A)‖
  let Y := φ.toLinearMap a
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  let C := r • I - Y
  have hr : 0 ≤ r := norm_nonneg _
  have hn₁ : 0 ≤ ((r • (1 : generatedCStar X) - a : generatedCStar X) : A) := by
    change 0 ≤ r • (1 : A) - a
    rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
    exact ha.le_algebraMap_norm_self
  have hn₂ : 0 ≤ ((r • (1 : generatedCStar X) + a : generatedCStar X) : A) := by
    change 0 ≤ r • (1 : A) + a
    rw [← sub_neg_eq_add, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
    simpa only [norm_neg] using ha.neg.le_algebraMap_norm_self
  have hC : 0 ≤ C := by
    simpa only [map_sub, LinearMap.map_smul_of_tower, φ.unital, C, I, Y] using φ.map_nonneg hn₁
  have hC' : 0 ≤ r • I + Y := by
    simpa only [map_add, LinearMap.map_smul_of_tower, φ.unital, I, Y] using φ.map_nonneg hn₂
  have hle : C ≤ (2 * r) • I := by
    rw [← sub_nonneg]
    convert hC' using 1
    dsimp only [C]
    rw [two_mul, add_smul]
    abel
  have hnC : ‖C‖ ≤ 2 * r := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap C (by positivity) hC).mpr
    simpa only [I, Algebra.algebraMap_eq_smul_one] using hle
  have hI : ‖I‖ ≤ 1 := by
    change ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hIr : ‖r • I‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hI hr).trans_eq (mul_one r)
  calc
    ‖Y‖ = ‖r • I - C‖ := by
      change ‖Y‖ = ‖r • I - (r • I - Y)‖
      rw [sub_sub_cancel]
    _ ≤ ‖r • I‖ + ‖C‖ := norm_sub_le _ _
    _ ≤ 3 * r := by linarith

variable {d : ℕ}

/-- All positive matrix levels lie in a uniform tuple-norm ball. -/
theorem generatedMatrixRange_norm_bound {X : Fin d → A} (hX : ∀ i, IsSelfAdjoint (X i))
    {m : ℕ} {Y : Fin d → Matrix (Fin m) (Fin m) ℂ} (hY : Y ∈ generatedMatrixRange X m) :
    ‖Y‖ ≤ 3 * ‖X‖ := by
  obtain ⟨φ, hφ⟩ := hY
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [← hφ]
  exact (φ.norm_le_three_mul (hX i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm X i) (by norm_num))

/-- The directed distance to the half-scaled Fock tuple is finite. The vacuum map
supplies the zero tuple at every level, and the original source ranges are uniformly bounded. -/
theorem directedMatrixRangeDistance_to_semicircular_le {X : Fin d → A}
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    directedMatrixRangeDistance X (fun i : Fin d ↦ (2 : ℝ)⁻¹ • semicircular i) ≤
      ENNReal.ofReal (3 * ‖X‖) := by
  unfold directedMatrixRangeDistance
  refine iSup_le fun m ↦ iSup_le fun _ ↦ iSup_le fun Y ↦ iSup_le fun hY ↦ ?_
  let S := generatedMatrixRange (fun i : Fin d ↦ (2 : ℝ)⁻¹ • semicircular i) m
  let D (T : Fin d → Matrix (Fin m) (Fin m) ℂ) := ENNReal.ofReal ‖Y - T‖
  change (⨅ T, ⨅ (_ : T ∈ S), D T) ≤ _
  calc
    _ ≤ ⨅ (_ : (0 : Fin d → Matrix (Fin m) (Fin m) ℂ) ∈ S), D 0 :=
      iInf_le _ (0 : Fin d → Matrix (Fin m) (Fin m) ℂ)
    _ ≤ D 0 := iInf_le _ (zero_mem_semicircular_generatedMatrixRange m)
    _ ≤ _ := by
      dsimp only [D]
      rw [sub_zero]
      exact ENNReal.ofReal_le_ofReal (generatedMatrixRange_norm_bound hX hY)

end WignerDilation.OperatorProofs
