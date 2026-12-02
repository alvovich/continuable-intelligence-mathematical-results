import WignerDilation.OperatorProofs.MatrixCubeRange

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The scalar all-ones vertex of the cube is outside the literal Fock matrix range
in arity greater than one. -/
theorem ones_not_mem_semicircular_generatedMatrixRange (hd : 1 < d) :
    (fun _ : Fin d ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∉
      generatedMatrixRange (fun i : Fin d ↦ (2 : ℝ)⁻¹ • semicircular i) 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := h
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Y (i : Fin d) := (2 : ℝ)⁻¹ • semicircular i
  let S : generatedCStar Y := ∑ i, generatedCoordinate Y i
  let r : ℝ := Real.sqrt d
  have hsum : (S : FockOperator (Fin d)) = ∑ i, Y i := by
    change (generatedCStar Y).subtype (∑ i, generatedCoordinate Y i) = _
    rw [map_sum]
    rfl
  have hs : IsSelfAdjoint (S : FockOperator (Fin d)) := by
    rw [hsum]
    change star (∑ i, Y i) = ∑ i, Y i
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    let t : ℝ := 2⁻¹
    change star ((t : ℂ) • semicircular i) = (t : ℂ) • semicircular i
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, semicircular,
      (IsSelfAdjoint.add_star_self (creation i)).star_eq]
  have hn : ‖(S : FockOperator (Fin d))‖ = r := by
    rw [hsum]
    simp only [Y, ← Finset.smul_sum, norm_smul, semicircular_sum_norm, Fintype.card_fin]
    rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹), ← mul_assoc,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  have hp : 0 ≤ ((r • (1 : generatedCStar Y) - S : generatedCStar Y) : FockOperator (Fin d)) := by
    change 0 ≤ r • (1 : FockOperator (Fin d)) - (S : FockOperator (Fin d))
    rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one, ← hn]
    exact hs.le_algebraMap_norm_self
  have ht := φ.map_nonneg hp
  have hφ' (i : Fin d) : φ.toLinearMap (generatedCoordinate Y i) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := hφ i
  simp only [map_sub, LinearMap.map_smul_of_tower, φ.unital, S, map_sum, hφ',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    ← sub_smul] at ht
  have hdiag := (Matrix.nonneg_iff_posSemidef.mp ht).diag_nonneg (i := 0)
  have hbound : (d : ℝ) ≤ r := by
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
      Complex.ofReal_re, sub_nonneg] using (Complex.nonneg_iff.mp hdiag).1
  have hd₁ : (1 : ℝ) < d := by exact_mod_cast hd
  have hlt : r < d := by
    dsimp [r]
    have hlt' : (d : ℝ) < (d : ℝ) ^ 2 := by nlinarith
    simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ d)] using
      Real.sqrt_lt_sqrt (by positivity) hlt'
  exact hlt.not_ge hbound

end WignerDilation.OperatorProofs
