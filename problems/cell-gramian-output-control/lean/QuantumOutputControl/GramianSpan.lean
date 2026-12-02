import QuantumOutputControl.FixedCellReachability
import QuantumOutputControl.Radius

namespace QuantumOutputControl

open Matrix Set WithLp

variable {m p : Type*} [Finite m] [Fintype p]

private theorem gramian_posDef_iff_range (K : Matrix m p ℝ) :
    (gramian K).PosDef ↔ LinearMap.range K.mulVecLin = ⊤ := by
  classical
  let := Fintype.ofFinite m
  constructor
  · intro h
    apply LinearMap.range_eq_top.mpr
    intro z
    exact ⟨rightInverse K z, cell_right_inverse K ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit) z⟩
  · intro h
    have hSur := LinearMap.range_eq_top.mp h
    apply (Matrix.posDef_iff_dotProduct_mulVec).mpr
    refine ⟨?_, fun x hx ↦ ?_⟩
    · change (gramian K)ᴴ = gramian K
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, gramian_symmetric]
    · have hh : Kᵀ *ᵥ x ≠ 0 := by
        intro hzero
        obtain ⟨y, hy⟩ := hSur x
        change K *ᵥ y = x at hy
        have he := Matrix.dotProduct_transpose_mulVec K y x
        rw [hzero, dotProduct_zero, hy, dot_self_norm] at he
        have hnorm : (toLp 2 x : EuclideanSpace ℝ m) = 0 := by
          apply norm_eq_zero.mp
          nlinarith
        exact hx (congrArg WithLp.ofLp hnorm)
      rw [star_trivial, gramian, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec K,
        dot_self_norm]
      exact pow_pos (norm_pos_iff.mpr (fun hn ↦ hh (congrArg WithLp.ofLp hn))) 2

/-- The actual restricted Gramian is positive definite exactly when the cell means span. -/
theorem cell_gramian_posDef_iff_cellMeans_span (length : p → ℝ)
    (avg : m → p → ℝ) (hlen : ∀ i, 0 < length i) :
    (gramian (cellMatrix length avg)).PosDef ↔
      Submodule.span ℝ (Set.range (fun i : p ↦ fun l : m ↦ avg l i)) = ⊤ := by
  rw [gramian_posDef_iff_range, Matrix.range_mulVecLin]
  have he : ∀ i : p, (cellMatrix length avg).col i =
      Real.sqrt (length i) • (fun l : m ↦ avg l i) := fun _ ↦ rfl
  have hs : Submodule.span ℝ (range (cellMatrix length avg).col) =
      Submodule.span ℝ (range (fun i : p ↦ fun l : m ↦ avg l i)) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, rfl⟩
      rw [he]
      exact (Submodule.span ℝ _).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      have hz : (Real.sqrt (length i)) ≠ 0 := (Real.sqrt_pos.mpr (hlen i)).ne'
      have hm := (Submodule.span ℝ (range (cellMatrix length avg).col)).smul_mem
        (Real.sqrt (length i))⁻¹ (Submodule.subset_span (Set.mem_range_self i))
      rwa [he, smul_smul, inv_mul_cancel₀ hz, one_smul] at hm
  rw [hs]

end QuantumOutputControl
