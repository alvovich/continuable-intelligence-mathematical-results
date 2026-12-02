import Isoholonomic.Frames.ExactMinimum.AdjointControl
import Isoholonomic.Frames.ExactMinimum.ControlModel
import Isoholonomic.Frames.ExactMinimum.EndpointCovector
import Mathlib.Analysis.Normed.Operator.Basic

/-! Fixed directions of an abnormal horizontal trajectory. -/

namespace Isoholonomic.AbnormalReduction

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- A coordinate of the evaluation of an ambient matrix on a fixed vector. -/
noncomputable def applyVectorEntry (w : κ ⊕ ν → ℂ) (i : κ ⊕ ν) :
    Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ →L[ℝ] ℂ :=
  (show Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ →ₗ[ℝ] ℂ from
    { toFun := fun M => (M *ᵥ w) i
      map_add' := fun X Y => by rw [Matrix.add_mulVec]; rfl
      map_smul' := fun c X => by rw [Matrix.smul_mulVec]; rfl }).toContinuousLinearMap

/-- A vector in the range of an abnormal top block is fixed pointwise
by the absolutely continuous horizontal trajectory. -/
theorem fixes_abnormal_range
    {Q : ℝ → Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ}
    {x : ℝ → Isoholonomic.ControlModel.Coupling κ ν}
    (A : Matrix κ κ ℂ) (hA : Aᴴ = -A) (v : κ → ℂ)
    (hQ : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
      HasDerivAt Q (Q t * Isoholonomic.ControlModel.body (x t)) t)
    (hAB : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → A * Isoholonomic.ControlModel.couplingMatrix (x t) = 0) :
    let w := Sum.elim (A *ᵥ v) (0 : ν → ℂ)
    ∀ t ∈ uIcc 0 1, Q t *ᵥ w = Q 0 *ᵥ w := by
  dsimp only
  let w := Sum.elim (A *ᵥ v) (0 : ν → ℂ)
  intro t ht
  ext i
  let L := applyVectorEntry w i
  obtain ⟨C, hC, hbound⟩ := L.bound
  have hAC : AbsolutelyContinuousOnInterval (fun t => L (Q t)) 0 1 := by
    apply Isoholonomic.ControlPath.ac_of_dist_le (hQ.const_smul C)
    intro a _ b _
    rw [dist_smul₀, Real.norm_of_nonneg hC.le, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound _
  have hzero : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt (fun s => L (Q s)) 0 t := by
    filter_upwards [hD, hAB] with t htD htAB ht
    let B := Isoholonomic.ControlModel.couplingMatrix (x t)
    have hB : Bᴴ *ᵥ (A *ᵥ v) = 0 :=
      Isoholonomic.EndpointCovector.abnormal_range_annihilated A B hA (htAB ht) v
    have hw : Isoholonomic.ControlModel.body (x t) *ᵥ w = 0 := by
      change Matrix.fromBlocks 0 B (-Bᴴ) 0 *ᵥ Sum.elim (A *ᵥ v) 0 = 0
      rw [Matrix.fromBlocks_mulVec]
      ext j
      rcases j with j | j
      · simp
      · simp only [Sum.elim_inr, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, Pi.zero_apply]
        change (-(Bᴴ *ᵥ (A *ᵥ v))) j = 0
        rw [hB, neg_zero]
        rfl
    have hL : L (Q t * Isoholonomic.ControlModel.body (x t)) = 0 := by
      change ((Q t * Isoholonomic.ControlModel.body (x t)) *ᵥ w) i = 0
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      rfl
    exact (L.hasFDerivAt.comp_hasDerivAt t (htD ht)).congr_deriv hL
  obtain ⟨c, hc⟩ := hAC.const_of_ae_hasDerivAt_zero hzero
  exact (hc t ht).trans (hc 0 left_mem_uIcc).symm

open Isoholonomic.ControlModel

/-- A nonzero abnormal multiplier produces a nonzero top direction fixed throughout
the trajectory and annihilated by the adjoint coupling almost everywhere. -/
theorem exists_nonzero_fixed_top
    {Q : ℝ → Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ} {x : ℝ → Coupling κ ν}
    [DecidableEq κ] [DecidableEq ν]
    (A : Matrix κ κ ℂ) (hA : Aᴴ = -A) (hA0 : A ≠ 0)
    (hQ0 : Q 0 = 1) (hQ : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * body (x t)) t)
    (hAB : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → A * couplingMatrix (x t) = 0) :
    ∃ w : κ → ℂ, w ≠ 0 ∧
      (∀ t ∈ uIcc 0 1, Q t *ᵥ Sum.elim w (0 : ν → ℂ) = Sum.elim w (0 : ν → ℂ)) ∧
      (∀ᵐ t : ℝ, t ∈ uIcc 0 1 → (couplingMatrix (x t))ᴴ *ᵥ w = 0) := by
  have hnz : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    apply hA0
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hnz
  let v : κ → ℂ := Pi.single j 1
  let w := A *ᵥ v
  have hw : w ≠ 0 := by
    intro hw
    have hi := congr_fun hw i
    apply hij
    simpa only [w, v, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using hi
  refine ⟨w, hw, ?_, ?_⟩
  · intro t ht
    have h := fixes_abnormal_range A hA v hQ hD hAB t ht
    simpa only [w, hQ0, Matrix.one_mulVec] using h
  · filter_upwards [hAB] with t ht htI
    exact Isoholonomic.EndpointCovector.abnormal_range_annihilated A _ hA (ht htI) v

/-- A fixed top direction lies in the 1-eigenspace of the prescribed gate. -/
theorem gate_fixes_of_endpoint {Q : ℝ → Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ}
    {Γ : Matrix κ κ ℂ} {D : Matrix ν ν ℂ} (hEnd : Q 1 = Matrix.fromBlocks Γ 0 0 D)
    {w : κ → ℂ} (hfixed : ∀ t ∈ uIcc 0 1,
      Q t *ᵥ Sum.elim w (0 : ν → ℂ) = Sum.elim w (0 : ν → ℂ)) :
    Γ *ᵥ w = w := by
  have h := hfixed 1 right_mem_uIcc
  rw [hEnd, Matrix.fromBlocks_mulVec] at h
  ext i
  simpa using congr_fun h (Sum.inl i)

end Isoholonomic.AbnormalReduction

#print axioms Isoholonomic.AbnormalReduction.fixes_abnormal_range

#print axioms Isoholonomic.AbnormalReduction.exists_nonzero_fixed_top
